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
private def s35500 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445818464107209818288) (lf 1107960283043250184) (lf 57349)) (node (lf 8191210140077751713934) (lf 3342691) (lf 8560226095687728234544) (lf 8191210140077751713934)) (node (lf 106115288604825) (lf 6420169582758764707864) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101272279) (lf 8265042160611307880494) (lf 15101272279) (lf 15101272279))) (node (node (lf 110512261243017) (lf 16443449529) (lf 6789140487533087719438) (lf 110512261243017)) (node (lf 92919941079177) (lf 1008889885857701912) (lf 1108015258624950340) (lf 92919941079177)) (node (lf 8657575993) (lf 6346391615862070296604) (lf 8657575993) (lf 8657575993)) (node (lf 17114587351) (lf 9372026965513663807564) (lf 17114587351) (lf 17114587351))) (node (node (lf 10035389090457404407816) (lf 3293443) (lf 9002983966861419020308) (lf 10035389090457404407816)) (node (lf 91277957943850287122169870) (lf 1144003926154002462) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 127557309112456) (lf 8855446047466539712540) (lf 127557309112456) (lf 127557309112456)) (node (lf 7047274535) (lf 936833944711200790) (lf 7047274535) (lf 7047274535))) (node (node (lf 7895918115861830975622) (lf 3391803) (lf 936838887815823396) (lf 7895918115861830975622)) (node (lf 103916265447573) (lf 900825489529700416) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150867) (lf 1080958479844114476) (lf 14430150867) (lf 14430150867)) (node (lf 110621361578709332567834670) (lf 1044953871208480856) (lf 110621361578709332567834670) (lf 110621361578709332567834670)))) (node (node (node (lf 1335435) (lf 13724904574675183108148) (lf 6051171644292049518604) (lf 1335435)) (node (lf 6510092317) (lf 3309935) (lf 972878680487919672) (lf 6510092317)) (node (lf 1564851) (lf 7526983234382605828120) (lf 1564851) (lf 1564851)) (node (lf 778323) (lf 8855337974269622157364) (lf 778323) (lf 778323))) (node (node (lf 42334217674763) (lf 140753864851644) (lf 9445561706144642564110) (lf 42334217674763)) (node (lf 128105521160329) (lf 819740898585133084) (lf 1153040260453302342) (lf 128105521160329)) (node (lf 680003) (lf 6420241642551826022428) (lf 680003) (lf 680003)) (node (lf 141302345474257) (lf 85221278531592) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 83417800140907063963435012) (lf 3162391) (lf 7969786155846221561878) (lf 83417800140907063963435012)) (node (lf 1450033) (lf 878297596391964716) (lf 1450033) (lf 1450033)) (node (lf 59928551661581) (lf 8855211861385427648542) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621357445551800420) (lf 936839992360697894) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 5972893717) (lf 3162439) (lf 9445705833427346587684) (lf 5972893717)) (node (lf 65424767508503) (lf 1080969471201927232) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974726248130400518164) (lf 1008911880922333248) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140203773452463) (lf 7969660047360073564168) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 11074084997) (lf 13798732086116386390102) (lf 8560081960708442816524) (lf 11074084997)) (node (lf 99517413531813) (lf 3187075) (lf 8781623057767711047736) (lf 99517413531813)) (node (lf 1581245) (lf 6641611576436974796824) (lf 1581245) (lf 1581245)) (node (lf 1728667) (lf 8855446061760190873654) (lf 1728667) (lf 1728667))) (node (node (lf 918828892453707908) (lf 1148553160883421374) (lf 6493929535256949604372) (lf 918828892453707908)) (node (lf 59926672416805) (lf 1008913529384468508) (lf 8707908152260916215888) (lf 59926672416805)) (node (lf 12027736542807803314182) (lf 8264925057125391384604) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876163) (lf 828739301008433164) (lf 1876163) (lf 1876163))) (node (node (lf 117110136348821) (lf 3326245) (lf 1107967979624644630) (lf 117110136348821)) (node (lf 132503030849705) (lf 878307492130979886) (lf 132503030849705) (lf 132503030849705)) (node (lf 16040730827) (lf 8264961087021922041886) (lf 16040730827) (lf 16040730827)) (node (lf 1925227) (lf 1107982275759226928) (lf 1925227) (lf 1925227))) (node (node (lf 119309428007061) (lf 3375445) (lf 8707800042780114944038) (lf 119309428007061)) (node (lf 7010591510958326464662) (lf 1080976068271767619) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103366625961301253300994070) (lf 1144037461929738336) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 62129722499121) (lf 747672309632122888) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 9597689991) (lf 9372058511608756486326) (lf 7969930265536739541004) (lf 9597689991)) (node (lf 100617059377319) (lf 878288798956634136) (lf 1044949469739221060) (lf 100617059377319)) (node (lf 8523341871) (lf 7822284261949826400280) (lf 8523341871) (lf 8523341871)) (node (lf 14832803997) (lf 8855401031261475225664) (lf 14832803997) (lf 14832803997))) (node (node (lf 122889) (lf 2105585) (lf 9002839851673342902292) (lf 122889)) (node (lf 130303739076749) (lf 900806791725080606) (lf 9445795934007196483672) (lf 130303739076749)) (node (lf 44535120437257) (lf 7527136358968959959068) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258181) (lf 85221681168398) (lf 7047258181) (lf 7047258181))) (node (node (lf 84023517546408279848181766) (lf 3506479) (lf 7674638258362913259556) (lf 84023517546408279848181766)) (node (lf 12148170899) (lf 1008905283517022260) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192781) (lf 8855355976573503766558) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177963) (lf 118755510911044) (lf 16175177963) (lf 16175177963))) (node (node (lf 85837127663780156267462668) (lf 3359067) (lf 96761721421872) (lf 85837127663780156267462668)) (node (lf 106115288719541) (lf 1080981565829988419) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106603593) (lf 7527172396562072010796) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303419363537) (lf 9002839845076273135624) (lf 141303419363537) (lf 141303419363537))))) (node (node (node (node (lf 155659) (lf 7986913395) (lf 8707800026287440527368) (lf 155659)) (node (lf 6509813789) (lf 3260777) (lf 8560262124484747264048) (lf 6509813789)) (node (lf 516157) (lf 7379400274593406222360) (lf 516157) (lf 516157)) (node (lf 14564384921) (lf 8855446057362144362542) (lf 14564384921) (lf 14564384921))) (node (node (lf 7379454317793297612932) (lf 15638143161) (lf 7969732108252646506510) (lf 7379454317793297612932)) (node (lf 128104984289447) (lf 1143997876692082712) (lf 1153055653616320580) (lf 128104984289447)) (node (lf 141300197728433) (lf 7379409283991684235292) (lf 141300197728433) (lf 141300197728433)) (node (lf 17114587295) (lf 9371954913417183887446) (lf 17114587295) (lf 17114587295))) (node (node (lf 12013707411) (lf 3482023) (lf 9445831925420820168724) (lf 12013707411)) (node (lf 97318524477583) (lf 107213927809068) (lf 97318524477583) (lf 97318524477583)) (node (lf 7181279307) (lf 810740302507048990) (lf 7181279307) (lf 7181279307)) (node (lf 7986798663) (lf 747687708499165220) (lf 7986798663) (lf 7986798663))) (node (node (lf 7896026205551422750854) (lf 3350935) (lf 1153011673150832676) (lf 7896026205551422750854)) (node (lf 103915996881045) (lf 918839882200670272) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 864790095776448564) (lf 14430134419) (lf 14430134419)) (node (lf 16175194347) (lf 1062977065811017832) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 7158066364012550996100) (lf 16443662549) (lf 666609715228344332) (lf 7158066364012550996100)) (node (lf 794689) (lf 3457393) (lf 1153022668267094072) (lf 794689)) (node (lf 1466523) (lf 8855148807692109463576) (lf 1466523) (lf 1466523)) (node (lf 680011) (lf 8855401024664405458996) (lf 680011) (lf 680011))) (node (node (lf 42334217805837) (lf 2089087) (lf 1152999578522910734) (lf 42334217805837)) (node (lf 8560118009301034123400) (lf 878307490923020316) (lf 1099008059235991622) (lf 8560118009301034123400)) (node (lf 42336097181701) (lf 7379472334386467536924) (lf 42336097181701) (lf 42336097181701)) (node (lf 1153045214564942040) (lf 972852294557827080) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 99516071190675) (lf 3375389) (lf 8560117995003019984918) (lf 99516071190675)) (node (lf 4362477615) (lf 918841537910636588) (lf 4362477615) (lf 4362477615)) (node (lf 100344827939109294114947084) (lf 7822203200455068467230) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175145191) (lf 1107976778201088038) (lf 16175145191) (lf 16175145191))) (node (node (lf 3825410057) (lf 3293511) (lf 9076590809066900946982) (lf 3825410057)) (node (lf 93696104730989123407855638) (lf 1144021520621748288) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 990910679573217428) (lf 954873083440300104) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1974385) (lf 9076464691784659927048) (lf 1974385) (lf 1974385)))) (node (node (node (lf 738671712145571973) (lf 16577880279) (lf 9445561705045130936332) (lf 738671712145571973)) (node (lf 125905424130181) (lf 3383707) (lf 9445795916415010439224) (lf 125905424130181)) (node (lf 12684992669) (lf 8855220865286147522584) (lf 12684992669) (lf 12684992669)) (node (lf 6510321749) (lf 8855337980866691924032) (lf 6510321749) (lf 6510321749))) (node (node (lf 96217938911371) (lf 70927023611969) (lf 7674521155976508391444) (lf 96217938911371)) (node (lf 90673421238059478307651620) (lf 1144021518205829148) (lf 8781713142954398154832) (lf 90673421238059478307651620)) (node (lf 44535120453701) (lf 7084360458003596869660) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892547) (lf 936833944040112140) (lf 1892547) (lf 1892547))) (node (node (lf 7822230218758660702340) (lf 3260711) (lf 8560262110191096102934) (lf 7822230218758660702340)) (node (lf 132504104607917) (lf 1008901984982138926) (lf 132504104607917) (lf 132504104607917)) (node (lf 16040730767) (lf 7822284265248361283614) (lf 16040730767) (lf 16040730767)) (node (lf 16040960235) (lf 936849887965347896) (lf 16040960235) (lf 16040960235))) (node (node (lf 972878684850667668) (lf 3490133) (lf 8781623047872106397734) (lf 972878684850667668)) (node (lf 9076653869361651826838) (lf 963886874261880899) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748119) (lf 7895990184446622285868) (lf 119311441748119) (lf 119311441748119)) (node (lf 70926083956785) (lf 7674638242969750470664) (lf 70926083956785) (lf 70926083956785)))) (node (node (node (lf 11208351879) (lf 16577896633) (lf 9445669791436188024844) (lf 11208351879)) (node (lf 127005875314855) (lf 819738699561877528) (lf 1107999865461932100) (lf 127005875314855)) (node (lf 12953575583) (lf 9371810764144247308312) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 9372026958916594040896) (lf 1826911) (lf 1826911))) (node (node (lf 663567) (lf 17248952513) (lf 936830091722784788) (lf 663567)) (node (lf 8707709976289488486540) (lf 954852741804097566) (lf 9076861061328427384936) (lf 8707709976289488486540)) (node (lf 57730333810761) (lf 8855301932278463594524) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852564549) (lf 747682760227078164) (lf 7852564549) (lf 7852564549))) (node (node (lf 87421443301511) (lf 3326257) (lf 828752496087728164) (lf 87421443301511)) (node (lf 8929043885775664726162) (lf 1144013269854871604) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7583965257) (lf 8265105202209998159902) (lf 7583965257) (lf 7583965257)) (node (lf 16175177933) (lf 135247849619483) (lf 16175177933) (lf 16175177933))) (node (node (lf 990878240020267148) (lf 3490139) (lf 1062946276330995760) (lf 990878240020267148)) (node (lf 106115288719529) (lf 1080987066810892384) (lf 106115288719529) (lf 106115288719529)) (node (lf 48934106505241) (lf 8265060173910305767468) (lf 48934106505241) (lf 48934106505241)) (node (lf 132507057856721) (lf 936823494653018120) (lf 132507057856721) (lf 132507057856721))))) (node (node (node (node (lf 1204357) (lf 16577880275) (lf 8781623031379431981064) (lf 1204357)) (node (lf 532511) (lf 3195245) (lf 9076770958549554233392) (lf 532511)) (node (lf 516139) (lf 8264843990133075312664) (lf 516139) (lf 516139)) (node (lf 14564368537) (lf 7527136372163099492404) (lf 14564368537) (lf 14564368537))) (node (node (lf 1006739467) (lf 1153056760108089528) (lf 7969741115451901263886) (lf 1006739467)) (node (lf 97318121808009) (lf 878288799225069596) (lf 1098992666072973382) (lf 97318121808009)) (node (lf 1153027620231151800) (lf 8855148809891132719132) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6510288977) (lf 698136016694919176) (lf 6510288977) (lf 6510288977))) (node (node (lf 14161436819) (lf 3293449) (lf 738672806958759958) (lf 14161436819)) (node (lf 131403384971407) (lf 107215269986368) (lf 131403384971407) (lf 131403384971407)) (node (lf 1925323) (lf 954855490583167006) (lf 1925323) (lf 1925323)) (node (lf 16577798375) (lf 936838892849070116) (lf 16577798375) (lf 16577798375))) (node (node (lf 48929945346069) (lf 3522881) (lf 9002947946860493013028) (lf 48929945346069)) (node (lf 9002857885867424759956) (lf 954870336271843392) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327403610181) (lf 1008905283852566580) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192058031) (lf 630578719186059272) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 4630585349) (lf 2007221) (lf 7674584201973245181964) (lf 4630585349)) (node (lf 1368227) (lf 3277173) (lf 1062950674377523256) (lf 1368227)) (node (lf 4362575917) (lf 954855490180513816) (lf 4362575917) (lf 4362575917)) (node (lf 1827037) (lf 7896071254737473241142) (lf 1827037) (lf 1827037))) (node (node (lf 112710479093893) (lf 115457138711704186097745982) (lf 1152999578522927118) (lf 112710479093893)) (node (lf 11745468587) (lf 918820090991370268) (lf 1153052355081388102) (lf 11745468587)) (node (lf 97926681115943860034904130) (lf 8264916049926136627228) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 843877) (lf 1098963530357309448) (lf 843877) (lf 843877))) (node (node (lf 86321931657349) (lf 3359007) (lf 82468070260758) (lf 86321931657349)) (node (lf 62126769446957) (lf 1008913530458210348) (lf 62126769446957) (lf 62126769446957)) (node (lf 130306960662733) (lf 7379508364282998194206) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175145189) (lf 936845484885409819) (lf 16175145189) (lf 16175145189))) (node (node (lf 84122774184073) (lf 3457353) (lf 936839987327434790) (lf 84122774184073)) (node (lf 135802102669491) (lf 1144024269602144328) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269854716052) (lf 954875282463555660) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 70926084202601) (lf 675614715594063880) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 2617319431) (lf 17114783927) (lf 1044912086343778316) (lf 2617319431)) (node (lf 8412526037914533249156) (lf 3506559) (lf 118753161953348) (lf 8412526037914533249156)) (node (lf 4362592311) (lf 8855247886883911794712) (lf 4362592311) (lf 4362592311)) (node (lf 6241820701) (lf 8265060184905422045248) (lf 6241820701) (lf 6241820701))) (node (node (lf 10671480967) (lf 17249067233) (lf 7674584206371291693076) (lf 10671480967)) (node (lf 97318390292621) (lf 783713201077731358) (lf 8707908156658962727000) (lf 97318390292621)) (node (lf 48933703852103) (lf 8855247889082935050268) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925283) (lf 1062926485121359884) (lf 1925283) (lf 1925283))) (node (node (lf 30238650343447) (lf 3391789) (lf 9076870023447705403414) (lf 30238650343447)) (node (lf 1080961229026328744) (lf 1144021519413788718) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 130855844003982) (lf 9371810767442782191646) (lf 130855844003982) (lf 130855844003982)) (node (lf 16040943787) (lf 1153022668267544632) (lf 16040943787) (lf 16040943787))) (node (node (lf 237595) (lf 3473751) (lf 9076861025044543668262) (lf 237595)) (node (lf 31339772813337) (lf 1008922877850550356) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108007568621101266) (lf 7527082324569524437036) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 111225898279994892218925104) (lf 9445525674049088651272) (lf 111225898279994892218925104) (lf 111225898279994892218925104)))) (node (node (node (lf 4899151881) (lf 16577798361) (lf 9076861010750892507148) (lf 4899151881)) (node (lf 127005338427527) (lf 900803493190197272) (lf 1071975465952673860) (lf 127005338427527)) (node (lf 17114325175) (lf 9371846792941266337816) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 8265105225299742343240) (lf 8523604055) (lf 8523604055))) (node (node (lf 5435924489) (lf 17248821441) (lf 1153002877057794068) (lf 5435924489)) (node (lf 26941189316623) (lf 963857187447791646) (lf 9445840980998586548332) (lf 26941189316623)) (node (lf 99135754527527676485877828) (lf 8855337961075482624028) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241445) (lf 1044920335634071572) (lf 15638241445) (lf 15638241445))) (node (node (lf 118207768879239) (lf 3359031) (lf 9076626836764408348708) (lf 118207768879239)) (node (lf 31339638464533) (lf 900819991971561526) (lf 31339638464533) (lf 31339638464533)) (node (lf 16174948557) (lf 9371954882630858309662) (lf 16174948557) (lf 16174948557)) (node (lf 15906676909) (lf 118757658394694) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302559) (lf 3440993) (lf 936845484885590064) (lf 1302559)) (node (lf 12416639145) (lf 1144037459110920259) (lf 12416639145) (lf 12416639145)) (node (lf 53332287234073) (lf 9372026947921477763116) (lf 53332287234073) (lf 53332287234073)) (node (lf 132507057660081) (lf 1098953083654275080) (lf 132507057660081) (lf 132507057660081))))) (node (node (node (node (lf 1204359) (lf 2007157) (lf 9076842994153359736840) (lf 1204359)) (node (lf 4362313753) (lf 3162479) (lf 9445804919216218685488) (lf 4362313753)) (node (lf 1564861) (lf 6420178589958019465240) (lf 1564861) (lf 1564861)) (node (lf 14564270233) (lf 8855301945472603127860) (lf 14564270233) (lf 14564270233))) (node (node (lf 11476787339) (lf 17248985309) (lf 8781442890692871716878) (lf 11476787339)) (node (lf 128104447385737) (lf 878296495806578716) (lf 1062968266563715142) (lf 128104447385737)) (node (lf 1597507) (lf 819747501627588636) (lf 1597507) (lf 1597507)) (node (lf 123710025179345) (lf 747682759421771784) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 29139004497941) (lf 3457297) (lf 9076536757075279380502) (lf 29139004497941)) (node (lf 8781442908838841073806) (lf 117660831776854) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 42336231399437) (lf 7084324430306089467934) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781927) (lf 792724804284579878) (lf 16577781927) (lf 16577781927))) (node (node (lf 48929945346057) (lf 3227973) (lf 8707836070477622345764) (lf 48929945346057)) (node (lf 1499191) (lf 1008911880586788928) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 963870387090407478) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114718443) (lf 6789068426640514777096) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 4630683653) (lf 16443416757) (lf 792710504794947596) (lf 4630683653)) (node (lf 10773132750418740527108) (lf 3277175) (lf 8560226100085774745656) (lf 10773132750418740527108)) (node (lf 4094009373) (lf 7084324427007554584600) (lf 4094009373) (lf 4094009373)) (node (lf 1827027) (lf 7896107283534492270646) (lf 1827027) (lf 1827027))) (node (node (lf 918820095354028164) (lf 1153061708850118878) (lf 9076770939857856561166) (lf 918820095354028164)) (node (lf 8633859947400709554314) (lf 963856087936163868) (lf 8781623070961850581072) (lf 8633859947400709554314)) (node (lf 97926681115943859833552900) (lf 6715398554930970476572) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 698139315498287116) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 117108257235077) (lf 3195173) (lf 1153003976569421846) (lf 117108257235077)) (node (lf 97318524526761) (lf 810743594935025710) (lf 97318524526761) (lf 97318524526761)) (node (lf 1062970472298815690) (lf 9371756724247253647390) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16175145129) (lf 1044931880975925296) (lf 16175145129) (lf 16175145129))) (node (node (lf 119307280507017) (lf 3440973) (lf 972868784883286054) (lf 119307280507017)) (node (lf 135802102669479) (lf 963882483530252364) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254295) (lf 1080980470076670036) (lf 65426915254295) (lf 65426915254295)) (node (lf 70926084186217) (lf 7674584199774221926408) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 4764852231) (lf 140204310421719) (lf 972854491232124940) (lf 4764852231)) (node (lf 10847144912193109418018) (lf 734172511369134104) (lf 134148203790404) (lf 10847144912193109418018)) (node (lf 4228309039) (lf 8264961083723387158552) (lf 4228309039) (lf 4228309039)) (node (lf 1843421) (lf 8265096213702441074752) (lf 1843421) (lf 1843421))) (node (node (lf 1006739465) (lf 17249067201) (lf 828743699860488212) (lf 1006739465)) (node (lf 97318390243469) (lf 864780749256523806) (lf 9445777919608686968920) (lf 97318390243469)) (node (lf 48933166964745) (lf 7822239228152575868956) (lf 48933166964745) (lf 48933166964745)) (node (lf 8929278100447367282850) (lf 1152998479010947084) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 47832447049751) (lf 3522861) (lf 9445480653445977653284) (lf 47832447049751)) (node (lf 3691421747) (lf 878307492533633076) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 8265042151815214858270) (lf 1712209) (lf 1712209)) (node (lf 59930162339885) (lf 114359611818052) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1269907) (lf 3211609) (lf 7969822198936891752496) (lf 1269907)) (node (lf 11511056563710617616408) (lf 1144030866671910996) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1108007568621101206) (lf 7896071249239915102252) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 132507192107185) (lf 7969822176946659196936) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 110512261111943) (lf 17248985305) (lf 6493929531958414721038) (lf 110512261111943)) (node (lf 8486322021408760414342) (lf 954846689523949592) (lf 1099005860212703300) (lf 8486322021408760414342)) (node (lf 9371810785588483047582) (lf 8855446045267516456984) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1843423) (lf 8855392030659290234956) (lf 1843423) (lf 1843423))) (node (node (lf 401417) (lf 3195139) (lf 1107966880113016852) (lf 401417)) (node (lf 61027123585063) (lf 1008913529518686238) (lf 61027123585063) (lf 61027123585063)) (node (lf 128107132035209) (lf 7896161312436369653788) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892455) (lf 792718756635082774) (lf 1892455) (lf 1892455))) (node (node (lf 100615985488007) (lf 3178809) (lf 972867685371641892) (lf 100615985488007)) (node (lf 93091568025198314593337364) (lf 1008906378532118582) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132506252353741) (lf 864785697729937452) (lf 132506252353741) (lf 132506252353741)) (node (lf 1957999) (lf 1062963871671484496) (lf 1957999) (lf 1957999))) (node (node (lf 855771350710796430) (lf 3162467) (lf 1098975073886847024) (lf 855771350710796430)) (node (lf 12953526453) (lf 1144046259834699888) (lf 12953526453) (lf 12953526453)) (node (lf 12691792317210438467608) (lf 7896071250339426730030) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 141303419117745) (lf 972852292208869384) (lf 141303419117745) (lf 141303419117745)))))) (node (node (node (node (node (lf 155653) (lf 9445818464106941382832) (lf 1152996279988043784) (lf 155653)) (node (lf 2080612377) (lf 3178857) (lf 8707800048277673082928) (lf 2080612377)) (node (lf 12953526441) (lf 6641530511643681980440) (lf 12953526441) (lf 12953526441)) (node (lf 123709622509721) (lf 8855337970971087274030) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 756688309476966532) (lf 17248887001) (lf 738668408778031118) (lf 756688309476966532)) (node (lf 128104447402149) (lf 1008913529116033048) (lf 1153051255569743940) (lf 128104447402149)) (node (lf 8657575985) (lf 6420178592157042720796) (lf 8657575985) (lf 8657575985)) (node (lf 14967038111) (lf 8265105231896812109908) (lf 14967038111) (lf 14967038111))) (node (node (lf 1204243) (lf 3318163) (lf 9445705824631253565460) (lf 1204243)) (node (lf 97318524510375) (lf 1144001175226966046) (lf 97318524510375) (lf 97318524510375)) (node (lf 127557845983368) (lf 9371954881531346681884) (lf 127557845983368) (lf 127557845983368)) (node (lf 7986864231) (lf 972862741730230294) (lf 7986864231) (lf 7986864231))) (node (node (lf 7896026205551489900690) (lf 3473723) (lf 972867685371658276) (lf 7896026205551489900690)) (node (lf 101716973625493) (lf 900825483422752832) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309199059) (lf 864786797241565230) (lf 16309199059) (lf 16309199059)) (node (lf 13503521126143666995246) (lf 1044953869060997208) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 1597579) (lf 1675403389523623988) (lf 639588117464072204) (lf 1597579)) (node (lf 532505) (lf 3342703) (lf 1044936275599589432) (lf 532505)) (node (lf 1564843) (lf 7822131139562495524888) (lf 1564843) (lf 1564843)) (node (lf 778315) (lf 8265096207105371308084) (lf 778315) (lf 778315))) (node (node (lf 3020136461) (lf 140753864720572) (lf 78070023749646) (lf 3020136461)) (node (lf 6789194545579406164104) (lf 878301993364799516) (lf 1062977062656868422) (lf 6789194545579406164104)) (node (lf 1663171) (lf 6641602571436743295004) (lf 1663171) (lf 1663171)) (node (lf 141302345441489) (lf 936833943771676680) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 83418980732527781374738436) (lf 3211543) (lf 9076590800270807924758) (lf 83418980732527781374738436)) (node (lf 35737416622125) (lf 878307491996762156) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114947140) (lf 6641611579735509680158) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282160193960349040712) (lf 972868789379727398) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 31337759285257) (lf 3211591) (lf 9076861023945032040484) (lf 31337759285257)) (node (lf 65424633258023) (lf 1080971125838446656) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470319253) (lf 1080969474960392256) (lf 134704470319253) (lf 134704470319253)) (node (lf 16040911023) (lf 8559955857719852957704) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 10000375941) (lf 13798732086116386390070) (lf 9076590794773249785868) (lf 10000375941)) (node (lf 95119098552453) (lf 3219847) (lf 9445705844422462865464) (lf 95119098552453)) (node (lf 12685058221) (lf 7084333434206809341976) (lf 12685058221) (lf 12685058221)) (node (lf 1663131) (lf 9371954895824997842998) (lf 1663131) (lf 1663131))) (node (node (lf 1171471) (lf 2105473) (lf 6789077440436839301140) (lf 1171471)) (node (lf 59926672416781) (lf 1080949679992627228) (lf 8781695128555888640080) (lf 59926672416781)) (node (lf 98531217821732469624815622) (lf 8855220867485170778140) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876131) (lf 828747552983023628) (lf 1876131) (lf 1876131))) (node (node (lf 6641530511650192507012) (lf 3162407) (lf 8560226081394077073430) (lf 6641530511650192507012)) (node (lf 132504104607919) (lf 900815587818102830) (lf 132504104607919) (lf 132504104607919)) (node (lf 14027415695) (lf 8855256897381701435422) (lf 14027415695) (lf 14027415695)) (node (lf 7449976939) (lf 1153018270220419099) (lf 7449976939) (lf 7449976939))) (node (node (lf 119309428007049) (lf 3391829) (lf 9445669805729839185958) (lf 119309428007049)) (node (lf 9076653869361651925158) (lf 1080976073842098252) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 7084333445201925619756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926084153425) (lf 7969741112153366380552) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 10134560903) (lf 17249001717) (lf 8560226075896518934540) (lf 10134560903)) (node (lf 96218610196615) (lf 783709902542848024) (lf 1062963868517138500) (lf 96218610196615)) (node (lf 8523341855) (lf 7896071238244798824472) (lf 8523341855) (lf 8523341855)) (node (lf 1810637) (lf 9371909865326282195008) (lf 1810637) (lf 1810637))) (node (node (lf 3288457225) (lf 2105569) (lf 9076626827968315326484) (lf 3288457225)) (node (lf 6936768500368374268044) (lf 900827138461597726) (lf 9076870059731589120088) (lf 6936768500368374268044)) (node (lf 57730333745221) (lf 7822284264148849655836) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258149) (lf 936833944174329870) (lf 7047258149) (lf 7047258149))) (node (node (lf 87421443301523) (lf 3178801) (lf 7969786163542802956324) (lf 87421443301523)) (node (lf 16308936883) (lf 1008905279020490804) (lf 16308936883) (lf 16308936883)) (node (lf 6510223437) (lf 8265096195010743402526) (lf 6510223437) (lf 6510223437)) (node (lf 15906726093) (lf 127553751547972) (lf 15906726093) (lf 15906726093))) (node (node (lf 103914386137229) (lf 3391835) (lf 936845484885573680) (lf 103914386137229)) (node (lf 101717107974313) (lf 1080981571400237142) (lf 101717107974313) (lf 101717107974313)) (node (lf 48934106603545) (lf 8265042159511796252716) (lf 48934106603545) (lf 48934106603545)) (node (lf 141303419363505) (lf 9076626821371245559816) (lf 141303419363505) (lf 141303419363505))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16577896691) (lf 9445669789237164769288) (lf 77978150488493595035746308)) (node (lf 253977) (lf 3309929) (lf 8707836077074692112432) (lf 253977)) (node (lf 499763) (lf 7526974227183351070744) (lf 499763) (lf 499763)) (node (lf 15101272277) (lf 9371954891426951331886) (lf 15101272277) (lf 15101272277))) (node (node (lf 900812294652502150) (lf 1153056760913526968) (lf 8560027918612425900046) (lf 900812294652502150)) (node (lf 101716168335497) (lf 1144021517937393688) (lf 972891874627551302) (lf 101716168335497)) (node (lf 141300197695665) (lf 7822131141761518780444) (lf 141300197695665) (lf 141300197695665)) (node (lf 1843297) (lf 9372026971011221946454) (lf 1843297) (lf 1843297))) (node (node (lf 14161191059) (lf 3547567) (lf 6493992586751244533782) (lf 14161191059)) (node (lf 131403519221927) (lf 95668787241006) (lf 131403519221927) (lf 131403519221927)) (node (lf 12175328511995280900106) (lf 819747501761806366) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7986798631) (lf 792723704772952100) (lf 7986798631) (lf 7986798631))) (node (node (lf 1253401) (lf 3375425) (lf 7969930278730879074340) (lf 1253401)) (node (lf 134702322458773) (lf 918841539252813888) (lf 134702322458773) (lf 134702322458773)) (node (lf 8929188018558074372242) (lf 900818892795478068) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192090799) (lf 1071986464089030764) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 1089541) (lf 16443662517) (lf 666609715362562060) (lf 1089541)) (node (lf 303139) (lf 3482023) (lf 936849882932101176) (lf 303139)) (node (lf 1400987) (lf 9371657641756916432920) (lf 1400987) (lf 1400987)) (node (lf 679963) (lf 8855446060660679245876) (lf 679963) (lf 679963))) (node (node (lf 95118293049483) (lf 70927023792239) (lf 972855590743752718) (lf 95118293049483)) (node (lf 8560118009301034107016) (lf 900809546141335580) (lf 1108015258624950342) (lf 8560118009301034107016)) (node (lf 46734143692805) (lf 7527046286976412385308) (lf 46734143692805) (lf 46734143692805)) (node (lf 1153045214564942032) (lf 1044920334828765192) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 117108257235091) (lf 3391773) (lf 8707691947592964833302) (lf 117108257235091)) (node (lf 62126769446959) (lf 963877534184423468) (lf 62126769446959) (lf 62126769446959)) (node (lf 100344827939107644646129676) (lf 7895990176750040891422) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789404873) (lf 828759098861748272) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5972893705) (lf 3342663) (lf 7969822193439333613606) (lf 5972893705)) (node (lf 93696104730988573316399126) (lf 918844288233209928) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002018649834406036) (lf 963880282695057480) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856946281) (lf 9445399573259522048008) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 1105927) (lf 16577880247) (lf 76970512121868) (lf 1105927)) (node (lf 99517413499013) (lf 3408255) (lf 9445804923614265196600) (lf 99517413499013)) (node (lf 1548461) (lf 7084360455804573614104) (lf 1548461) (lf 1548461)) (node (lf 6510321741) (lf 9371846814931498893376) (lf 6510321741) (lf 6510321741))) (node (node (lf 10671480971) (lf 70926084087873) (lf 7969669061156398088212) (lf 10671480971)) (node (lf 90673421184014633310388236) (lf 107213659291678) (lf 9076861048134287851600) (lf 90673421184014633310388236)) (node (lf 48933166964805) (lf 7822230220953321111580) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892515) (lf 936825696562053132) (lf 1892515) (lf 1892515))) (node (node (lf 7822230220957683957892) (lf 3309863) (lf 9002983967960930648086) (lf 7822230220957683957892)) (node (lf 132504104607913) (lf 1008913530592428078) (lf 132504104607913) (lf 132504104607913)) (node (lf 16040845455) (lf 7896071241543333707806) (lf 16040845455) (lf 16040845455)) (node (lf 15906726091) (lf 1062950677531951160) (lf 15906726091) (lf 15906726091))) (node (node (lf 7969822186296669536392) (lf 3359063) (lf 9002983976757023670310) (lf 7969822186296669536392)) (node (lf 9076653868811560468630) (lf 963886881576763476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653084887) (lf 8264925065921484406828) (lf 135804653084887) (lf 135804653084887)) (node (lf 111225898279995991999184976) (lf 7969786148149640167432) (lf 111225898279995991999184976) (lf 111225898279995991999184976)))) (node (node (node (lf 11208417415) (lf 17249001705) (lf 8560262104693537964044) (lf 11208417415)) (node (lf 127004935774343) (lf 864774695835664408) (lf 1153035862406725700) (lf 127004935774343)) (node (lf 17114341567) (lf 7896107267041817853976) (lf 17114341567) (lf 17114341567)) (node (lf 6510338135) (lf 8265060189303468556360) (lf 6510338135) (lf 6510338135))) (node (node (lf 5436219407) (lf 17248821441) (lf 972858889278619668) (lf 5436219407)) (node (lf 8707709974640019669132) (lf 954849988058832926) (lf 9076870070726705397868) (lf 8707709974640019669132)) (node (lf 48933703852041) (lf 9371810766343270563868) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852564517) (lf 792718756500865044) (lf 7852564517) (lf 7852564517))) (node (node (lf 100615985504407) (lf 3391797) (lf 7674674287159932289060) (lf 100615985504407)) (node (lf 1482805) (lf 1144021519816441908) (lf 1482805) (lf 1482805)) (node (lf 7584096337) (lf 8855401012569777553438) (lf 7584096337) (lf 7584096337)) (node (lf 16175177901) (lf 140746078847003) (lf 16175177901) (lf 16175177901))) (node (node (lf 990895282651873428) (lf 3318163) (lf 1098975073886830640) (lf 990895282651873428)) (node (lf 106115288719513) (lf 1080987063388209219) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287332425) (lf 8265105209906579554348) (lf 53332287332425) (lf 53332287332425)) (node (lf 132507057856689) (lf 972852292208853000) (lf 132507057856689) (lf 132507057856689))))) (node (node (node (node (lf 1335429) (lf 16577880243) (lf 9002983960264349253640) (lf 1335429)) (node (lf 794655) (lf 3244397) (lf 9445705840024416354352) (lf 794655)) (node (lf 516123) (lf 8855139800492854706200) (lf 516123) (lf 516123)) (node (lf 15101272265) (lf 7822284277342989189172) (lf 15101272265) (lf 15101272265))) (node (node (lf 9597722763) (lf 1153055660596461752) (lf 6789194530728616263694) (lf 9597722763)) (node (lf 128104984289445) (lf 92369916755996) (lf 1107999865461932102) (lf 128104984289445)) (node (lf 1153027620231151792) (lf 9371657643955939688476) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8657838169) (lf 698139315229851656) (lf 8657838169) (lf 8657838169))) (node (node (lf 7748434236364146507923) (lf 3326217) (lf 7674584207470803320854) (lf 7748434236364146507923)) (node (lf 131403384938639) (lf 109964250382408) (lf 131403384938639) (lf 131403384938639)) (node (lf 1663115) (lf 963862689837924382) (lf 1663115) (lf 1663115)) (node (lf 15638257831) (lf 1044925283906158628) (lf 15638257831) (lf 15638257831))) (node (node (lf 1677910025) (lf 3547567) (lf 9076734923155465437220) (lf 1677910025)) (node (lf 9002839869819446395028) (lf 963875879145463872) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972254741) (lf 1080962877890625588) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114734831) (lf 9076437670186895654920) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 2483134469) (lf 16443416757) (lf 6494001588452941152268) (lf 2483134469)) (node (lf 1400995) (lf 3162487) (lf 1107986671322316856) (lf 1400995)) (node (lf 4362575901) (lf 1008898685709058072) (lf 4362575901) (lf 4362575901)) (node (lf 1810643) (lf 8265006136212335362102) (lf 1810643) (lf 1810643))) (node (node (lf 112711552835717) (lf 115457101795695841518534718) (lf 9445669792535699652622) (lf 112711552835717)) (node (lf 11611234443) (lf 918841536836894748) (lf 1153055653616320582) (lf 11611234443)) (node (lf 97926090784102505085681668) (lf 8855211860285916020764) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 942181) (lf 1107970729612066824) (lf 942181) (lf 942181))) (node (node (lf 99516339658901) (lf 3408159) (lf 972859988790247446) (lf 99516339658901)) (node (lf 7583703085) (lf 1080971124496269356) (lf 7583703085) (lf 7583703085)) (node (lf 121510062301325) (lf 7896017198347805163550) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638241481) (lf 936845489918836784) (lf 15638241481) (lf 15638241481))) (node (node (lf 101715094462613) (lf 3293515) (lf 972868784883269670) (lf 101715094462613)) (node (lf 105015777091735) (lf 954875276826345539) (lf 105015777091735) (lf 105015777091735)) (node (lf 1761367) (lf 1008918477992099916) (lf 1761367) (lf 1761367)) (node (lf 62129856913489) (lf 8559964864919107715080) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 4764803079) (lf 16577781975) (lf 1107962482066489356) (lf 4764803079)) (node (lf 8412526040113556504708) (lf 3539327) (lf 127550328717380) (lf 8412526040113556504708)) (node (lf 4362592303) (lf 7084369463003828371480) (lf 4362592303) (lf 4362592303)) (node (lf 6241755165) (lf 8855355995265201438784) (lf 6241755165) (lf 6241755165))) (node (node (lf 11745222791) (lf 17249067201) (lf 6789194534027151147028) (lf 11745222791)) (node (lf 130304007577771) (lf 878297595452440606) (lf 8781695132953935151192) (lf 130304007577771)) (node (lf 57729796874311) (lf 9371756723147742019612) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990851) (lf 1062934733606715404) (lf 1990851) (lf 1990851))) (node (node (lf 47830836387863) (lf 3440941) (lf 9445840933719586553878) (lf 47830836387863)) (node (lf 1080969475564880044) (lf 819754099167117364) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1071978771065159822) (lf 7527172388865490616350) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1071986469458493610) (lf 4698177563) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 253979) (lf 3490135) (lf 828759093023277104) (lf 253979)) (node (lf 35737953558553) (lf 1080980466318344259) (lf 35737953558553) (lf 35737953558553)) (node (lf 999917878962176150) (lf 7822230229749414133804) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 132507192107241) (lf 828737102790721544) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 9740205143286557491204) (lf 16577798329) (lf 6051198666989325418510) (lf 9740205143286557491204)) (node (lf 127005875298439) (lf 918817891968114712) (lf 1098997064119550020) (lf 127005875298439)) (node (lf 12819226783) (lf 8265060162915189489688) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 8855446071655795523656) (lf 6376054815) (lf 6376054815))) (node (node (lf 401421) (lf 141303419248833) (lf 936830091722801172) (lf 401421)) (node (lf 61026184060967) (lf 963877533244899358) (lf 61026184060967) (lf 61026184060967)) (node (lf 99135164195684672269221896) (lf 7822338307344378200092) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443613413) (lf 1062934734143586324) (lf 16443613413) (lf 16443613413))) (node (node (lf 118209782161559) (lf 3424567) (lf 9445561718239270469668) (lf 118209782161559)) (node (lf 64325255864357) (lf 900819985864613942) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101206729) (lf 9372026940224896368670) (lf 15101206729) (lf 15101206729)) (node (lf 130307497500845) (lf 127553751547974) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2080563215) (lf 3473761) (lf 972874282441424944) (lf 2080563215)) (node (lf 12416639129) (lf 1144037463741677664) (lf 12416639129) (lf 12416639129)) (node (lf 12691792317210438565960) (lf 7084360467899201519662) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 141303419314385) (lf 1107960283043233800) (lf 141303419314385) (lf 141303419314385))))) (node (node (node (node (lf 1335431) (lf 1675403390463279188) (lf 9445777875628221857800) (lf 1335431)) (node (lf 6509797401) (lf 3211631) (lf 9445840948013237714992) (lf 6509797401)) (node (lf 1548467) (lf 6641539518842936737816) (lf 1548467) (lf 1548467)) (node (lf 8265118743802991411352) (lf 9371810779537410097204) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 7453250302387237781643) (lf 16443613405) (lf 9076590795872761413646) (lf 7453250302387237781643)) (node (lf 101716705222793) (lf 878297595318222876) (lf 1071975465952673862) (lf 101716705222793)) (node (lf 565315) (lf 864783497901375516) (lf 565315) (lf 565315)) (node (lf 141302345490649) (lf 792718755695558664) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 46731190542357) (lf 3178773) (lf 6494001593950499291158) (lf 46731190542357)) (node (lf 8781505959783715651726) (lf 123158389915744) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928820162629) (lf 7379472335485979164702) (lf 59928820162629) (lf 59928820162629)) (node (lf 1108016365787996326) (lf 828753601303609382) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 48932092846103) (lf 3260741) (lf 8781623046772594769956) (lf 48932092846103)) (node (lf 31339772796967) (lf 1008911876090257472) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762089264516544363790356) (lf 1008906383364194358) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203773485231) (lf 666607516205088776) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 4630814725) (lf 2023543) (lf 792710504929165324) (lf 4630814725)) (node (lf 10773348927599370608674) (lf 3309943) (lf 9445669815625443835960) (lf 10773348927599370608674)) (node (lf 12953559221) (lf 7379472332187444281368) (lf 12953559221) (lf 12953559221)) (node (lf 1827019) (lf 8855337975369133785142) (lf 1827019) (lf 1827019))) (node (node (lf 918828891447050372) (lf 1153061708850118846) (lf 9445705821332718682126) (lf 918828891447050372)) (node (lf 1417261) (lf 963877533110681628) (lf 9002983999846767853648) (lf 1417261)) (node (lf 56630687899719) (lf 7084333436405832597532) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892581) (lf 738675560435449868) (lf 1892581) (lf 1892581))) (node (node (lf 117110136316053) (lf 3227941) (lf 936831191234428950) (lf 117110136316053)) (node (lf 106114751783085) (lf 819750794189783086) (lf 106114751783085) (lf 106114751783085)) (node (lf 990906280989769868) (lf 7084369466302363254814) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 132506789159081) (lf 1062946279485440048) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 119309428007063) (lf 3457357) (lf 1044926379994955814) (lf 119309428007063)) (node (lf 135802102669463) (lf 1008918477656555596) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426781003847) (lf 1008923975550238806) (lf 65426781003847) (lf 65426781003847)) (node (lf 62129722695729) (lf 7969732104954111623176) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 2617434119) (lf 140204310421687) (lf 1044912086343794700) (lf 2617434119)) (node (lf 10847144907794593103878) (lf 702645109250031640) (lf 135247849635908) (lf 10847144907794593103878)) (node (lf 4228309023) (lf 8855256894083166552088) (lf 4228309023) (lf 4228309023)) (node (lf 15101304989) (lf 8855392024062220468288) (lf 15101304989) (lf 15101304989))) (node (node (lf 122893) (lf 141304358904033) (lf 828743699994705940) (lf 122893)) (node (lf 130304007577765) (lf 864777994370547742) (lf 8781713147352444665944) (lf 130304007577765)) (node (lf 57729259986953) (lf 8264961085922410414108) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876069) (lf 1153006726154289164) (lf 1876069) (lf 1876069))) (node (node (lf 84022336846697872777953286) (lf 3359023) (lf 6789194542823244169252) (lf 84022336846697872777953286)) (node (lf 3557187603) (lf 954862087988478004) (lf 3557187603) (lf 3557187603)) (node (lf 53331750395977) (lf 8855337962174994251806) (lf 53331750395977) (lf 53331750395977)) (node (lf 13429734148749317144620) (lf 114357464334404) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1269899) (lf 3277145) (lf 9002839867066505691184) (lf 1269899)) (node (lf 1405154423445291032) (lf 1008923975214694486) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1108007568553951382) (lf 8265006130714777223212) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303419363561) (lf 8560117987306438590472) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 92919001325701) (lf 17248985273) (lf 9076473702282449567758) (lf 92919001325701)) (node (lf 8486322024707295297670) (lf 954870333587488792) (lf 1108013059601662020) (lf 8486322024707295297670)) (node (lf 1581121) (lf 9371954879332323426328) (lf 1581121) (lf 1581121)) (node (lf 17114603743) (lf 8265105227498765598796) (lf 17114603743) (lf 17114603743))) (node (node (lf 663561) (lf 3219847) (lf 7969930269934786052116) (lf 663561)) (node (lf 61026049777679) (lf 1080953531370700830) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107668906121) (lf 8265096193911231774748) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449944167) (lf 828747553654112278) (lf 7449944167) (lf 7449944167))) (node (node (lf 118208171532423) (lf 3211577) (lf 1044925280483311652) (lf 118208171532423)) (node (lf 101716973740181) (lf 1080963977066709046) (lf 101716973740181) (lf 101716973740181)) (node (lf 1080987069898653896) (lf 900814494748966956) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 69826572574827) (lf 1098992668690514000) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 999886538786652302) (lf 3195235) (lf 1107982273275805744) (lf 999886538786652302)) (node (lf 101716973658265) (lf 5829873772398985314328) (lf 101716973658265) (lf 101716973658265)) (node (lf 12691792317210304249880) (lf 8265006131814288850990) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 9445818464107210014928) (lf 1044909887320539144) (lf 9445818464107210014928) (lf 9445818464107210014928)))))) (node (node (node (node (node (lf 90119) (lf 9445818463007429755056) (lf 7969930263337716285448) (lf 90119)) (node (lf 253981) (lf 3211625) (lf 8781587024572645507120) (lf 253981)) (node (lf 12953526425) (lf 6715317487938654404632) (lf 12953526425) (lf 12953526425)) (node (lf 14564384969) (lf 8265060175009817395246) (lf 14564384969) (lf 14564384969))) (node (node (lf 900803497552822404) (lf 17248886969) (lf 738668408912248846) (lf 900803497552822404)) (node (lf 101716705222823) (lf 1080947480969371672) (lf 1108016358136594500) (lf 101716705222823)) (node (lf 96718788228421268288241712) (lf 6641539521041959993372) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 2089183) (lf 9371954912317672259668) (lf 2089183) (lf 2089183))) (node (node (lf 1543675923) (lf 3350935) (lf 9076843000750429503508) (lf 1543675923)) (node (lf 97318524510351) (lf 1144021518340046878) (lf 97318524510351) (lf 97318524510351)) (node (lf 1044953874766045320) (lf 9372026939125384740892) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 7449927751) (lf 1062934734277804054) (lf 7449927751) (lf 7449927751))) (node (node (lf 7896026202252887867526) (lf 3506491) (lf 1044925280483328036) (lf 7896026202252887867526)) (node (lf 134702591025317) (lf 900827140743299136) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916691) (lf 963865989043896366) (lf 14295916691) (lf 14295916691)) (node (lf 13503584176538450182190) (lf 1062968269717995608) (lf 13503584176538450182190) (lf 13503584176538450182190)))) (node (node (node (lf 1335443) (lf 2007283) (lf 639588117598289932) (lf 1335443)) (node (lf 794649) (lf 3375473) (lf 1062950674377506872) (lf 794649)) (node (lf 1564827) (lf 7895918115857467949080) (lf 1564827) (lf 1564827)) (node (lf 1007711) (lf 9371900851529957670964) (lf 1007711) (lf 1007711))) (node (node (lf 5167620109) (lf 140753327849660) (lf 972855590743736334) (lf 5167620109)) (node (lf 8560118009301034123428) (lf 864780749122306076) (lf 1108013059601662022) (lf 8560118009301034123428)) (node (lf 1728707) (lf 6715389547731715719196) (lf 1728707) (lf 1728707)) (node (lf 9445746397716005191888) (lf 972852292208517128) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 83418980840616371656237060) (lf 3277079) (lf 828744799372115990) (lf 83418980840616371656237060)) (node (lf 3288719405) (lf 900827139401121836) (lf 3288719405) (lf 3288719405)) (node (lf 100344237589254090412032012) (lf 7084333437505344225310) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1621353597059760200) (lf 1044926383417786406) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 48929945329673) (lf 3227975) (lf 6789194543922755797030) (lf 48929945329673)) (node (lf 65424633159703) (lf 1144019869408149568) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771093) (lf 1144019869743693888) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114718383) (lf 8781316786604770230280) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 11074117765) (lf 13798700558169410289718) (lf 9445525676248111906828) (lf 11074117765)) (node (lf 99517145063557) (lf 3416479) (lf 9076843020541638803512) (lf 99517145063557)) (node (lf 12685058205) (lf 7379481339386699038744) (lf 12685058205) (lf 12685058205)) (node (lf 999920077649821850) (lf 7896107289032050409536) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 3154370575) (lf 70927023743073) (lf 675621312529612820) (lf 3154370575)) (node (lf 59927477723173) (lf 1080971123422527516) (lf 9076843033735778336848) (lf 59927477723173)) (node (lf 12027736550504384708614) (lf 9371729701549977747484) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925351) (lf 85221546950668) (lf 1925351) (lf 1925351))) (node (node (lf 7822122132367603810436) (lf 3211559) (lf 9076734915458884042774) (lf 7822122132367603810436)) (node (lf 106114751766697) (lf 900827139535339566) (lf 106114751766697) (lf 106114751766697)) (node (lf 16040845521) (lf 7379562407478526738462) (lf 16040845521) (lf 16040845521)) (node (lf 7315742795) (lf 1153018272033013808) (lf 7315742795) (lf 7315742795))) (node (node (lf 828746454143238280) (lf 3424597) (lf 8560262118987189125158) (lf 828746454143238280)) (node (lf 9076653869361651925142) (lf 1144026463994478659) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038389123694614) (lf 7527055302971760164908) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 70926084153393) (lf 792708305771692040) (lf 70926084153393) (lf 70926084153393)))) (node (node (node (lf 11208302727) (lf 16577896681) (lf 8707800028486463782924) (lf 11208302727)) (node (lf 127005338443943) (lf 810737553325326360) (lf 1071971067906097220) (lf 127005338443943)) (node (lf 12953575607) (lf 8265006119719660945432) (lf 12953575607) (lf 12953575607)) (node (lf 14832738461) (lf 8855446067257749012544) (lf 14832738461) (lf 14832738461))) (node (node (lf 5435940873) (lf 2105537) (lf 9445561709443177447444) (lf 5435940873)) (node (lf 8707709976289488486564) (lf 918821190502998046) (lf 9445804941206451241048) (lf 8707709976289488486564)) (node (lf 48933166948361) (lf 7896071240443822080028) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693637) (lf 1044920335231418382) (lf 7315693637) (lf 7315693637))) (node (node (lf 100615582834835) (lf 3211569) (lf 9002803831672416895012) (lf 100615582834835)) (node (lf 12282388627) (lf 1008913530995081268) (lf 12282388627) (lf 12282388627)) (node (lf 7583965261) (lf 8855392005370522796062) (lf 7583965261) (lf 7583965261)) (node (lf 15906726061) (lf 129752774836292) (lf 15906726061) (lf 15906726061))) (node (node (lf 121506572181645) (lf 3440987) (lf 972874282441408560) (lf 121506572181645)) (node (lf 101717107974297) (lf 1144031961552699459) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287348809) (lf 8855337969871575646252) (lf 53332287348809) (lf 53332287348809)) (node (lf 132507191877809) (lf 9445561702846107680776) (lf 132507191877809) (lf 132507191877809))))) (node (node (node (node (lf 1106053) (lf 16443662547) (lf 8560262102494514708488) (lf 1106053)) (node (lf 4362330137) (lf 3342697) (lf 8781623053369664536624) (lf 4362330137)) (node (lf 499755) (lf 7822122132363240767512) (lf 499755) (lf 499755)) (node (lf 14564368585) (lf 7084369478396991160372) (lf 14564368585) (lf 14564368585))) (node (node (lf 900812294652502148) (lf 1153056760913395896) (lf 9076536752677232869390) (lf 900812294652502148)) (node (lf 128105521160359) (lf 734173611149213724) (lf 1044949469739221062) (lf 128105521160359)) (node (lf 869299194305118384) (lf 7895918118056491204636) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8657838173) (lf 9372026976508780085344) (lf 8657838173) (lf 8657838173))) (node (node (lf 12013723795) (lf 3178761) (lf 6789140491931134230550) (lf 12013723795)) (node (lf 131403519221903) (lf 107214062026798) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679563) (lf 864783498035593246) (lf 1679563) (lf 1679563)) (node (lf 6912794663) (lf 90170355908644) (lf 6912794663) (lf 6912794663))) (node (node (lf 1677910037) (lf 3408193) (lf 8560226089090658467876) (lf 1677910037)) (node (lf 6936804533563976614036) (lf 954868685058244672) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1744981) (lf 954862088324022324) (lf 1744981) (lf 1744981)) (node (lf 140203907735783) (lf 1099008061853302892) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 1409359877) (lf 2007269) (lf 7674512144379207122956) (lf 1409359877)) (node (lf 319523) (lf 3178869) (lf 972878680487936056) (lf 319523)) (node (lf 855787295240175770) (lf 774711505085366296) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 614427) (lf 9371954894725486215220) (lf 614427) (lf 614427))) (node (node (lf 112710479093899) (lf 115457138711704186634747966) (lf 1044913185855422478) (lf 112710479093899)) (node (lf 1400875) (lf 900805692213452828) (lf 1153051255569743942) (lf 1400875)) (node (lf 55531042086981) (lf 7822194192156302082076) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564909264) (lf 1062934733338279944) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 99516339626131) (lf 3473693) (lf 8781478923887937257494) (lf 99516339626131)) (node (lf 7583703087) (lf 1008900885470511148) (lf 7583703087) (lf 7583703087)) (node (lf 100344827939109294114897932) (lf 8264925058224903012382) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257865) (lf 96767425675312) (lf 15638257865) (lf 15638257865))) (node (node (lf 5973155865) (lf 3375433) (lf 9445561719338782097446) (lf 5973155865)) (node (lf 101717107957927) (lf 1080973874818842696) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098997070630109332) (lf 1008916278968844360) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 70926084202605) (lf 6789077433839769534472) (lf 70926084202605) (lf 70926084202605)))) (node (node (node (lf 1006706695) (lf 17114783975) (lf 936825693676273676) (lf 1006706695)) (node (lf 8412526040113757855906) (lf 3441023) (lf 9445831945212029468728) (lf 8412526040113757855906)) (node (lf 1548445) (lf 7822230218754297856024) (lf 1548445) (lf 1548445)) (node (lf 6510321693) (lf 7822338327135587500096) (lf 6510321693) (lf 6510321693))) (node (node (lf 11745222795) (lf 2105599) (lf 8559964871516177481748) (lf 11745222795)) (node (lf 90673421238059478307651596) (lf 878296495940796446) (lf 9445795929609149972560) (lf 90673421238059478307651596)) (node (lf 57729259987013) (lf 7896017197248293535772) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990891) (lf 972862741059141644) (lf 1990891) (lf 1990891))) (node (node (lf 7822230220957885309060) (lf 3326247) (lf 9076843001849941131286) (lf 7822230220957885309060)) (node (lf 864788446912544936) (lf 1080971124630487086) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 130856783577290) (lf 8265006123018195828766) (lf 130856783577290) (lf 130856783577290)) (node (lf 15906726059) (lf 1107986673805738040) (lf 15906726059) (lf 15906726059))) (node (node (lf 972878684850667656) (lf 3408215) (lf 9076770953051996094502) (lf 972878684850667656)) (node (lf 1515577) (lf 1008922875703066708) (lf 1515577) (lf 1515577)) (node (lf 122610110881943) (lf 8855220876281263800364) (lf 122610110881943) (lf 122610110881943)) (node (lf 111225344864161882050265136) (lf 8560081958509419560968) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 747680011046158471) (lf 17249001689) (lf 9076770938758344933388) (lf 747680011046158471)) (node (lf 100617059360903) (lf 878307490654584856) (lf 1044953867785797700) (lf 100617059360903)) (node (lf 12819292335) (lf 8265042148516679974936) (lf 12819292335) (lf 12819292335)) (node (lf 8523620447) (lf 8855355999663247949896) (lf 8523620447) (lf 8523620447))) (node (node (lf 106505) (lf 17248952545) (lf 1044916484390289428) (lf 106505)) (node (lf 8707709976289488437388) (lf 954870333990141982) (lf 9076897092324469669996) (lf 8707709976289488437388)) (node (lf 57729796874249) (lf 7527172387765978988572) (lf 57729796874249) (lf 57729796874249)) (node (lf 6778560549) (lf 85222083837972) (lf 6778560549) (lf 6778560549))) (node (node (lf 118208171548823) (lf 3424565) (lf 7969822192339821985828) (lf 118208171548823)) (node (lf 31339638579237) (lf 864791188510081078) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027432137) (lf 9371909846634584522782) (lf 14027432137) (lf 14027432137)) (node (lf 132507057627309) (lf 140747891277892) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 990895282651873420) (lf 3375457) (lf 1107982273275789360) (lf 990895282651873420)) (node (lf 12953526455) (lf 1080987068958376032) (lf 12953526455) (lf 12953526455)) (node (lf 53332287332377) (lf 8855446056262632734764) (lf 53332287332377) (lf 53332287332377)) (node (lf 141303419347153) (lf 1044909887320522760) (lf 141303419347153) (lf 141303419347153))))) (node (node (node (node (lf 1597573) (lf 16309182643) (lf 9076770936559321677832) (lf 1597573)) (node (lf 6510092319) (lf 3309933) (lf 9076843016143592292400) (lf 6510092319)) (node (lf 417835) (lf 9371648634557661675544) (lf 417835) (lf 417835)) (node (lf 123709622395033) (lf 7896071253637961613364) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 11476770955) (lf 1040507) (lf 792711604306575374) (lf 11476770955)) (node (lf 101716168319113) (lf 107213659275292) (lf 1153035862406725702) (lf 101716168319113)) (node (lf 1153027620231119024) (lf 774711505353801756) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8657838161) (lf 698140414741495816) (lf 8657838161) (lf 8657838161))) (node (node (lf 1220629) (lf 3244303) (lf 7969732112650693017622) (lf 1220629)) (node (lf 7010555477762724118670) (lf 116561320149076) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1679437) (lf 1008898686111711262) (lf 1679437) (lf 1679437)) (node (lf 16577847527) (lf 1062939682415673380) (lf 16577847527) (lf 16577847527))) (node (node (lf 3825410071) (lf 3178821) (lf 9445669804630327558180) (lf 3825410071)) (node (lf 9002857884217955877012) (lf 963877535526600768) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610133) (lf 1144013272673927220) (lf 64327403610133) (lf 64327403610133)) (node (lf 140203907735727) (lf 5534689829625983565832) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 4630618117) (lf 16443547861) (lf 7674593209172499939340) (lf 4630618117)) (node (lf 1466531) (lf 3211639) (lf 1153022668267110456) (lf 1466531)) (node (lf 4094074925) (lf 1080956279747117080) (lf 4094074925) (lf 4094074925)) (node (lf 1810635) (lf 8855301946572114755638) (lf 1810635) (lf 1810635))) (node (node (lf 112711552966797) (lf 141304358953199) (lf 8560262105793049591822) (lf 112711552966797)) (node (lf 11745452171) (lf 954848888547205148) (lf 8560262142076933308496) (lf 11745452171)) (node (lf 97926681079912863791333380) (lf 9371720694350722990108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942183) (lf 1153006725885853704) (lf 942183) (lf 942183))) (node (node (lf 117108525703317) (lf 3490079) (lf 1044917583901917206) (lf 117108525703317)) (node (lf 7583834161) (lf 1144008871808360492) (lf 7583834161) (lf 7583834161)) (node (lf 130306155323533) (lf 8264952079822667284510) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638241449) (lf 936845487771353136) (lf 15638241449) (lf 15638241449))) (node (node (lf 119307280507029) (lf 3375437) (lf 1153012772662444070) (lf 119307280507029)) (node (lf 135802505339063) (lf 954875284275494988) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426915254343) (lf 1080976072030158924) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856913457) (lf 738665110243147784) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 1543626759) (lf 16577781943) (lf 1152998479011282956) (lf 1543626759)) (node (lf 1368103) (lf 116561319460899) (lf 129749620408388) (lf 1368103)) (node (lf 4362592287) (lf 7379517368183718068248) (lf 4362592287) (lf 4362592287)) (node (lf 15101305045) (lf 9371864829330008408128) (lf 15101305045) (lf 15101305045))) (node (node (lf 11745353871) (lf 17249067249) (lf 9002803822876323872788) (lf 11745353871)) (node (lf 95119232770189) (lf 810734798842003486) (lf 9003056061838852423768) (lf 95119232770189)) (node (lf 44535120453641) (lf 7084369465202851627036) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990819) (lf 1071941932861472780) (lf 1990819) (lf 1990819))) (node (node (lf 47832447000599) (lf 3457325) (lf 7674593222366639472676) (lf 47832447000599)) (node (lf 1080969475564880040) (lf 864790095440904244) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 130856783577230) (lf 7822320294045380313118) (lf 130856783577230) (lf 130856783577230)) (node (lf 1941613) (lf 10402447428) (lf 1941613) (lf 1941613))) (node (node (lf 1286299) (lf 3539287) (lf 828759093157494832) (lf 1286299)) (node (lf 35737953542169) (lf 1080980471888609364) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798002144061571222) (lf 8264952087519248678956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303419363565) (lf 828737102924939272) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 92919001325703) (lf 16577667257) (lf 9076464695083194810382) (lf 92919001325703)) (node (lf 6715398561535624495238) (lf 918841536568459288) (lf 1108004263508508740) (lf 6715398561535624495238)) (node (lf 17114325167) (lf 8265096191712208519192) (lf 17114325167) (lf 17114325167)) (node (lf 8523603999) (lf 9371954905720602493000) (lf 8523603999) (lf 8523603999))) (node (node (lf 663565) (lf 3162371) (lf 972858889278636052) (lf 663565)) (node (lf 61026184060943) (lf 1008895937332641822) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107668971721) (lf 8265060165114212745244) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676901) (lf 1071941933398343700) (lf 15906676901) (lf 15906676901))) (node (node (lf 100615985488019) (lf 3506487) (lf 90164651655204) (lf 100615985488019)) (node (lf 64325255864341) (lf 954870335600754742) (lf 64325255864341) (lf 64325255864341)) (node (lf 16174948553) (lf 783720904437121068) (lf 16174948553) (lf 16174948553)) (node (lf 15906480301) (lf 129752774836294) (lf 15906480301) (lf 15906480301))) (node (node (lf 86441664369572064459407374) (lf 3490145) (lf 1044931877553094704) (lf 86441664369572064459407374)) (node (lf 106115288703145) (lf 1144046257687216240) (lf 106115288703145) (lf 106115288703145)) (node (lf 12691792317210438565912) (lf 8264952088618760306734) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 141303419314353) (lf 1152996279988027400) (lf 141303419314353) (lf 141303419314353))))) (node (node (node (node (lf 1597575) (lf 1675403390463279156) (lf 9003074032256896827400) (lf 1597575)) (node (lf 532509) (lf 3244399) (lf 101159767932984) (lf 532509)) (node (lf 1548459) (lf 7084261376612771282968) (lf 1548459) (lf 1548459)) (node (lf 778333) (lf 7896107282434980642868) (lf 778333) (lf 778333))) (node (node (lf 1155085) (lf 16443613373) (lf 9445525677347623534606) (lf 1155085)) (node (lf 128105521225897) (lf 810737553593761820) (lf 1098997064119550022) (lf 128105521225897)) (node (lf 581699) (lf 1008898685977493532) (lf 581699) (lf 581699)) (node (lf 141302345490641) (lf 828747552714588168) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 46732801155093) (lf 3277077) (lf 9076545764274534137878) (lf 46732801155093)) (node (lf 8781505959783715618958) (lf 783720904101576748) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535388872717) (lf 7822194193255813709854) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 91269867536422) (lf 1908841) (lf 1908841))) (node (node (lf 1677893641) (lf 3293509) (lf 9002983975657512042532) (lf 1677893641)) (node (lf 31339772698647) (lf 1008913531800387648) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400632852) (lf 900825489865244736) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040943791) (lf 666607516339306504) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 9463472261) (lf 69826975260759) (lf 7674638245168773726220) (lf 9463472261)) (node (lf 10773348923200854310916) (lf 3342711) (lf 8560262128882793775160) (lf 10773348923200854310916)) (node (lf 12953559213) (lf 7527046284777389129752) (lf 12953559213) (lf 12953559213)) (node (lf 1826971) (lf 8855355989767643299894) (lf 1826971) (lf 1826971))) (node (node (lf 918828892453707914) (lf 1153061708849987774) (lf 9076842997451894620174) (lf 918828892453707914)) (node (lf 24741897609229) (lf 1008895937198424092) (lf 9076770976141740277840) (lf 24741897609229)) (node (lf 47833655336967) (lf 7527055294175667142684) (lf 47833655336967) (lf 47833655336967)) (node (lf 1925349) (lf 747682759690207244) (lf 1925349) (lf 1925349))) (node (node (lf 99516339626117) (lf 3260709) (lf 972859988790263830) (lf 99516339626117)) (node (lf 132503030849709) (lf 864786796906020910) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854109071898132620) (lf 7379517371482252951582) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638012073) (lf 1071953478740197424) (lf 15638012073) (lf 15638012073))) (node (node (lf 101715094446217) (lf 3490125) (lf 1153012772662460454) (lf 101715094446217)) (node (lf 135801968418967) (lf 1008918473160097859) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426780905495) (lf 1080981569588297814) (lf 65426780905495) (lf 65426780905495)) (node (lf 70926084186193) (lf 8707601867903835865096) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 4764917767) (lf 140204310323415) (lf 1107962482066505740) (lf 4764917767)) (node (lf 10847144912192639614982) (lf 878287699444989976) (lf 140746078863428) (lf 10847144912192639614982)) (node (lf 8523341879) (lf 7379562404179991855128) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 9371900858127027437632) (lf 14832804045) (lf 14832804045))) (node (node (lf 3288457229) (lf 141304358904001) (lf 7674674278363839266836) (lf 3288457229)) (node (lf 103915728511117) (lf 878307491057238046) (lf 9003074076237361938520) (lf 103915728511117)) (node (lf 48933703852101) (lf 8855256896282189807644) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315726437) (lf 738675560569667598) (lf 7315726437) (lf 7315726437))) (node (node (lf 84023517438318590189256710) (lf 3408175) (lf 792723698934480932) (lf 84023517438318590189256710)) (node (lf 7717953587) (lf 954870335466537012) (lf 7717953587) (lf 7717953587)) (node (lf 62127843418185) (lf 9371846796239801221150) (lf 62127843418185) (lf 62127843418185)) (node (lf 110016382146554406048989228) (lf 118753161936923) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1286173) (lf 3293529) (lf 9076626843361478115376) (lf 1286173)) (node (lf 1405158271937331224) (lf 1008923970718318659) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1777753) (lf 8855301941074556616748) (lf 1777753) (lf 1777753)) (node (lf 132507192074449) (lf 8707691939896383438856) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 110511187370117) (lf 16443580633) (lf 6125057700878335901710) (lf 110511187370117)) (node (lf 97318121824421) (lf 963853888912908312) (lf 1153049056546455620) (lf 97318121824421)) (node (lf 4362543153) (lf 9372026936926361485336) (lf 4362543153) (lf 4362543153)) (node (lf 15101321375) (lf 8855401037858544992332) (lf 15101321375) (lf 15101321375))) (node (node (lf 5436219401) (lf 3260675) (lf 8560226080294565445652) (lf 5436219401)) (node (lf 91276186993368266130636814) (lf 1080950779504255006) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 127557846040777) (lf 9371900838335818137628) (lf 127557846040777) (lf 127557846040777)) (node (lf 7986815079) (lf 85222218039318) (lf 7986815079) (lf 7986815079))) (node (node (lf 118209782210711) (lf 3277113) (lf 1062939679261229092) (lf 118209782210711)) (node (lf 134702591025331) (lf 1080971125167358006) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728595) (lf 918828893258481708) (lf 1728595) (lf 1728595)) (node (lf 69826572574767) (lf 1107999867945271376) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 999903581552459926) (lf 3260771) (lf 1153018270220599344) (lf 999903581552459926)) (node (lf 12416622761) (lf 756690509505986584) (lf 12416622761) (lf 12416622761)) (node (lf 14564384981) (lf 8855301942174068244526) (lf 14564384981) (lf 14564384981)) (node (lf 9445818464107210014896) (lf 1062924286098456584) (lf 9445818464107210014896) (lf 9445818464107210014896)))))) (node (node (node (node (node (lf 548871) (lf 1990771) (lf 8560226073697495678984) (lf 548871)) (node (lf 4362330141) (lf 3228009) (lf 9445669811227397324848) (lf 4362330141)) (node (lf 12416524441) (lf 7084252369413516525592) (lf 12416524441) (lf 12416524441)) (node (lf 119311441666201) (lf 8265105211006091182126) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 900812293645844612) (lf 17248755897) (lf 7674584203072756809742) (lf 900812293645844612)) (node (lf 97318121824393) (lf 1080971123154092056) (lf 1153052355081388100) (lf 97318121824393)) (node (lf 141300197744817) (lf 7084261378811794538524) (lf 141300197744817) (lf 141300197744817)) (node (lf 1826975) (lf 8855446079352376918102) (lf 1826975) (lf 1826975))) (node (node (lf 10134659219) (lf 3449251) (lf 9076861015148939018260) (lf 10134659219)) (node (lf 105015240155303) (lf 94569275613228) (lf 105015240155303) (lf 105015240155303)) (node (lf 1663051) (lf 774711505488019486) (lf 1663051) (lf 1663051)) (node (lf 7449927719) (lf 1107970730551590934) (lf 7449927719) (lf 7449927719))) (node (node (lf 7896026205551489900678) (lf 3522875) (lf 1062939679261245476) (lf 7896026205551489900678)) (node (lf 134702591025301) (lf 918839888039215168) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309215443) (lf 1008901985317683246) (lf 16309215443) (lf 16309215443)) (node (lf 140203907735787) (lf 1153040262265569368) (lf 140203907735787) (lf 140203907735787)))) (node (node (node (lf 1597587) (lf 16443662517) (lf 5534689831825006821388) (lf 1597587)) (node (lf 6510092313) (lf 3408241) (lf 1107986671322300472) (lf 6510092313)) (node (lf 1466539) (lf 8264852997332330070040) (lf 1466539) (lf 1466539)) (node (lf 778267) (lf 8265105214304626065460) (lf 778267) (lf 778267))) (node (node (lf 5167751181) (lf 134156258083004) (lf 1107963581578117134) (lf 5167751181)) (node (lf 8560118005452542083208) (lf 864776894858919964) (lf 1153049056546455622) (lf 8560118005452542083208)) (node (lf 46734412161093) (lf 7084324429206577840156) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714764496) (lf 972862740790706184) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 86321931657363) (lf 3326231) (lf 828744799506333718) (lf 86321931657363)) (node (lf 62125695688749) (lf 918828892922937388) (lf 62125695688749) (lf 62125695688749)) (node (lf 100344827885064449117683724) (lf 7379481342685233922078) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1621357445551800392) (lf 1062940781927301158) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 48932092846101) (lf 3260743) (lf 7969786164642314584102) (lf 48932092846101)) (node (lf 93696104730989123407855654) (lf 1144019866924638272) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269854716114) (lf 918844286421270600) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9372026984762366017710) (lf 9002677715489687502856) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 11074183301) (lf 17114783987) (lf 828739301813977100) (lf 11074183301)) (node (lf 125906229469349) (lf 3359103) (lf 9076861034940148318264) (lf 125906229469349)) (node (lf 1548469) (lf 8264925054926368129048) (lf 1548469) (lf 1548469)) (node (lf 1810525) (lf 8265042170506912530496) (lf 1810525) (lf 1810525))) (node (node (lf 9961448981879698046982) (lf 70927023743041) (lf 675621312663830548) (lf 9961448981879698046982)) (node (lf 59926403915789) (lf 1144000075715338268) (lf 9445777915210640457808) (lf 59926403915789)) (node (lf 1646665) (lf 6715425576528734748700) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 85221546967052) (lf 1990887) (lf 1990887))) (node (node (lf 7822230220957885309074) (lf 3227943) (lf 9445669796933746163734) (lf 7822230220957885309074)) (node (lf 132503030833321) (lf 918841538044854318) (lf 132503030833321) (lf 132503030833321)) (node (lf 14966988943) (lf 7527136360068471586846) (lf 14966988943) (lf 14966988943)) (node (lf 7449960523) (lf 1153018270221033520) (lf 7449960523) (lf 7449960523))) (node (node (lf 972861642219094152) (lf 3473749) (lf 8707836071577133973542) (lf 972861642219094152)) (node (lf 9076626847213796245654) (lf 1144026468625399884) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415315) (lf 7822203208151649861676) (lf 135804250415315) (lf 135804250415315)) (node (lf 62129454063665) (lf 792708305905909768) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 10134610055) (lf 16577896665) (lf 8781587004781436207116) (lf 10134610055)) (node (lf 100616656707719) (lf 810731500307120152) (lf 1098992666072973380) (lf 100616656707719)) (node (lf 12953575599) (lf 8855301930079440338968) (lf 12953575599) (lf 12953575599)) (node (lf 1810589) (lf 9371954901322555981888) (lf 1810589) (lf 1810589))) (node (node (lf 401423) (lf 17248952545) (lf 81368558632980) (lf 401423)) (node (lf 8707655931444491223180) (lf 918841536971112478) (lf 9445831962804215513176) (lf 8707655931444491223180)) (node (lf 57729259970569) (lf 8265006121918684200988) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693605) (lf 1062934733740933134) (lf 7315693605) (lf 7315693605))) (node (node (lf 118207768879251) (lf 3244337) (lf 9445525689442251440164) (lf 118207768879251)) (node (lf 16308953267) (lf 1080971125033140276) (lf 16308953267) (lf 16308953267)) (node (lf 6510223433) (lf 9371900839435329765406) (lf 6510223433) (lf 6510223433)) (node (lf 16175177957) (lf 130852286480452) (lf 16175177957) (lf 16175177957))) (node (node (lf 846763051944411276) (lf 3473755) (lf 1044931877553078320) (lf 846763051944411276)) (node (lf 12416639157) (lf 1144031966183538774) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348761) (lf 7822338316140471222316) (lf 53332287348761) (lf 53332287348761)) (node (lf 141303419347177) (lf 74771488866312) (lf 141303419347177) (lf 141303419347177))))) (node (node (node (node (lf 1138821) (lf 16443662515) (lf 8707836055084459556872) (lf 1138821)) (node (lf 6509813785) (lf 3178861) (lf 9002983982254581809200) (lf 6509813785)) (node (lf 516147) (lf 7895909108658213191704) (lf 516147) (lf 516147)) (node (lf 119311307448473) (lf 8264961099116549947444) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 1138699) (lf 1108019664322756792) (lf 6494001589552452780046) (lf 1138699)) (node (lf 128104447402121) (lf 711654507528044572) (lf 1062963868517138502) (lf 128104447402121)) (node (lf 9445602264933595545776) (lf 8264852999531353325596) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 70925010280529) (lf 698134917183275016) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 14161207443) (lf 3211529) (lf 738672806824542230) (lf 14161207443)) (node (lf 96218744414351) (lf 105564391891008) (lf 96218744414351) (lf 96218744414351)) (node (lf 13758980235) (lf 900812295054622750) (lf 13758980235) (lf 13758980235)) (node (lf 16040927463) (lf 90170355925028) (lf 16040927463) (lf 16040927463))) (node (node (lf 31337759301653) (lf 3473729) (lf 8781587017975575740452) (lf 31337759301653)) (node (lf 9002857885867424759972) (lf 954868679756505152) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135158341) (lf 963869287578779700) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175194343) (lf 1108015261108060268) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 2483101701) (lf 2007253) (lf 6051207673089068548108) (lf 2483101701)) (node (lf 1351843) (lf 3195253) (lf 1044936275599605816) (lf 1351843)) (node (lf 4362575925) (lf 900812294651969560) (lf 4362575925) (lf 4362575925)) (node (lf 104576584825608356753915930) (lf 9372026952319524274228) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 95118293049477) (lf 115457138711704186634616894) (lf 1107963581578133518) (lf 95118293049477)) (node (lf 3154485291) (lf 900827138327379996) (lf 1108016358136594502) (lf 3154485291)) (node (lf 46734412128261) (lf 7895981168451274506268) (lf 46734412128261) (lf 46734412128261)) (node (lf 1153045214430691536) (lf 1071941932593037320) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 117108525670547) (lf 3490077) (lf 9445561710542689075222) (lf 117108525670547)) (node (lf 4362477613) (lf 1008900880973979692) (lf 4362477613) (lf 4362477613)) (node (lf 130305886871693) (lf 7084360459103108497438) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638257833) (lf 96767425691696) (lf 15638257833) (lf 15638257833))) (node (node (lf 48932092846089) (lf 3408201) (lf 91264163282982) (lf 48932092846089)) (node (lf 101717107957911) (lf 1144024264971190339) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098999269653364884) (lf 1080973873006903368) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 62129856946225) (lf 675614715459846152) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 1543577607) (lf 17114783959) (lf 972854491232108556) (lf 1543577607)) (node (lf 8412490009117514285188) (lf 3473791) (lf 114354578571332) (lf 8412490009117514285188)) (node (lf 1564735) (lf 8264952076524132401176) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 7896125303430559924288) (lf 6241820749) (lf 6241820749))) (node (node (lf 96217938911367) (lf 17249067249) (lf 6493992585651732906004) (lf 96217938911367)) (node (lf 90673421238059478307602444) (lf 783715955963707422) (lf 9445831958406169002064) (lf 90673421238059478307602444)) (node (lf 40136939708425) (lf 8264952078723155656732) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925315) (lf 1044920335097200652) (lf 1925315) (lf 1925315))) (node (node (lf 1237015) (lf 3375405) (lf 9076861016248450646038) (lf 1237015)) (node (lf 8855301943827497320616) (lf 1144009971319988270) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 122059750981774) (lf 8855301933377975222302) (lf 122059750981774) (lf 122059750981774)) (node (lf 16040943819) (lf 1153022668266995739) (lf 16040943819) (lf 16040943819))) (node (node (lf 972878684850651272) (lf 3424599) (lf 9445705834526858215462) (lf 972878684850651272)) (node (lf 35737953558581) (lf 1008922871206674499) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116164759) (lf 7084360466799689891884) (lf 135804116164759) (lf 135804116164759)) (node (lf 111225898279995991998988336) (lf 9076590792574226530312) (lf 111225898279995991998988336) (lf 111225898279995991998988336)))) (node (node (node (lf 1122313) (lf 17249001657) (lf 9076842996352382992396) (lf 1122313)) (node (lf 127005875364007) (lf 900809545872900120) (lf 1062968266563715140) (lf 127005875364007)) (node (lf 12819292319) (lf 8855337958876459368472) (lf 12819292319) (lf 12819292319)) (node (lf 6510338079) (lf 8855392028460266979400) (lf 6510338079) (lf 6510338079))) (node (node (lf 3288440841) (lf 17248952513) (lf 1107966880113000468) (lf 3288440841)) (node (lf 1433647) (lf 963859941058854942) (lf 9445831973799331790956) (lf 1433647)) (node (lf 57730333745161) (lf 8265042150715703230492) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906709733) (lf 936833944576983060) (lf 15906709733) (lf 15906709733))) (node (node (lf 100615582834823) (lf 3473717) (lf 8560118002699601379364) (lf 100615582834823)) (node (lf 29140480991253) (lf 878307492667850806) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101206733) (lf 8855446048566051340318) (lf 15101206733) (lf 15101206733)) (node (lf 15906676941) (lf 114359611818054) (lf 15906676941) (lf 15906676941))) (node (node (lf 8117414155484147122316) (lf 3408225) (lf 1153018270220582960) (lf 8117414155484147122316)) (node (lf 101717107875993) (lf 1144037461594194016) (lf 101717107875993) (lf 101717107875993)) (node (lf 48933972287513) (lf 9371954890327439704108) (lf 48933972287513) (lf 48933972287513)) (node (lf 141303419347121) (lf 1062924286098440200) (lf 141303419347121) (lf 141303419347121))))) (node (node (node (node (lf 1138823) (lf 1108019665060905138) (lf 9445705818034183798792) (lf 1138823)) (node (lf 237593) (lf 3342701) (lf 9076861030542101807152) (lf 237593)) (node (lf 94905178124558540946620442) (lf 756691609017630744) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101272217) (lf 8265006135112823734324) (lf 15101272217) (lf 15101272217))) (node (node (lf 13624254603) (lf 17248985325) (lf 7969786151448175050766) (lf 13624254603)) (node (lf 128105521160357) (lf 774704902311346204) (lf 1044953867785797702) (lf 128105521160357)) (node (lf 1153027620096901296) (lf 810740302372831260) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 106390194929471084095537232) (lf 738675560167014408) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 46732801122323) (lf 3375377) (lf 8560027923010472411158) (lf 46732801122323)) (node (lf 8781505959783715651750) (lf 117659019165763) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551710789) (lf 6420241643651337650206) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911015) (lf 1071946881670430756) (lf 16040911015) (lf 16040911015))) (node (node (lf 5972893719) (lf 3195205) (lf 8560262117887677497380) (lf 5972893719)) (node (lf 9002857885867424645268) (lf 1008911876090232867) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 900819992307105846) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194287) (lf 6051198663690790535176) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 2483200005) (lf 16443547829) (lf 6789194529629104635916) (lf 2483200005)) (node (lf 1351717) (lf 3252619) (lf 7969930289725995352120) (lf 1351717)) (node (lf 4094074909) (lf 1144006674530418712) (lf 4094074909) (lf 4094074909)) (node (lf 1810587) (lf 9371810780636921724982) (lf 1810587) (lf 1810587))) (node (node (lf 774704907278172292) (lf 140204310388927) (lf 8781623034677966864398) (lf 774704907278172292)) (node (lf 15772016811) (lf 954870333855924252) (lf 8707836094666878156880) (lf 15772016811)) (node (lf 97926681115941660810297348) (lf 6641611578635998052380) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942187) (lf 698136016963354636) (lf 942187) (lf 942187))) (node (node (lf 99516071190661) (lf 3178789) (lf 1107967979624628246) (lf 99516071190661)) (node (lf 11216124835161333678124) (lf 1144021519279570988) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 130306960629901) (lf 8855247890182446678046) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175145161) (lf 972874286937866288) (lf 16175145161) (lf 16175145161))) (node (node (lf 101715094462601) (lf 3391821) (lf 936839987327451174) (lf 101715094462601)) (node (lf 101717107859607) (lf 963882476215304259) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 1008922876038611028) (lf 48934106488855) (lf 48934106488855)) (node (lf 70926084202545) (lf 738665110377365512) (lf 70926084202545) (lf 70926084202545)))) (node (node (node (lf 2617368583) (lf 16577650871) (lf 936825693676290060) (lf 2617368583)) (node (lf 10846928735012479320070) (lf 117660831105059) (lf 130849266253892) (lf 10846928735012479320070)) (node (lf 8523358271) (lf 7896026202248525037592) (lf 8523358271) (lf 8523358271)) (node (lf 15101305037) (lf 7896161332227578953792) (lf 15101305037) (lf 15101305037))) (node (node (lf 783713206178758790) (lf 17249067233) (lf 9076590799171296296980) (lf 783713206178758790)) (node (lf 130303739125901) (lf 819741998096760862) (lf 9076843038133824847960) (lf 130303739125901)) (node (lf 57730333745223) (lf 7527091322972686172188) (lf 57730333745223) (lf 57730333745223)) (node (lf 1597603) (lf 1098963530625744908) (lf 1597603) (lf 1597603))) (node (node (lf 47830836371463) (lf 3506477) (lf 7969741127546529169444) (lf 47830836371463)) (node (lf 1080969475564863656) (lf 864790088998453300) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 130856783528078) (lf 7896107270340352737310) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129722466349) (lf 114354578554907) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1302683) (lf 3178841) (lf 7674674293757002055728) (lf 1302683)) (node (lf 1405158271937331252) (lf 1144030862041055299) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1108004270019068054) (lf 8264961094718503436332) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 132507192107217) (lf 7674674271766769500168) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 110511187370119) (lf 17248985321) (lf 6051207674188580175886) (lf 110511187370119)) (node (lf 8486285992611741450374) (lf 954852741401444376) (lf 1153040260453302340) (lf 8486285992611741450374)) (node (lf 17114325151) (lf 8265105198911463276568) (lf 17114325151) (lf 17114325151)) (node (lf 15101321431) (lf 9372026963314640552008) (lf 15101321431) (lf 15101321431))) (node (node (lf 5436219405) (lf 3187075) (lf 1044916484390305812) (lf 5436219405)) (node (lf 61026049810471) (lf 1008893184392585246) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311039013001) (lf 8855355975473992138780) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443547813) (lf 747682760361295894) (lf 16443547813) (lf 16443547813))) (node (node (lf 118208171532435) (lf 3522871) (lf 936838887815807012) (lf 118208171532435)) (node (lf 64324987297813) (lf 1008906383028650038) (lf 64324987297813) (lf 64324987297813)) (node (lf 16175079633) (lf 810742502201393196) (lf 16175079633) (lf 16175079633)) (node (lf 8855504637150434525356) (lf 1044949473161969744) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 105014031999119) (lf 3514795) (lf 1062946276331012144) (lf 105014031999119)) (node (lf 106115288703129) (lf 1144046255204073539) (lf 106115288703129) (lf 106115288703129)) (node (lf 12691760790363645214744) (lf 8264961095818015064110) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 132506789224625) (lf 936823494653034504) (lf 132506789224625) (lf 132506789224625))))) (node (node (node (node (lf 1204363) (lf 1675403390463148084) (lf 9076861008551869251592) (lf 1204363)) (node (lf 794653) (lf 3285391) (lf 936849882932084792) (lf 794653)) (node (lf 1548443) (lf 7379409281792660979736) (lf 1548443) (lf 1548443)) (node (lf 761931) (lf 8265042163909842763828) (lf 761931) (lf 761931))) (node (node (lf 5167489035) (lf 140753864851676) (lf 7969822180245194080270) (lf 5167489035)) (node (lf 128104984289417) (lf 878300893853155356) (lf 1108004263508508742) (lf 128104984289417)) (node (lf 614467) (lf 1080956280015552540) (lf 614467) (lf 614467)) (node (lf 123709890961617) (lf 85221278515208) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 46732801187861) (lf 3293461) (lf 6789194535126662774806) (lf 46732801187861)) (node (lf 8781505959233624260750) (lf 783720897659125804) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 8264916051025648255006) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282160193960349040712) (lf 91269867552806) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 3825410069) (lf 3342661) (lf 9076770951952484466724) (lf 3825410069)) (node (lf 65424767508519) (lf 1080969474624847936) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726246480931749908) (lf 954868685393788992) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114718439) (lf 7674512142180183867400) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 10000343173) (lf 69826975031351) (lf 7969786150348663422988) (lf 10000343173)) (node (lf 10773348927598900822020) (lf 3449251) (lf 8707836081472738623544) (lf 10773348927598900822020)) (node (lf 12953559197) (lf 8264916047727113371672) (lf 12953559197) (lf 12953559197)) (node (lf 1728715) (lf 8265105215404137693238) (lf 1728715) (lf 1728715))) (node (node (lf 7527046286980775231620) (lf 1153061708313116862) (lf 9076861011850404134926) (lf 7527046286980775231620)) (node (lf 26941055082509) (lf 1008892084880957468) (lf 9445705857616602398800) (lf 26941055082509)) (node (lf 12027736550504451858498) (lf 7822203199355556839452) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1990885) (lf 792718755963994124) (lf 1990885) (lf 1990885))) (node (node (lf 117108525670533) (lf 3309861) (lf 1044917583901933590) (lf 117108525670533)) (node (lf 106114751783081) (lf 864786790463569966) (lf 106114751783081) (lf 106114751783081)) (node (lf 1062970472097464460) (lf 7896026205547059920926) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8855486620552901755048) (lf 1098975076504469552) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 119307280490633) (lf 3539277) (lf 7969930279830390702118) (lf 119307280490633)) (node (lf 135801968320663) (lf 1008918479804039244) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151174) (lf 1080987067146436704) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 70926084186161) (lf 747672309497905160) (lf 70926084186161) (lf 70926084186161)))) (node (node (node (lf 4765048839) (lf 140204310323383) (lf 1152998479011299340) (lf 4765048839)) (node (lf 88859811120685952352403462) (lf 711652308504789016) (lf 972891874627551300) (lf 88859811120685952352403462)) (node (lf 4228243487) (lf 7527136356769936703512) (lf 4228243487) (lf 4228243487)) (node (lf 1810645) (lf 8265105220901695832128) (lf 1810645) (lf 1810645))) (node (node (lf 5435940877) (lf 141304358772929) (lf 8560117993903508357140) (lf 5435940877)) (node (lf 130304007577741) (lf 900809546275553310) (lf 9076861052532334362712) (lf 130304007577741)) (node (lf 57729796874309) (lf 7379562406379015110684) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852597349) (lf 792718756098211854) (lf 7852597349) (lf 7852597349))) (node (node (lf 84023517546404981246148614) (lf 3457327) (lf 792723699068698660) (lf 84023517546404981246148614)) (node (lf 12282405043) (lf 963869282075697204) (lf 12282405043) (lf 12282405043)) (node (lf 5436448841) (lf 8265060166213724373022) (lf 5436448841) (lf 5436448841)) (node (lf 13429720636300764741676) (lf 118757658394692) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1946329101) (lf 3342681) (lf 9445561724836340236336) (lf 1946329101)) (node (lf 1405158271937314840) (lf 1008923977362178134) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 53332287348821) (lf 9371810775139363586092) (lf 53332287348821) (lf 53332287348821)) (node (lf 132507192074417) (lf 8781478916191355863048) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 110512261111941) (lf 16443580601) (lf 6493992582353198022670) (lf 110512261111941)) (node (lf 101716168335525) (lf 1008895936929988632) (lf 1099008059235991620) (lf 101716168335525)) (node (lf 70922862534705) (lf 756691609286066204) (lf 70922862534705) (lf 70922862534705)) (node (lf 1827031) (lf 8855446073854818779212) (lf 1827031) (lf 1827031))) (node (node (lf 663601) (lf 3285391) (lf 9445669795834234535956) (lf 663601)) (node (lf 91277957943850287122169894) (lf 1080971123556745246) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 118761216090248) (lf 8265105201110486532124) (lf 118761216090248) (lf 118761216090248)) (node (lf 7047274567) (lf 85222218055702) (lf 7047274567) (lf 7047274567))) (node (node (lf 6715326495144419672198) (lf 3359035) (lf 1153011673150816292) (lf 6715326495144419672198)) (node (lf 134702322573461) (lf 1144014369366499382) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167571) (lf 1008900885806055468) (lf 5839167571) (lf 5839167571)) (node (lf 69826438291503) (lf 1044953867785797659) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 999903581552459918) (lf 3309923) (lf 7969930285327948841008) (lf 999903581552459918)) (node (lf 12416622745) (lf 6346382606463792283672) (lf 12416622745) (lf 12416622745)) (node (lf 119311441764505) (lf 9371810776238875213870) (lf 119311441764505) (lf 119311441764505)) (node (lf 8892402629997261095088) (lf 1098953083654291464) (lf 8892402629997261095088) (lf 8892402629997261095088)))))))
set_option maxRecDepth 524288 in
private def p35500 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x126c3748591096d17662c891908baf175c31c85d8a89f164c25b544d809e057c0018072941b26245068720a8771b848bb415d893a130c0ae943b134d512e38485bd09855126a1680531416511e039891193d624421e4c1b900c602221e3c3c708420f22a22c03d280d4eb611593aca88706140088084a88308b41cf825d27921c9a48aca37122950fe0068180a87b2524a1dca1f12490e5e15084fb01190e4e1cb841b072550e633f85d08bab05b434185d48b5704d433085aaa86f15dca1ac6790d55210635c884113f6290c51a54338d0a1e4c45c535788ea4d5aa18c4711179061e01e8083002e02ea0c1c1870032060a9c0c851270150be286854ea62b007c056931492ab28ac4aa495993262562a16c6ff0e4950ae1578300a8531d243d35427812602da0ffc41f083219f40ff5425819600a2a11c7790a995086053906484f711bc239827aa83f507c63382111851507e10582231a9d4ea61b993a8a83b11b41e0541b820e0602a0cc6bb0d7a1e9aa0bc8f10d5950561e78c64a82723146155307860222549835375a6ea0f7aa01c0a719e92546a018950a8231c9447b8a02847b08ac01982c70479503e0838148a81b1a1c322540b8126035aa04c67f0c89501e04980baa80b30fc1058d1ea8072914525532983ae4ca43225401a80231e41098c28a803082c1128d6ea7ff08c49fec71904f54fde31886350a99294e201849483fb1a1c0fe46afa72a4fda356c6af0c621ab24c3ca53082e264c4c353fb8b121a0c2e853f9875225ce5268a3f12e54fde9fa8c11040a309a9fac20b042e323a9f9d3f327ea08a41098c1ca7eb4fcc613821118c94fce1058225044635329acc47326b14fc62ca8c4c83db07540f653ef880612329c8d39127db08a4112821f180d4fae9f58223042208745fd53eba7d6301c1028c1ca7d7082c10b8c86a7d3024c05c53e783b6075405c53e5948628ba9f1c233056600a29f0c8b50f4d4f7e1cf825ca7bb119c24648f791ee268426053db80361b629ecc70d0983127426053d7893a017c26153d5927a4f4e50f8a30a7a30d7c21653cf84621c5c36c53cd821e17242c553a380c24e8a4b3ca3712cd4f2e391825b27934c2c50153c79482258a4e2ca3f13894f163d280d70a9d4f0e68082051add4f062298484896b126c25a53bf926e4ef652089a0a77718dc321853aa77308ac11e53b780c60212861c19d032606a486153b580c2153a9d9c49b0dc2137c25a53b18a1a14ea353c6790d4d4ebe4068644a75b0dc43718037047d4eae37084e30e494ea6116805b073a096c9d3c3db274b250c5208978a7470ac404c80d6a74320e445140c18d1211dc45f40bd817a003c060530f88de4c3a9cfc8d9117920a641a88290db14e660eb81fc8c3f11ac33d88df117a1c542208659114a1d240a6452d8cf64e62293c5270c3e14b29cec6490bd61a5a9cdc65f105e229a9ccc8df272f11ac45f5395844a087c9c9c21317f54e469c88c11043a31929c8c2170446339a9c7c663114930b628886850f3222fc2118752829b228c452880b0de61b620a3c1470022053224bcc2d17fa11240f34495892e106424a408d811a0034045538d80c6022a47dc5890ba523e600588fb11f14e2e97f89eca6770cec99d538988ea23029c3c6f105061cfa9c2c231076e0a3413c53838dc608f29c0c4711175247e49f81211207240c48f536d8e2609e2003c2310e260a2413b4001800e00049b6537f86ce10b29bec35f07854dee49c897aa6f3111c225825293b7290450148ff91fe276c2fb5377820e06129baca0926e7287c4be53718cba19129b7c99d0e4928665208a18933b24e4502494193d6267249cca431271241648289408137076c04d4303860e0c0c216536d8dc21c9499f84b6a6d7287c4ed53698cae14342b7853aa6cf09ec38b871911814d9638c8278a6c708c413d52f78cb64bda9b0c44903d54d7e09f812f00514d760958139005107ae33081eaa6b719742d453598d0e075c06a81fea69b07549a653578d0a1e9445f5355887e124a9a9c43d09214d462208492a5e71864979534b83aa4d2a48eca1f1239284e51b8a12a69f290c4cb49cb9492272a4e9ca4512a1273e4fb89d2920f241c4e7497593a627dc4ba533d83aa4cf29a6c665269710fc0f65349867e123a9a3c99d13d624fa9a2c6630a7d4d0e4cb8a4313b14be633292f8a67b199c99e5341800e000437084b50e4a4cfe4cb8a4314094cf622681ec948f0cfc99c4a25944a1f3a514c2b1062d28965238a49144924264848a28a67710f424653398802123299bc3f725f54cd6213831ea66702c40f65331846608d4216532f85620ba2996c41d062d4cae2258775114d4c4e2289312925729144955329821e07f2993c98d12d729144b5532589461294322532386b20de2990c57f0b854c7e1af82b1088610b298ecc89183e34c498dc445263304cc97a531784460874604531583da07a42228148a6270d641d4531187de0732987c1d702d607f2986c937261729044a1499194a61214485c90b132127e647b89f90d714c1e98388b0a61305bc0e65307949e257e515895e92b729244ad5305820e00a2981c1d703fd24c65248930a603294449ac9f712694bfe5248a46a5fb0fd497dc43b09194be60ea80b525ef11240f641eb83aa04d40f552f583aa07aa979c081039d) (ReplayFast.packedGroup 6 0xe648688375011645dc1ecc6e90b2e2082045d18d10fa46440af84c7051e38748688375145e290c4bd83d90316022aa26c15f099e45daa25c39f274e4f7a51bca1f134e131250eca3714394db616186e50a4252d24eec70d00be08b417989dc9c47250c5208979290938760df8c4d807e02224eec74304b625fe3c18925929a26245114161949225fc20b415f82be012c8c6918102c22494031806522264554386888910e621fc8c59193232216dca388809074a524a492d18d02be05848c08fb911122214439918b232a464ca4b85b5134229044eb94a08b9b08b4a3c4161a3021274025916b0b9a018c032806122264554843839d0e1a24944ee918b033605824eed15522d6444c1ce84fb10e2530a492c06522aa1c348b5806322260e740309087093a012c0c580771c3a462c0b0c5b70986269c50f892503e605822e6d16b2302012c7dc8c4d231617348aa89dd28ba444a4eec5b713b917367dc80690b9931368b5804b189a01ac8aa9455035251d2626d16b093a012c889887110fa464c8c887090b7a0e84a2588092925277e37787490fa61dda358c6b10981277624e89de8bef0e74a3d45d98936069c4ee45b1837e52520afd44d1f7246348c0849d02be0a842d883970106462c00885d9270a515c8aa805f0e1a130c4d18a43132e4db443f91908bb351347dc918d02be0a842d88083007e43441cb918b2302444c02e8191296d16c68c0944d1f7246340af81b7222601740c594b682bf46048b585d902be444c626808b010613ec01f918b22ee43440d385f70b624552626c29f22c2249c39e8084924f00f4079903082bf0174a62808b0106313427d803f231645dc868819b0b6e057a2ecd16b2302062ca4f84fb0102462c8bb85d9036243442c985f722aa52bc8c9886b10ca46543569191072616b434983751c4517de24e82310e2609e41cc83bf23261c242da89dc8bb34604a4f917709f6462c040818b22d6444c02e85b7189a1cb42ec87090e0a464c8c7886b0bee1c348aa45f7a316465434986ad2302444c2db916b046209e4a5d946f092a458423f8e5e8bb3127426189a1124e29048c989d710ca17642fb4c4d87320e74626549f831645aca5f9113037206c48c594c7010e00f481880f301b64584843800722aa527ca6054c7a97e444c0dc918b036245ac147915528c6527c8c9547380be51cca3d54bf831645ac02e94c5010e004c01f917721a23874a5f918b22aa16dc38982790732057aa62c05d051e4554116870d073a51cc12e5495807e0212385c70b27be202442294951299530e1e394a3832a31529b6c02b294531368aa823126d928ee01f80828b6345dc8c5916b21a2164c51d919310ca46441c98375189a16b62d686330b6128ee386849d0b6a0e7c4eec593007217dc4ec89dd148627ac4cb8a3b096e1acc42254c1a95e464aa31c05f28c551cea39894ca95f1c3402f85b5073e249ca38549fa1a2462c8b5886b10ca4654356919107261a4c1ba8e1e924f26a44d089eb148228ec4eb8845293e202449349df8e1a0e74a574927a32221dc8ca415f820a164c0af85f7124e26244ef54bfa2d60e74386805d093a38748c585b7295f52bc26154bd90d61252a5dc8570bad38768b5887110fa18240df919323220e4c86885bd06ea3872a2bc5b30b6a515c0c24123806a04142c981df024552e633081e8a94f18fc31d85d0a91b265c521805f29194f1e9e3894292432904490544da89a4632a47c39d04b95136a53944d22d62224a4754a7a30203e4a2a94a722c1524e4d4949310890e061c0837b0859529e02980732972244c8aa89891356529aa31d47128c64f7aa5cc05328eb51d403954b790e6464c44291951112462ca3885b5134229044eb949ea95b14342a954ab910621c443e919523264644455880910855136a269180a7bf08b49ef54a3a8a245daa26d4b92946014ca269193295a45541cf947b1286290448694aaa89b21c48c581af296e1c44029823104f20e641df94a7222626844d385b71482287c4868925289952e68c094a3051252de8aa805128ea4f644d489eb129651ec1cf919310e2462c0d7945500e552d63a1875c876b0ec41da82d083fb07f4a0540078612001aa59c6c90d9600a2a58c49d074a512ca57d47b28c7518c4d454ada946001c18485cca95751540d48072a9531c143c154a7a8de463ca52c7050981528e07c9160a94306aca4fc6930bf10b4e18282d301320ae2a4ec6e922ed526e02984c0a933211c36c549780a651c2a4ac989147927ee52189fb0d71524e4f58a3aa92308c413c548f8356462aa46c9a327b1522e00f80bea91308b402893df8e164f7aa43c7490eed0ee61dc8278a6ef06cc9bb548588fa0f72a41c2b7085952062888752a8ff078c0a5547d80625142a3dc22d0e1a09729c2c713270951e6178825aa8ef26a4a31825aa8eb244ca39c98913564f62a38c49d0e1216d4261546f8616001aa36c1c328d70a6c046546988ee1a249cc4a0d9012211216eca0d12990b4616e82d10859519e9a789a2a8cb16941c38148a87b08b40ca839d02b650f412e546393d6252aa2dc9a928b61c7aa30c63b0a7123de47b8994a8bf1b343d3545d80c63ee403385cd81c2421a2e4c5cd0b921912a2cd4590e49516e4f58a0aa8b34ef450154578776464aa2ac03122ed514e179825aa8a3)) (q (ReplayFast.packedGroup 6 0x460699293ae84f30a1413c415d80ba05728bbc701287945ae0339442a2c31c04a20515589b65122524c70127952916382945c94830144a2541238342048a51fc23126cd28e603494c0945700f4a574a1f83825192500c4d72319097e387825e82bf0e7c0af455580a215524ffc7af26d927de02f94b08bef017c2fb49f584564e0a4f5c22527e9187e30f852c93d31994999423b845608ea11cc22b047108fe115823e83c307440f044b1893612c2259c49b096512e624d84b893cf0f3c98941f583a607d212bc22d04ad130e24e84c284b708b412d4259845a0962456c895115922ce44a88b2915f225445744c5893a1312458c8951161264e271944e92ef264c4bb498393ee260a4e4c9f713e926f64fb89c8931327dc4de4969931225a2489c9891225142e4f5850a920327ac48049a993d626a24ddca2b137526c651589b0923328ac48c496d947e25b24c0ca45130123f652288fc936f29144db49b3949226ca4b8ca4912e1279650f8a3891eb290447a46b994021ae24f1c9ff0d7118be4f2862e93c3279c31749b393c218ba4c1c9e90c5d26064f1862e8a1726cc28544179306105a47ec981082d002e47e800a91eb23d400549019202002a889c1d52971434602c94a4872f070c1cb508780be51ea818c4d9292d08f6373823c9f7312949e64f1180be4f62519c4672675265e117937892fb1c4c9c3492783aa4bda089c1d902250ae611982b884ef08c413b41e783aa079a0f4c1d503d107be0ea81ee84a708bc1294251845e0942126c22f0499093e117824e84eb08c413a4369846a0da22c5c4a50b1507ee0eb81fa8403075c10041f983ae07e21dfc06b077d12fe3428a32896f01ac9c242d384660b4a003c069000d125e331932a876f1c04a4e41f780b2017c83e408b80521b2413b40018116249c000871d0c0a13f2000c001124e45dc263949f23024d9402f915501161bfc7dc911300c63c440418011007e00f40c290d120620edc0ef916b033e4d0405384968003022c8c086ff2876249c263936500be45548898fb9051645ac3928a09143e25f48bb80010b1a0a1c8b0807f293e018c23e81f721a2041c0a4818506d60e641eb41f7a3024d9402f91551f720a1c8b0828b22d611f404586ff271a462ca1d8927098e444c3928a09143e25f48bb8001097e527c1188059210e018c2cb84b7033e46448c983dd107e0e640c1868701aa07dc9b3899718d14e36493808b0e3a177427e44bf8dfe1274a2c84be924f3ee4889918126ca017c8aa949f271a4584031892701094e36143938ca987058c014549f9f72022c8c09113036243440dc949f231553061438086a93b138ca4e54bf836e0a6c9c642ed80ca08c4143830904ed0b9e173841d05d9444e889936500ba4602a5bd451268617eaa57c29b010526163178417130a27a2a27c039289d52ae00f80b693b718d42a7425d8dfe09744ed942ca63f11b498f492f925e105c4c2c9f7130926861b58148929b019414583b8928726244a6425d845a12744a189a104ba130ca50c3990b660612a1dd43b01154f2e11682f30f6a4f2aa4fc4d70dfe45dca4ec03927564cfca275365811646049b284cd22ed4dd69ba8720a92b1b84a085457a7921c929b2d17728ae46021dfc231077e4d92a2bc08b14871b8437f9410932f21e424a44b78072022c37086ff093a1c945028a43132e12dc2cb886723214e2631f85da84f708c4134826104f50c0e343850d0a9909e6118827904ee0eb418153158cca4c521dcc23107713ee67dc808b2712515aa49c9ef138729144e1544f89361b84a275453893a514a9d7d3af0c8a043c2c5548f8d0a191213dd40b04f607f2a42c10b0c8951e624d84b6a8ef08b412e546f845a1c04a4742d38e9a0b4aa2bd18128ae26a44f58a0b28dd515e7dc805328ad51be045943b2859517611694a505f651da9fec06b04620efc9fe545781161bfc260402d805a06940395455819a00a2a29c5b7098551361169452a713139c8bb51958e0217328c7c0970c89463636f942c87731c641dc4c4d833a01ca51bd33f285928ce3d29388946306f46264a2f929a1ae44c48a0094230a7c3fa873e93fb06c4042470ba74a0f7212fc29f04bd057e028870a811746348c0849d0116012c4fe8fb900c6019488991550e1a057c8b5888910e621fc8c59193232216dc1d28a1084bf1f7c39f415fa302057c12f808b13fa3ee4032915500c6444c1ce91810e1a012c24e918d10e221f48c991910b7a28464048845146e28e24fed44d230115560d1837528950f665218a10811746040af918d0116222412f408ba302057c045825fa316132c8bb408ba2d646040af84c7231a21c443e919323221c24404944d1f72022c8b0829f1c3a43441ba917707b228b45208a3304be1c4c3879155231e0e7ca55425f90fa46441ba918110e2464c384849d0aaa455402f839f045a21c48c9887d2322202437483d9146228b450f8a4113fa252451986b904be52ac421874105de463c45487df0f4d1556003946f0aa3154431d85548117463443e919111064654438919308fe28bc8aa8713011528be23f88090e12017c1cf93df128a25344a18a43131229045178a3d12f221141eb83dd0b7a0dac1ba818b22264344083803f293a05242c6881a81174634438919310fa4644404815f098e08c414782791c3a) (q (ReplayFast.packedGroup 6 0x13ec27b92ab25d24b2c37f87c282470234a36818b0372491c8a7837103be041448f823e81434b7c393910705da4ba400391d1250200e42c99383008200f48d190710dda506c046818b0142491c1b8823f127a24740ef812481431bb42c98039093608b4a5f914f020a016c091891b1206247447a893f13364ee405084b8a837131ca3c948d25554e0e0308087098e027a176c2ed25be1c9c6cbd10714735274940472780c200fc04384c72502027e030941b013e4ba4003829f23a2021c27c84fb25564b7ca668e39132a1c9c88381b1229e175c2db945b079a0f1c1ce8d988e4f00e42c984b328f21454376944505b2468a04fd41b0936365c3709071006a1c9c96f81bf038606e48839247229e041451c91d1045a016ca378945269e23e404f84b494731c9c96f8d9714724e0c27b92ca85db1be438082ed23a153369c192ca8e4f4aaca0d86ff0e4e4ef4846914f036252e2a0dc06101060a7c14392e923a21c04a0d9452a99716940a454c98266111433292f4a5ef04cc222853325e9365e030803d25ee365c04354c7899a4aaaa62c03b0dc61c8c502934f127212d49dc85150576511297bc061007a3e3c26392ab25021c9c71c91d1050e0bb418486c925ed1c9e3708726a8b706f49234d97850e4744380829123460a6c923945b098e4aac9408e391406365aa5cd49d220d516e01e8061010a4aaca2d94af899a4a02a2dce3928e624dc8a793ad0362441a4edc9db2501514e14891a30dc61c924edc7c7242e1ecc975902f23a24aac26989daa837280c9c6ce3925554e0e07a90708f87010401f803d2346441c838910b231a267c3d987c30f8e241497592f1242e4eb41869247053653124d0c03b28f208fc2c689a0a2d31c048b445d98b6e1c241d085d8a6771c3402f82f327e94bde13a823101264bdc99d53438dc228dc885533f8c6215328c8c3130e2e4d8a88cc3132321445688a85b722314cee13a940b08de07f297bc02902ea035a8c6d33f2215063e0cd83dc82b704140c7815a83ef07dc0008551205e4632846c05d28a5422e41286d8a10b0fac2465083885a41ce16b874d8e9a41ca840c2b70db141fea2d84c0a0fb18f4321854ea0ef18640415073812a0ae2810d07f28811ac623584928bf711a424943b788d24bda1d9c665296107de99d908b295e41f484281f70e1a0edc84284fb2112131c00083b320ee16dca6394b909850ece00083b709f642243489083210a131c03186b12706408401a851d0bf606b40d0908120e64ddc1d9941b271a0eec981908d0c6218ec2da853b1cf517ee0318edd0bf616342c99073007e4e34083814514fe2a0c6399315005117ee2fd934309651ac60c581b120e600e42c985fb13b2275c9a793bd0d6251e2a63c691032e17e2a62c48b0fc60d52a5cd36b134d529632c889ea92b0ebc0c2543d80b651ba9e4c3870b4d4e0e01e8082a683119c248533b876e1cf4845516f8caa16a28b4d1950f8e4f22888c4c10f66516a845c3b7098e52bc83e908b0e0242140fb9495210541fe5018e39a77a3c426d5c6892605365e370872493b73c4437088f7a77a1c9e501942c876f1c9c00089db2682365c1db9077011a0a3c1458287211641fc3e3907f2102065423e933a8e4f365c4ed938313b6023400083b713b64d046cb88f705160a1c71c800100aa36aca5281950e4e45ba6d5d15b03e636aa71cd15f1c7245a2885c035287938e60f9819508fa307c88b8c5c91ef019471c8089007a23da71cd11100b20a1c8854dab832a36aa0a8d4b91aae054471c54b982aa054c69e4d979b2e46340004d97a95e0edc83b934113b6365c83b907d210a0a6ca5c54a583e636ae8b88c1e9b2f365ca528c2f1b56054c6874d97985e36ac0aa8d96a7070a3c04649db93b652bc1db9341270600f400094c500ca021c143918ca98b41dc83e9085038652e6a399080a96310fc97a511788d207e24edd4af210a0edc83b90890b6e4d044ed510ba22e1c9c88551198b7a467a88ad1150b6a4462a57c0e90001529623781f8a8e70e74a39544b86c2044a9a0c00101d2512a887c28f00ca021a817c28700ca4d0247bd02f222e444488786ff00b200d447b943c93b7000434889db1ce1527e1f983c6a92f0a3c39f547b8cfa07eaa32c407010d517634482008a1f143c04d4f0f9e1e19128b8c68703f5443688683a522e151661ce839f2231513e0319312a7074e0c000544ba10a132484143b780020edc01e9382a67f4cfca2053c9a7925102a24d4410dc200e4502934f28f1465602b9194a8871c0412d54418dc21c8aa1ec51d276550ee449880b11214fd69b38f108e4f1bfc3e38726a7b3041c98953cd8e6a21c443e88170db14f2e31c863f0a9d4cee99d8c6ea75f23cc24a538d820e506c0c2846f270f19f4981538588de4c0a9c1c0e901ea40821dbc063076e021a9bcc05926db3c4438682f126cf26ac9b2c94304b54d0618591918e2e09da8c5d1912316460a1dbc063076e0212393c4c1277a280c393533b98ba23bc24a53338cf250ba090c68708ee4c0a005c121123a002a995cc65184e081c60853138302061423792f78d0e4c0a1dbc001076e46328c5c4c922f10ede0d881b900020a7c143918b000203a483e907321160edc8415193840a33ba8c8c4dd09a245d28c6c0e901fe41fa8c5c0e92111276e353867913b5) (ReplayFast.packedGroup 6 0x59c08944b380c606dc04442ed85320104032805484bb1bc412741259272281439140a192722814a1640918b025022005d2df0012485c95581252346002c015803f007a4a0488390710996164c15f809e80174b7c95580a125be024495581252346002c082c6ed2501002e12e92e92346018c08284b32502041c01d91070bf2267c482823f05da0dc40058082820b097497491a30012485c1b584c3031606c40db9107248e00dc23e8105047d17e62c994788987018c041828f23a24a0401d823f1c7224da259c0630bf225144d19281007612cc4cf8905047e0bb4041828f23a2017c38690872942130a176c1b1036e0bb22fcd34f250212ce01d94790b1a164c88381b102910bb69238371220d09768d186ff09ae1b8c176825d248e1c94502934f12724eb488381b1020e268494042ed8012485c015803f007a4a0488390710b260afc13d425d836e1b8c2fc828b23a2017c26b86ff00c60974940810729710496955809125be049497486ff00820bb4259828123a112ce26b806300be12cc88381b1020e0974393c6e1250112ce37f8a3885db018c04181b11b2d0496020809100c6002490b8299010e13e4092427b89c6027a0aec371275a04169bd83de818f4dcc1ef4091812242fc00480e7242d0286265928081230244838803d229e4b7c03080a1010e020c263818b018e474402d92ab0b6e1c3426189ab128617dc92381bd220e04140ae81f12816063e177825a818f031c955412581fe4b2a063c06101424464975809120e200f404384c70126453c96f80091f1e01742db87050986268c4d4934f1416031c97480550e264a048d182770dda00ec25a830f0a2a02ec9f4844905c9031e9758009242e1ed4a2092808143453c96f81252346028426380c723a20a3c97486e3255601742db86ff11ee130a063c081098e4aac02d8255024a468c00492170e1a031c71c82a114064ba43718a490e464bac4ed81878a924b2a050d2df229e02448388061007a02140c580a1248e0a2c1508401037a474497491070e02041495585d709ae16dc722821102b9045e2db84d10985028601e914f024a468c050897926e64c2c5048187022e4ba414791d1210e4aaa08bc3cd2346018400492171f1e1c7437182a504f6464408b92ea830f0184004921707320e748e8910f23224ba497586e3022f1ed437d87208143045c1cc80a1073a4ba414791d081430f348d180610012485c38e82a523224bac3da86fb25020284a6241178012045c90b4125852a0a0414c924723a24ba402d870128de4c2c50193ab2501045e23e818e813f1bb49dc934728f1024600480f3242d015638986f1292209dc128931f049d002e150924680130494940800901424b7a004c09f217e0494263811723a20a1c0328087007a41c40488041234608ac940849b011a062c0158009220e51b40dc9247229e0dc40ef8055020a002a092c12520e2027c06d90be82b71fdc39f4125813e42fc08b91d1205e4bac95590d113464d3c14380650012441c01e8087024a13e427b92e925be264c9404125813e045c8e8902f0aa1045e0c3811725be056c004910705da4ba494080390b26049427c92cb25563c444d1934f28f212cc36d86ed0a3a468c838804105b2093a092c72700c6061c04f8125217d1c9e8a792ab0012441c08b92df032204140ad809f217e1c342db81f302b91c7e47f89a68bf3018c0db808285db1c0408b92df0012365a0c3c15b0012441c14f829b05224ba492391a30e024eb44ce9452822f056c04f90bf00ae08b4004910705da13dc27d928125564b2c974849b00721b8478889a3269e24e49d9910b28f21454838803d0bf202ec04788f90e3e045c0c38291047e468a38fc1c30372491ca39914e8bf30aec16c89f523450bb60ad8255013e42fca36924705da02340dc914f078e07cc1ce91711a790bb6a36924702b60024883829f05224ba48d18701275a1b8c9b7415b898e4a040ad808d053e531c974415b8bf2468c94086ed098e0bb4a3692470012441c01c8371047e24dc490809f217e015c0dc914f03e60e740ad45f98012441c94080390936131c176946d248e027c85f8057045a010414883c9229e4aac082839d03e613340ad92e912461bc447c824f01220b6483842eda5be02849404125810e00f406d907080134aac00492df037e00fc17691d1024a16c4046946d00c60a7c92383c7229e4ba4a57839d29450bb603282870105049600492df250213ec974809f217e01642638a42801300fc04f90bf0012453c03181b1020e4aac02c80850106131c14f828705224ba48e891a30dc60972081c939047d031e2ee814f0bae16dc8e89247078e066c1ce8c568013053c2ee803f013e42fc0f9812525964aac2eb85b700124ba414f84f9221e02348e881bd248e0f1c1ce91711a7d002695585b70bba053c2eb809f217e07cc0cb8055007e135c37f908d02ba26944d389a90206002448a936b14160bb494086e10e3e17e48b880c715de30945798d6905de020403b83510052036c838821f015632322fcc68b0bf11c7e3d4871e85db45c46ab4125813e03a485f41238d0e4e62050c4cb2555027e050829f25d24a04a63928101420a448d1829f25d20a6c923828723a2027c01f9107275a4e3449b40a1a50202849c1802b008200fc01e91a3220e41c43768123098e)))) (q (q (ReplayFast.packedGroup 6 0x196c97653b78ed622929d5c15922a54e364778492a70720fc891537b88d62364249534385be196c982c8f11149289651288b0a5f723c424952f1936e14a2976c8f3286d4bae1088223183d4ba633e930e930f225441f8359130d4b2e23292caa5bf119422092cb87da1242955c46108c6349a940c42705c9491e246921788460b928e8c46b11be124a8d1c14125e944460549110a32319dc30086a8930f261c459518d88ce124a8b5c65b2961453e41f88aea23323c48465111894e441c83f8526a20f10d432780a9217f047c0f0508d8c161954354507f937624b24e7c9cf14a141de37b824ca0e311941f092faa05f196c9a5501f8cb607b2722c46507d6124270ec6ed0791365e3788041049d276e0e1837313b5362e08381b50086532a2d1c6330b46460269fc043029607540f2864498af019c9824c4d8e1a096a579c10906d1061e034919080bb0c044af84168013002402e8549030d2bbe33d88bc94871f7439f4a3980d2446250fc161129e0b3211cc37104710e0e0238382923b1a0c981480f901e0da2481c47f07bd1c9e021947e8dbf011c37b838b04a106ae4e685be82071b8c1e4400b8ea20ae2004c009203e040c00592e90012407c0d584e725010a16332853883574aac004901f00a64bac00592e90df606ac015804500864a048d191070dc241fc004901f00a60a144888c4c850b002c97492eb0f624bc43da92170f521b844a5893f124227d492382bb09160d5c1a9828505de510c8e841ab8012407c48192eb0012407c029800b25d21bec26087272596024c004901f00a64bac00592e90df626ac4d489131416247403980f90352064c0ce8223044a06ac90b9247229e441c96f8067020e287c97686df0e461ec497886a309162e645ce8028923b002448e901e8e4f002480f805325d6002c9748727147128ee2a3864494731bec888400b8012407c00580f9242d268629489bb13c10156141805492471c1ca264383852e1bc41c18250923b00c494041c386e61bac11f400b8012407c005810381da41c2026c35f0789002e004901f13420134015802f0016468a026c1c3009a002480f891d23a2040c486892282074bac383804d277a4aac08184c0923b070c02692eb0012407c00390bf123a01cc48693bd21a24aaa4edd37b07b50136004901f00a201348e88007217d269e2c9809e934b041c9cc41c38012407c0e19247111206ac96f49a1853a491c0e1828923a2002480f80510526468c01792ab020651d24cece391219248e039891d82064aaa481c0e1217d070e00481a9203d061e965800901f6407a082c7f706ad040e004901f099e4a0202ed0bf0012038480f400b85b20972004d2ab030e00f40058103248e070c00486ff0e1a4ba48e884fb0542019404440098016040c9238009072e4ba2004d4af0012485c393805d00ca474403090bf28ae465202ec187007a002c081924703860214393800b0012485c26384f725964a0448f805d020a280a0c3c91d0206491c14591d10012485c481914f00b60a849748701052a468c8388033057e27d449b930b0b9a42fc12d82f325d624e450287272556061c48fc7c709a61c8a48ec00b0206491c0e1891d259613dc046491d8012485c07b9070920741c40058009242e240c27b891c920741c400589030206491c0e1808c9207040c9238009242e0a54150828b23464ba48e886e30e020f2449b930b232a42fc481891d81ee4b2a481c00b09ee247495548f583724eda2d2c5150982519c25a41059c72474202ec4df0012485c3e3918d20e200f4a208a03277a002c032805d0981040e08191d1020a1c349554105820a16921e4c033057e4ee2082c6db079204148d143c991ea4ba4004921702064744005804105320f24128914f06d60e7448a89491106240a2d2c8f525d2002490b810323a2002c2d2914f073a24544a2894912724dcc48f91a300820a64378825111060dac47c92f0923f4a0447a92e9001600ec11f837310fa4bb22d2c8f525d2002490b810323a2002c0dc92ab00be247c85f85cd128a24e494083c92346248401d9107047e00fc083836b06e605242d292ec924300e41b8823e879313ec02082990791247e47a92e900164aac27d810323a2247602f8063001606e40049217010a00ac020803d234641c415f93b9126e4c2c9de9087073245ac2d984c4922b016c1ce947691eb4aac940810323a2017c38086e1099a5042081c00b0012485c032891525d2040c26384f725564b2c94086ff0f8e4d0c838803d1486017602e8059229e42fc0dc94c501060a048d1462f938a18ba081c1030502468c47a8371220e002c03285b091eb24549748103050223d2081c91525d2040c032800b1c3a441c48e8d8b295e4aaa48ec37506e24bb48d1804112371bdc12848f5a50223d48d1491580ca002c00492171f1e13ec14782ed0e2638748d1887d2922441c94086ed00764bb41cc8377047e220c49e8903a5e24dcc47cc47f07ad040e005810311f221f497448f9a5020dac03286e111ea468c020828125561334a168a0926e6020c0049217031623de23e83de91eb1b8405092aa82070dac03283cd00164bb447a91a307261bac47b828f25d2040c2d840a180761334050823e8207131c9559281285a00ec0818a0491ef002c0df8a3a91eb0194005804105021f0e83b80868987) (ReplayFast.packedGroup 6 0x253aa89c8f1232153ce20294f2aa2310145715501a8da2582a7ac44111494c1632c8441260953ce4788490a9d723ac32c86a8987719d4231883f1875070632d843f25ea11ac46f867b03821242a2fc43b07ee1242a08c77d2683118c33a88b0a63b19ec354530188d6234c24852ab8a26026a6aec13303cd356e2b08a249aa71bd41274d3d8d8e517a638c2af143d31be408858a98d70c9ca294c5590262bca622c43b092130ee0ac88b3260207d24b0c8e503c2082c4b04c2f87f212424b0cd531a7a07840a89411087e4b2c62a845b18de30ec32d919118d619cc0ac8c2f080612542488321067e11ac6228c71018a0abc3be89610601354e6a981e09aaf214445e4d53841608146044d3d83c2084c69e496183ea24d44b04d3d91de0784105820518da343c6044d318aee349e30b86ac9a1f196ca1b4c1f91b24d5a571c43f09212b7e474862b869612520f0c1511a36078421c8c89086a34c433394eb1a8a2b7c3158d5895bf110447594ee8c57054468d81e10872322421a8667044a4c720f0d4eb1a8a23940f0461f8dee1bd4453437b867e124a0f0c37b1ab20784a758d450882198c45192cb106234f469883590c56357422e82250c3e307c6938405268118ae23595128c3f054468d82af06f635640f094eb1a8a11049c787691ab61d5433188a3112a19b4462877d1162292ca7988fd013a0744a80437b83c253ac6a28441271e1da46ad866311461d540a88d1b15c62b7c30f8d5d06f6349c95582af0c564b2c8c888311a7a355c6988671107e261ca7a81d1149632244e9934d013a54321bdcd450882119c249833f1a1d0786a758d4508822b8c56f8d5303c2292c1bd8d590c3e23ac32c8d5d11464b2c8c88d3d1aae19c441f94f508ce1244a85c881268553d669392ab0c5622ca6aac4670686124a315c77d286e356a1bdc62b0cce0dea315c1511a3653ac6a2844111ca192ca888d552a2a357444a92cb1a7a11741128c1f080a12442338d27055e542c45288a30eaa206441894f51a62253c4a9895706b205844e289890c5a0744315852919121a4497a81150b395456a758d45088211ac46995138922100c6875511a9d63514220821f191207ac1128c1eaa1f20bc45141e1a9d6351447281e0aa1b0abc19382cc83c353ac6a2844103c21d5445286590cce0dec6ac41e193a624ac0a88d1b2a1653ac6a2844129ea078445186590cce197c6ac8c891aaa086c8838c1f07ee34c20f0c1511a3653ac6a2844113a6542ca7a950d183e078432c86671ab2086c64441e182a2346ca8594eb1a8a11040f094f31ab1542e04e80a92a034cf464454f3903225ac4e994eb1a8a054468d94f5079a543460f821b19124bd408a838729e634c20f0c9d31256110447595012a163224054865303c253d4a868c1f0232046c69893a11aa954362008d0ea9eb1254248832108ce53d4166550b888223ac97a81152a1553cea79837906420d6424984651a79542e40c89c3105e46446aa8d570c9e15fc2ce85dd268553ae975821d045253aaa84c44d1149541e47186a8aa0b196ca7355038a1a14e2a80c7550eae22944738d5a881f10c4a79898d090a104420794ff859a0de44b68952a9e7274c4b594f28b4327242d0851b0d2d53f622681eaa9f721bc2eb54f9813a4cf2a7bc1150b3553d61578d26a9e70b3420a8378a9e3238ca77c83111450ed6379948682a305441da92eaa9db09b4a0e54e588ae22ba1dac151043a0ed4a7294eb9ab2185c64494e98cb61462a73c8ed286d53961148150a9c723b42bb86aca98b196c30b851991c64d0a0a8c3b502a2322428c821f1ab1421620294a28b8711948424519876a170c6ae81511912351421e88eb298a19648c68d5b114a349c955877d0eea354c32988eb0cb2228c40c889503a220c49659191105e34c469e8d571aaa10dc338857f107e047c4598a4b1256270c4c081e10a32167a2e1c3b502a232246a2843d08d6170c6ac88df0922085c2028c1e8b870ed40a8837b843e32220a8c3b51a8a199c1da94e1183e08946ac88f1286e0dec6ae88f1231a4aac693843d29c2307c6ad93430efa1774965860b0c0234f46aa81511aae19c42bf883f1166273c2e152f1944a1f3c31192f1144d538647294df887a52bca3954cb8cb2112c33d88d108e2229445e88bf0eca532aa6ec44b2989536e3be88b0a9b3099c1e043b584220ed298cc65b2631535e4ba83a8876b0ed410594d718b925ce4b988aea9af5334a6ac61729a7238ca3354d18cb64d0aa67c67b11a21aa2a66c2131c8d07060e086a8a98b1964a6254cb8e2a0532a63c5850225531647393b6a97f23aca3951d188d619ec248886911790dee21e91d103aa40bc32d837b25e952e632d93e8a8df11ac21e88d3295e124a1dac43d28de0ed4a5188e5295e464e1099192a95f4cf433382df1149528e4728494a7fb07349fe82a8a94309041c743b5880a0ed28c6c43d06764632a46c5810ba551fe1a4947591de51ce2028494a8df0ed4a36c8f10c2e519e32c9342a8b719648c8545782760e42a29c77d144951362c58d3ea88712540e09342a85b196ca0dc8f127d3185c9a1c6790d510ed621e820b27d208141098c0918da4d0c817437b887a11ac33d88df05a222f4248881302120dec1da8368a7d3082c9f49411842631b29f4c20b11e212542018c2ea5db)) (q (ReplayFast.packedGroup 6 0x8bc01486c104a655240ea842503ae2b3454c92fd040e2c8a37bc125083e10ac17481d9084a18dc0ed89112a9e4db45939551062e08c401495530a3e1ffc76a87af16661bdc76787f311491ffe0ea87feaaa74db40ea8a99014a3b4aaa8cb1d2893190c31e8556a6db4db4a248ed2aa9f190c31b853ea6db0afc1618f14963b076c0eb80d69223107c21582e90c8618dc79d89111d7d049620f842b05d2190c31b81251e763afc29e89118a7e3c2c1638b270a423cb229ecebf1e76107c21582e90c8607640ea863703b608bc014853f1e5a148459480a31565049620f842b05d2190c2128637024a244429e83152a9e552429f8b1d1d7a3adc7628ec700ae4db426684cf1d9e0a647474b1d8586554458e554f884a107c21582e9024a14f418a89110c8618dcaa782c3163a14fcaa8cb270a423c741788ee0aa9f3af475b8ebb05e20b0458e554983b2076caa4453d9222107c21582e90c8618dc2a4853d0a92553c1619550aa9f152476487c12a9e3aec16095518a3e2c9aaa7c54903b2076c0eb822f0052147c5e1954d8f2e035aaa4c24f045e1b040144b2783b2076c5938b290051147eaa4851f0a363b12aa4cec90a423d62488c41f08560ba409281d903b624440148f65083e10ac1748f27045e3c5476982bf0c8618dc70e853f126e2c9c985851d1ef23dd4386805f2a91244620f842b05d204947938ed30c8618dc29f8f651eea00d4386805f12223c5415f86ed16524ee428e89371ef24c2caa4c5cd0a923b9a488c6c1049e24447c482992a9124467938f7500be1c347b284cd122226a4260491180be1c340ed81d71296465412d8ee705de035a092c64303b218dc0ed823100521b0429f81251da6244478a824f2a970a04aa4c0ef1d5924460ea82bf1221049631b86430a7e09fc16086e7165255247628ec70076552c76787bb0dfe133409289f4aa9718dc321853f05822ca4aa48ec50a363b2420f87dd16661efcaa58edaaa930b0420f86370066148428f8f592a923d8c3ee8b330f7e3db4aa5c877114d55261608f550dce1eec37f954793ea549649c8a050e4109fe36081d504fe0b0c488cb290fff029454c427f83b207547628ec71d761b94127827f05020a0c7618e8f1d9e00c427380530f761bfc3918a0514164d3c488947900e616340c581a3028a3ae237bc41f08560ba4769871d1d7e3b543ff86f729373b5476986dd1d7e3af47628ec700be13345244b1d83b2076c5908b1d00511bde37d86dd0f5207640ed823100523b1476384cd0e46280c9de86f72a4a51261608eba8def076c0ec8ec50df608c412680290d823b1c12784cd0502526c747424d9d8a00ac02080471d1e3ae427394490e46165c5058ed712221bdcaa381a31d8609fc126554780e6014c76355259d8e13342ba8b24a8e30abc44a82cd143e253c97f895b11660e8c17f53a18cbe111c9d0471f8b6a1c7ca38438584525492126c3850499551625285d2aa871bcc2d3554191c211343339523114a2094a99474f8e9e1912a9fc23304620c52a9ed33d008633c2a9dc17702f600a2a9cc38b275d54de15a831aaa6b128c29c55338ece1d8436c482b905620dc36c553188de1a0c0be9398aa5f19ac3368e62aa5b11bc0b581f8aa571a0c0b681fa8e571a0c0b69398881b113497a933d03d6010c0938b8d172239340568028859f1cac27e42cb859e103416555298bfe39aa9c4c67f2712155aa93c66d0cde3542a92c21f0426321a552c21f1549401e9309007099e4a32a43c7d7290d533627084df20354bae9358ff509da49f20f0c66111c620bca91415182a25334975415182a20784a66820b18b9548e22688a2aa4315fc2f1859ca99b05440f094d504225332a84c6672a1133c63338cf0aa3f2144238951d8d0a22f2a80c1cd10da0f1aa79c133072539d621883231ce9539e333844d11c2228a4dec667089a238445245a18c9626f42d053af8dee094a98cc6672635464e1f7826705450c76427868111790c6618e84230631444e09a91129abb11146ae4e77909e50ca73ac2af059939ce3b485389c0709841e347958f2a380a735c1350b5138ee47188a49c3f05c40e64e0388ea22fa6f1ca4d115d34c632c867b11a21aaa678c44d25e92586226933d0a6a4e3a4afc65929cd070646d943682a305440f0896112be378c0e08d31087e33c26f2c659286d07060e081e112be3794678c20519e137960a881e112c2257c6f18d3191e634c20e0c15103c225844af8de30382196c97a8127026240bc2028617297e23c4a7991910d5a391423383510af202ec00b8087031207326f1c1c1042636b20e0c40103822b7c6f241c18802070456f8de3042639ca6f1c4011bc60d2c9d74de39c4210ec102931919e107066f188f11bc610d420081d3092a0c841a5833f1c06081422f82af19e210fc32d902f0382391404e8e771c7622541ac8a1f0eaa53d2700c40115bd378e1098de2822716240894de388022b7c739495f92c207840a89501232610fc1098de3066639ac33392f50266387c21a951d0802291c9808e011cea117c15780c50efa0c044ae895f13a6293ca8693410eaa230ca7a551d8f521014472934d2a371254a8cc46706a14d3620291d191ca1242523c467148d39ae04e80a7269a39aa46fc8df088219648e888a2aa2f11044758e44aa2b0314a86830112b6) (q (ReplayFast.packedGroup 6 0x1bf6502934f0dfa09ea2dccef91e7209ec01f894d0dfa3cb47758f411336138c2c981910b7223fa37ec03f1e5a264c77544fb8dc23cb214bc6fd0e4903d607a80d91e723cb475f8f2f1e6e133413d81d709ee054207acf3301ea3afa06ccebf01fa190c0ec863703b6036459380291e5a3cbc14b8f330a7614742648bab12fa3cdc27d8b4492fb3cb431b86410bba25f444b8f3f0b4e16445da497d8bba3ccc31e86371e8a1a943478bbe852f3afc0ed81d901b22c9c0148f2d006a3cbc3678a2101fa1bbc215841f0fd2283c79b84cb052e0b8c78587770dda145425a8995133e4ef44898b471d3640c44be8f4110e63caa5a3c1d709f205424bec053168d0a5e7978f2d1e6e00d414b84f904f51ae679b8f2f1e5a18f431b864110fe21cc79f85a71e8217442c885b517950a5e265873f12fa0a5c14c8f191e563a6c02f86b9168f06bc0394b27883e18dc59386f91e6d2c9e06c82311e3208bc785841f03b20754212863708522c9c451887f10ca20bc4188f2b07863d040a5839f1dd60dc45a94b279e5a17741178f0b083e18dc214864110ee221479f85a71e560e3c2c8837316b528860ec81db29651ae6272890f121a4d3c9de947d20623cfc4328f4081b33cb401580fd0dde190c215841f0c6e036479b86b90fa61d243878a211d36010401f82e31e163bac3bb86ed0b26145429d84b909f2267c39f89050542248479546b98d722a6e74d8a2181da3afa35cc0d91e6e3cb407e86ef1d7e10ac20f86370c82010401f82e31dd616a42c986b90fd213e45108713292d288679e842b03aa109478c8317163a3b7c17d8dc7014632fa35ccf2d01b23cdc01f8eeb0b26190431b85a91d7e3ccc9dd851d153636c206ccebf0856109435c870f0e260c5c06c8e9b007e2c9a35ccf2d093600ac009801501fa1bbc75f842b083e10a43208b47007e011c74d82e31e1608ac3768a211e7a30f40788f330fd221f439f887111124f3479f8f411e561d0440487030386241435c4c3d89ea03c47994a218dde190c31b87d30e9228843bb84f50a752d1e07e8ebf164e288427a84fb1e662d160788e9a964f3cf47758f2d083e18f421286370852190443e888310e2222479f85af1e8a22fc7a08f2b0722165c45583751c492a6e215842503b6075c147831701ae037c76f4a218026005437784290c821f4c3a493cd0e7d283e20f86370df321f444188a2824b252c4d484c481b3076c0eb80d901ae3b7a07ec0fd024a3cb2126c7ab0e41049607e8ebf1e76049412682c71e16010413d424d8c6e190c29f80fd1d7e3cec2908125083e10ac174824d04f703b474d424d83aa32ac01f81df1dd503f6092802b083e10ac17486430c6e03f4769853f1eca09347568041007e4db478a8ef30df203dc7bc84f909ee3e247c2859304f51be67ba803f0082037477386f91ef214742648de08df310ac0ea8425163a152418b86f9195202946f046f99de63c5420f8429099613347c28f89072e0a3c7a5838d06e235da28fc1d702a1093607e80ef1da503f620f842b05d2049412680fd01e600ac32186371d1e010401f853f1d8a4db475d8a0f1d9e1be4510851f10fa3ae476286370c823b342d485931bcd288675c8ec50c6e190427c87dd1d8e21dc43e8edb1d9a16a43df84cb0b2639ba37cceb91d763b1420f86370852190476b83950b5e1be2507c6e50f7627d449c8a051d8e133437f872281fb03bc12680fd01c63ada07ec0fd0a923b22488c47f1af11cee50a894109691be62cb83771ba50936126812500561cec37c891105821b9c9dc893714323d9c17787430f5e1e0c3828f548df3107c21582e905de190c31b853f0df228843a187af15363a3c4ff8a0f143252a47504a9b80822a660798eba94433abc0208f168df31b9401581d505824ee449b893b127e2864509894114423b547578521007e32ac6be86f9097128863a187af0f0627fc3828ec692cb24e44b249119d3e0104786473b849a0bbc0778ed50e761d0c3d78ec70e0a014c3c184c10fff26a4510473b9d8a133c763424d883e10ac1748125049a1cec9b687ff03aa075c58e8eb705ea32841028d168fff18dc32181250a7e107c21582e9049a1cec9b681db03ae1ffc11e893b142627fc06e80d71dc11ffe0ed81d71e1a14846e282f501ae3b7239dd36d1e2e1ffc76a86430c6e14fc39d8f668fff1b9c76a823d127e25043ff46f783aa1bda3ffced50056190c0ea86370a7e3d9c2908cab097203bc757803f0df301ec77a811b18790936092841f08560ba432181d50c6e011c29f824d1ece3b5477a852105861bde0ef8caa8a7b1c4c13b424d8c6e190c29f81250082107c21582e90e861ebc37b87ff1d8a3a3c372853d1d7a09dc37c8713049a3b3a3ffc2c30ffe1cee2908d7c8def011c020802b048a1bdc39d87ff81de3a7a39dc2c303aa148437289ff1b8a32ac6e88a1505e6250425a84b9023e3ba4749828309ce3bc237bc7af0e8601047628e8f0dca14f475e82831d9e1bec126453d85e61c1c028827f92fe096a092c41f08560ba432181d9084a18dc0ed81250dee08bc11b95490a7a00a429f87ff12220b0c13f8ed51d8a3b1c75e949b062e1ebc1798ecf169a0a6439d8e8f099e2d12488c6370c8614fc21581d5084a3b4c7c5954b062e3c9c1798b4701522a6a3ffc41f08560ba437b81db03b2) (ReplayFast.packedGroup 6 0x19040ed825f1d5a13dc7c28f7506123e342d38591071603d403b81b100523c14aa28a388717037c7bc80f104be3ab427b8f851eca3dd437f838a861303c406f8f7904be3ab47ba86ff09ee3e147b2830907175274779430983b2075436f838b0102050a12fc0ed04bd0b669de8a9284bf03c406f8f7903aa076c769856d017103c67b281d702a203c437b8eac83431bc43fb82930e7d03c6078800d0c8610ac20f863d00c201940318ee71eea13342658f891f0a0b6414c86f104ba0684174825f0aad06860d080e71e750b6678281f31e4e10ac20f81d5084a10a40ed81d701b63b4c1cb80b71e960f04172839d053e342a07ec1db03ae035c177830909824d9c79340f19eea03c47c481d702a213347b240f181fa0b6475680f101f50b667b281d705b23dd2549c4cf09811bde2678f7481fb3dd40eb815101be3de407e87f70dee3ab4078954f011a15ec7b2861709963e1237bc4cf1ec90b66267815081f700f404340f18856107c0ea81db05320a7c01982e5007a02da072cf8d10ca3e3a06fc5590c6e190c29c80f11dce037c76993e7007a039475640f18ab203c479d82d900c203ec75642d98c8618f40ed81d70dee035a078c0f101be3b4c2ac842b083e0c84172864303aa18dc29c80bc834301140ea81db05b202da078c0df1da601142ac86370c8614e49f340df81be03c475640df81be3b9c2ac8643013a18f403081a101fa1bde186854c8343076c0eb806101ad064642785d080ff00cc03f8ebf01da036c74d80611dbd01fe07c80f301ce3a3c0308eb6806706440d080330102107c0ea842503ae01fc24693ea80ff064401981a1010207540eb93eb08060682019c03301e600cc0eb815100fe2c74565407f83220684215842500fe1bdc18b407f832201fc0d0842b084a152418a86f7851e1bda4c9c1d503ae4faa37bcec5164e3b3a2a9c6f70aa613342718f708def3d547b184d71ebd154e37b8f72834301fc019842b083e10940d0822f04620b8c5838553057e264c58e8549062d264e1188ebd084a54fc75b82f11615154e0ea8a93045e028c75d41a1832200cc4c98041153206444c9841f085601041718a9b007e00cc0d082bf1d71068620f842b0322264c02082e3007e154c03f803303aa075c54a8ec5034201f40a88b27899a3b1a565c0e71d6d068676286370c82023427b85a91d9a06842c98c30953707540eb8d07040a325254ac2bf1535264e0ec81db132600a251cc5b71795264e0eb8acb03aa081454a46f789963e022a9c553164e3b3a2a9c07f032203f4321842b0c7a109437787e909f21cfc3878713062e2c742ab41df91ca124a03fc19103be09ec03f85531eee0a3c4c9455383be01fc764827b0066154c51c8b468aa706440ef823100fe3d643708ec901fa09ec3a486430c6e14ec019842b03b2107c0ed828b05020b8c2a98001079224e450286f700521b047b78777099a1bfc3d494408def00047a4841f03aa10a401f8eef071a1bdc1b880a5194501fe01980f700fd2d1626984df1ea9264e51c907c80ff00cc0ef827b00fe28e40758eb680ff06440ef8ec50066075c147828b05023b3c7618ebb09be264c03f8150932700ec37084df03b2075476386ff123e28149a7893928f208fc9d6858d06d6052c75c45539d920afc00041df885610940ed81d70aa6077c18b80d683bf00cc5a281df16a6264c321863d0c6e19047638f0f1ee6040c49f894122163d522a9cb45006603dc215841f03be0b8c5a2803301fa190c31e86371d7a3adc2a9853b1d8a30f44ef91691d9d32a646688a2987b190c31b853b1d8a277c26f8ece96a7107c21581df05c62d1401980fd01ee2d4a5adc4c91ec5264e07e841f0856077c171899296a73af49dd8ec50e1a132499d8ed513be3b3c3e3902083bf190c31e854f168a076c0ec86430c6e14ec1178191008200a40ef803301ee3b1475e84c916a52a0e5418ac104062be25a9c70d00be076c0eb80d705de4fd20efc191083e075421281d71d8e3d5428e8ab315ce077c10182071dda29d45c581bd09192d1e06e8ee2968b3b24593c0f300652a6e0ef8c94949313340a84993a776277a4bec82511452536412881691ff1bbc21486410e921b6443f8873102d1c9639284d9099e3d7a392cf5509ca3dc237ec0472a7116e643388a28a3f3a842668e9e852f0c4c7844191832203e4019427b8c8618f42a64191806603cc747417f80be292207ac1d903aa011c0a240d98e924f3a019cebf04f6036479c80f502fe3afc215841f129a0644117823105c63c2c78c82a500661b8c38086fd0e4a2c1c50280a9269e12d4796419182fe0a5c20f8425091a064214bc0d91e7203d44a6851e832307540eb93eb03b207540ed807d010200a454a821d162105fe07a80d91e723afc0ec81d503b6075c0bf8191129a16e477c829702a22a6c0de80811dd6077c37e8029157616dc79746fd83aa2a4a14bcebf02fe03d42dc85dd0c7a19042e9419182fe03d406c8f391d7e23fc78c81911e82253427d86fd052d16e60db827a8323101c1dc417f81ea07640eb8191030205fc1dd86410bba50e20c8c0f51df216e42ee81d90c6e19040ed8f2d12fa3bac2d48593032229ec53b802892fb07640ea86370c8205149e481428b7303d406c8f391d7e16e478c88ff91fe25362718f2c91ff1c0427d8ebf0e4a))))) (q (q (q (ReplayFast.packedGroup 6 0x28dc0d28a3883ef03c401986f7000e1c0c06f84c727ce12d40ed81d5016e0aec28a825f034724340d288fe81e3037c26386f70142001c31e864100ca018403185d300fe068c38180f103ed037e03f86f70142001c31e864104be1c0c06f8a2100ca018403185d303ee03c42a9870f289103c60ed81d5016e0aec9f38515000e1c0c25a81a50625037e00386f704be03c406f827a851b101c152427ba7ce001c0ed81d5016e0aec28a87030142154c25a82971e263d8c0d2c6ed0771037e37b800704be037a078c6f7000e097c078828d04f503c605080070dee097c420870327ce076c0ea80b70ee61cfc150910f03b2107c31e84250c6e10a432081d7010a062c0788029034a21dc43585a7071e17441e1814b031207220d2c41f084a123c18440f18142107c31e84250c6e0694352848f01e1069600381d510821c0c05081d9083e18f42128637085219040eb887710d6169c1c785d10786052c0c4907d28160bbc48784fb034a3bfc77e8ef71e0e3c0c77d84cb28c5069625b81a489f72dc42b48b7a896f0e741d28f4c834b3c7c7918f1d1e363ca477484d10bb103c616c81a48143014c0eb80a101e2147c07880a103ae12dc0a88b451ede13347ac44b78dee13ea078ca0f00a6001c75586f70346283c05081d701e20542050ca0f0c8618f4263899d09ee1bdc0508f391ee612dc792854f01eb190c31e80f50a9912de39181db03ae017c9bc8ee5096e035a391c06500c23c949bc8ee48def003401e803281431c8c00381d503b61bdc05047238142131c321863d096a4ed414b43139eaa3c749bc8ee0852f07540ed80b90a2a02dc15d86430c7a18dc32081d706261b841dc8f0f00021bfc48f8a0311fe502c71c82970a990c4e321863d03ae3d547ac8f0d0dfe1f1c37187231406243471c940b1e3a0c4c2a64a399eaa1c4c78e4a378c8618f431b86411e1e3c24389c05f0e250ee601d83b8896b3c2c796803b096927ae02f8a44933b283c0298ea11d56140437f805300fe131c74f86e1000e14d40ea825f017a011415d8e9726de225a490c47f1745243e79080011efa3d247808f6f1ef61c249d4490d9eb203ac77048ff800203ac76e489780761bb49dc484183aa076c05b876d017113ee27d807e8e0707540ed86f785c202da260c283072d03d60ed81d7062601a406b405380a601fc00381d503b603d405c442b803a4f6a146c01b003a1bbc21584250e921f4c38786d90e7e13043d3828d0a92098c18a44c18c7a10942148641108e22f443b8816851b190c31e828d0f4d12d600381d503b602e405b851505760b8478586ed077312d49a393b8851b034c2a741a384be01fa029c0f91e5a014c2678f2e80a703e4797800d0066010c07c8eeb008a3c2c796802b000e130402981a31e560a3478c83b90e1e1bdc25bc2ef0e250ee678c8f3d0e06291476f428d851a22141dc84b6834716940d19447127d1d06110821517f51c7e1048c068e271c349fa47038856109418b8b1c8def004c00a86ef083e18dc3a487d30db21bdc3d345a58dda2482260c4c10b4a136c2738f548b4b13047b184cf1ee5130626080f91e7113ee12f8006898301fc07c8f2f00a61c0c00381d503b6130405c825f016e145479982bb05c23cb49d98f0b133e24144fa44c18dfe07540228f0b09823cb427d86ff0b49130605e82bb13ea4efc260470380623cb237bc6f70c7a10942148641102e225c45e46f7829a1ae63a488b50faa1e9a1cbc045072d12de212863d0d7222fc7a28f3d096e3be4115871304621bbc21486411e8221fc38188ab1e5e176c79f8817093a16f440486eb0ded1ae6389823111fe222435c46f790822f9c3a086d8805b011c016451f8a3e054227ac2df0a6a02f2078c0f11eed0e5e37a82e1049d0e2e1c58207042a2b021c5caa904122e72184c1d503ae0c221c1cadd1522088457c430985b62b7410e8a9085b708141088aa885b307540eb838484bf14d49f341a583aa075c07ecabd040a2bd207ac775016d03c65ad8f7281cb1fac377877681bf190c31e93b48143190c31e93b5006500b616d8d52800f03c406f8f79000e3ab47ba84f91f123d940168f150dda131c51b80f101be3de40038ead1eea13e47c484f71f0a3d940168f150dda00ec26381d903aa51e42fc858d1de600fc0a5836b0141001e7ba80531eca00b478a803b01e2131c0ea81d7000e3e14072807313d6184c07840e581e2037c7bc80071f0a13d47c48f750dfe014c07a8f64800f3dd40298f65005a3c5401d80f1098e001c782819900e603c403785dd0a063dd47b284c7121e24349a793bd28fa40c4072400781e201bc2ee850301c23b9c03381a51eea014c07884c7000e3c9c38680fc834b00b407880df1ef210ac20f81d505ca00cc2b680bc81eb0b64486402d805a0104756804501da3b4a016cf6501e2131c06f8f7904be3e2427c84f51d5a3e147ba803100a600b407a83830dbe3d2c14181af00e6267479340f581e2131c12f8f8901be3de427a8f851eea13e47568053005a3bcc0d28f650b26219438f8008805b037c7bc80f104be3e2427c8ead1eea014c7b284f51f0a131c7c6947d133e244c07a802d1de503d607880df1ef213d47c28f7509f23ab42638f651f1a51f44cf89130c8218dc2d38053006203d40c5807284bf08bc7b280f101be3de40ec863d0c6e) (ReplayFast.packedGroup 6 0x1a1c9928eda9ec7029c3ab8c3d8c9e3cba54cc9a7088a075433294c9121a291461e8a9882fb11bc0be4d5788e2355a76ec6871db93bde2378ef6960f0d7c5834c4d989a3d8c6fd4f65906223fa6bec11519e126261c786f51af91d3615282ab00ca4d8a316c74d085914a61668a1f12ae18b44c485289eb3198c7ac4f6386520c946ed4f598ed2229a75ec735054d0e8e230895b074525c609b8ebc874f116497f8971074e058246ec46b11b93d3630c873711253d2e47484909e9311847a2c77d06013d0623493029e7f11642308e429e7b1a1c9874f3b88d24cda46ec8dd1d753a3e05582df1d1e00a279cc68926493cde1c38cf09e670ac419c82e49e5f159419684610efa4bc20b4c16922e13cb627d80c10d121c547624f2ba42e123a794c015004e0512793c46909213c96680877d19813c8e31d8f218156026a78fce9522e1209e39488908b0f161c42488271b2d3c362868f0c9e3b18242eb4f1b899a3fda78cc4a724bd3c5e9cc806726053c56221813d015e079a789d2ff0ded07f60eb81fd03f13c3e28685569e1b19fc2a64f0b807a021218dc67f06353c2600780d69e0f1a1414b81f7117d3b5634393991daa4c0a125c443049604f41c64f0586be21441e14f038e7a0a9a780c06303093bfe23584909dfb00440c24efb80ca524277cc34509293bde0bc94d89deb214427d4ef38b2248a23e8c7550fa13bc63388a389ddf178c990417d90ae05f41e24eed829e4e62774cee903093bae61983d31b3528fe3448477147d3ba61b0810707193b9e41894e69dcb189c4574eab8abe3aaa771c4471dc3238475b4edf886610c46584edd88420d8476dce95260522b63b588e109690e9e1d388ac9daf1c544304eb38c323aca76ac1631d293b4e3aa82cc9d9f3a5436087769d9b1e8c06785509d93159473d4ec7856e520218dc31b0ba539be21680f50ea239ba762d32502993b0e3318cf49d7f09141c64ebd848a0e4a75dc79308293ae609b838c9d6f1da49c74eb580c2019c0e341bb83764e62759c73d11253ac60b885d69d5f157c25385268a7f18cc31f853e9d5b08d468b420182da0802755c4a71d47262429343a387460bfa74ec16929853a6e03080869a1702d46854e998bc24c82400c8010ff61ce41a64e9782c6531a74ac0d12849105634288be874f105417b83a6819f034ca2a40c9819e0322749c24b026e0e4a748d1c3228e0e7491d4e8f854a01941554e71a8160034a034e6f81960ae2035c06b04ed39ae344930e9c4b04b409e80289bcf197429c4de1aa764e626d5c185273128fe51f80691b55097639e825c9ba718142eb4dd186520cd47044dc7884e10741c740c9819200a26e2d399265206126d8c6191125365e1b188169afb0e3c1c88047049d354e5f48bed0db1345e1b080289a1719940f7485b90be216a61ec12d00510c6e31f854c862f0c5c61e831a98d74cc4840842c989b0ca41978dca987b01a4a484c3183da4bd4021940697f723541dc4b7b894615325b8c01f03092d6e502893904752d4e986823a968f0cd41978dec968b1a2423b88c08f431e8436c485b90b61b62391c6610e452c9e46a9356963b183c7354b0b889202d41744b0788de10b24d3c445134d2b2e13783c295370b9c17582b106a91e3e42588550db11e263c4878f0db12a6622292f48f171e2c3c886d8952b118463545a38c7e168a28fc8c70a3d2a4e02d9176948b003c98a4a3988c2536a2ecc66b0bb128de220934c944301d48c94a0f8b0254a2505c44b295d17e622194a0847300dc11c409f8076027a01cc0390bf1280608694948b9b015c2e6450b893e142a37bc45d0ded12d622384b4852f1a1414b46b98e2a1ae24fbc05f189927a6220930093571394a3e49a78cc2468a4cec659299d247e2349386921f1ebc38282f50e861e0a486c1d513d10dfe21f81ea84031a1c10040eb8dea03aa050c37f014123fe333952290830a646cb47c783aa1134453876f0ec619142c386d88ee711a4395472783da54f405d4723a5ea07b4049935e8e2704fc0f7413b827620e41c8470384c2507237bc671229d1a9633d9430840311cc06a82008d1f21441e243a3a5fe22c4456862707460582321c8e926a117662ef93208a3f115c3be832b144913ee3448477117912de0b5846f078112d641888a088531104234934c87731e4c060431388864a041c742978f3e213445c427b909e22e212fc775271d07de3cc86d883471ce43fe4117909a526207ac47728b903c603294c081d70114170825281bf010c0f1948b0e4d0286084880e80ff1974286809080a7018c08381b10309012e2b6942e800f014c06f80f11d463a6c00380eb1d21001e03f800701ea003412f805301be03d475080a11d4e019c74a85b700d23a64386863d0c82174c0258e9b000e18dc75184d12676045c4fb8eaf135626a4759894314161c5462685f705de3a7435c88690d4a3ad4758868f140236ec738873d1d5503d6050805301be3a9c03f81d728160bbc0788ea301ea3a6475084d10e2503d607a80f18142014c06f8ea700fe001c0ea853504be02f40158043008a3a8474f82bb1d263a5c26589a681bf1bdc00381d503b6037c26380f10066097c9f380b70e06145415d84b503ee03d40d141f78dee076c0ea80f1006602dc15d800727ce145438180df098e075c0fb940b05de)) (q (ReplayFast.packedGroup 6 0x10d41ac88950efa0abca869367129e254c31392ff12b625b445982ff073e0de2613cdd71bee383c6a0877d055e10d4a8a430591fe11047228cf1014207542348f270bf655ec21681b3060a07e2123c0992786309c3d0934d08823dbc9978e452ada117444a95670efa0cb415793672ad60fdca2f849508420d447b7932f1da220c4451838f1d66198c12381510af63cdc05e87770ad21d248335367855e0d6421a805d01b6287a9a6c1d103a6323a768cf6f271e12d479b80bd2ad63b44abb532f8eaa4d343ab938f040a357a7b7ccb1040a347a613c441013211a424884930802554a04cd3c3265e026461395510806557a613c09908821abc2348493068a556204cd3c301320ccc7b794050c5a555a04cd3c308824d9c04c846709260cfc9ac955e81334cf404e8cf1022a54243aa88ff10324cbc04c8441112a55ecaae94052ac21184613955b08ca0fa41a88492aaf717eca9cc62d06a14d9e357935908821abc234849327864d9c997c441112a12542488321089e11a423284672aba1abcaad88ff2a12282c678933d10321d54a028115013a309c4189560984f0abc1ac8435143e54340e98953184e25b499753c388822254a9c8e451c82117420293c2aaf3197c2d353c388823914720849509220c842348467278635bc704950914164cf498c81d30eaa37b404e8e2b055e55de21a8359143d54e6a008c79042e34043168dbea6431994098953882cb05949905575aaea08741088c8eaaeb339c1028d4c9323264437b5573a6b255c66fd8223188d55be728822318e555b666d82051a8155ae69a8205199d55a664e82051a29559e6968205198155961578986aac7056494055619a6a082c627555f9866082c68a555d9a5a082c623555b9a82082c62c55599866085c64e4c4587ea3112aabcc3f042e32c2aaac17100c207326f0c6831bc1342e2248d0aaaa74d641a847138cc211240578712aaa3282c2fd554f88d2048aaa5c45d1ef55466a8c8490aa931e8c9fd43ed88ca0fb29fac44108ca4fd2aa2c44127dd54fe2178378aa7302c40f44dd5885e10c46ea5537aa7a0322517c7a3063108b61168a2f04b154a616f8352a60337d41e78df69dcb4c0471543a7a5fe225477283a6aa474cf4a9e8727280e54daa87cf8b1e1505a674a8169005153be22d84631c8553b6157843511f917ee21f85fa8edb1db458554db8696294aa6cc4f70b61531e075933c8e07101c226870321164ed43978891036a33c29fdc67f0aad4fe622680ad211600a4135c72f00ea09ac153532f87a20de28ebc00f003e0522747d5090eca18b45cc8b9d11fe1bcc226866703aa25f436c872f1d1e475c23982b1085a028497a4e8f880e4cf4678953d01d6049c74751d79cca399c6fd877d28062e74a8488ff0de61d945cc866712fa1b6422693ef1c2e38cc1ac825f1ca21594632932f27f2397c4298a0b23ae4feca61ccf12a7a05228ebc8810c0a475a316d50911fe11340ea84691e4e4cf4678849307d2028419f83450c5953061ac8528a967100c24854af8d0e07549988665121a14349948eda84bf112c12f54a1885e10cc667497d889625f2a4ec44b0859526e6e894031bf552660dc9398a92f101c39c82a8a92b23349f7548b8042006c06b43a987a20ea2a3ec43d068a4d7e23588d926bd505640a858906d14cbe9979414a8f30d9c1e1546399ce231c680545d9a9a30ec72f53f988ba3dec41f815527f151562999324a89311cc0eb842ca88f007c00880b8a3af15ec8eb54418806528a7bdc6711ef5201640285490ff950c641784968557090c03d82aaa84b08bc11882a4a83b182442b8890a80737441968e64a7eb23941f6c3ed091d4d4e2349352a7df197ca8753db91de4d7a9e7c03d01714ce62349338a79b0d14234843d27dd4f260aa9280a77f045c9d9c66327654c061e78e40a2ef0a9498082a89c0720bc8bb470387e2380c38153bb81820c340904e039c06106c9dac85521150dee233837aa7671dbc416889ea117198c9c788a30ec61dbc84553a987d2123a9bcc73d0af54c564179314a6df20bc44f4ef5919a3bd29b6c45308c2399a9b3c40306a14d7e201848ea69b1d543ab938f19e94d1e79f8df708ba382a99dc6110b4d4cde69a83cf1a814cbe1e883d51c654c861b28702a62b1844449400b8622002a4c3c4590efa19c44c3530180824eba97ec3331aa54a0622e883f27f21bda8e1c2b1265e0b9402291a38de209428c9c85702e63c728bbc611111945a63888860a29f0284216491b85d20b94022891aa28f008400980b8a21712942d35081888e53ba83ecddb0146339a818c4670686190a411c7791449207e22383f923a11ace41186b3103d1e862338a368f371e6c3d04efd9f163bf405d50218e96155a7c7c00d02893dde3d18f769f1b0e44023838e9f17005c00680ba9f13008c00a80b69d73091475c4839888e20e432f88a69f0b28643c14eeb9dd636827c0c67f26492d1e5a38ddb066639920bcc17929d93dde0678f769efb099418c4f7b907e22ca3d1c79d0f461b627bcc17902ea00a27bbc3192a6e09b40144f6f9afe0ccc6df4ca9888e20c46544f379ede32c40528de881333cdc47f400b8132002a796c66703aa5424796874901813dd641888cd11fd3dce331938f0ec63cb27b7c0a328053d9e2c486449d7f111409e8ebe9db7) (q (ReplayFast.packedGroup 6 0x55446b84175824633c4a9e88ff089a075404c8bef17e63a346f7833302ea31ec09381fd1cce08446b882731cce37bc98c8e2d086a33c447f86fd267a027408a95090eaa20647468e0b06a64db4157950d12a625544b682b704e2370215bc435081e3d1c7a1916706da105a138ce671bde4c64716843519e2049c47f86fd022a206499e953d17de2fcc240840727f20de4a0383592a5a390a0fec0991bde048c746833302ea31ec98c8e2d086a4cf404e8cf1022a54243aa88ff1032113472283051c8635c41ac81d329de37045238e0b055e54340628a1f129e254c312893112b625b40fa82fd073a0de20bac2230416399c6b8862d1b81048e04c8d03040a085c10e8d7118f610a47334099824608440ba81fd089a199ca84953d19e24cf40f58755024e027404c825f141602ac1388335118e47bc15b8af515f2358c6af8029094e193c0a88f2f00ee34b47e880cf01c2427215bc1d526b21a1c992816916922eec61e8bcc84e34cf40558cf1024e54f45f48bed02d235ba04cc1fd267a02740ba8cf1024e0454a84875511fe1bcc40c93192a7a199c0ea8123042202645a38271118e0adc9ac8d1f15ea2be469a840f266e0f2c68a42b7918e0274075875508ae22541a98f4322ce0adc68f8d2d1a6a10c4157840f06da287a15bc8c7013a1d54343930f264a0adc90c877d1b9637d4980840e856f1a1c3a487770f4e14d43658e95285d09c699e809d19e2049c08a8819263254f422681d517d22fb46b78ded04e23824139c30f08e654dc05081f9085a0ad474e42719c5610bc73a895312da1a1c9878e411dca4c8a0fec0992aea4d64091821d1a0207f404c94632aea05d47928cc1043a112c12f8cf50aca09c49878cdb066a2af4560827307fe20c47498edd0bf23272139c4572942333c1e78359090a262c4c792ff074e24247bd883b0f9e33fc3aa8609114a18cc2ea42718c6219a445287550a3d07f604c957526b2048c76f821d1962340419a809928c655d40ba88951e4a33041578687261e336c1d1898b27820f3c66793a1088e20c467d88a31ec63b0a0bac123044602649f9939118f223fca84933d066a231c3798755013a4d64343957102ea097cab785651e5e187428f417598f21df404e8755118e115c61f8353086254341579219129e1d244ad87771e8a14d4061942e824705d40fe9509267a0b5c0ea844b11fe33c413980a1085a026471980ab17322e74a9e8123024e00a43b286f31416199c4be86d9056e11cc1388307063251740b882fe86332e645ce80c3145d0c1e3bc80d306310ade04c817503fa542447f933d05ae07542258cf104e60284216812326320adc23c42ff90a63c72139c17503fa4cf4055809917322e74a9e8cf10246049c01495090eca23fc379866702de0fcc4be878f0db209cc1e3412381324fcc0ba81fd267a23fc5ce8b990156048c41882b79d1e3682091d53d08de3de409141fd813255d49ac80991cca05d49c8957519ce37eca01877d0896097c72880a51e7a38cc22e856527de39640fe82471c2e0ffc41884b511461d543198631056e3dec72f816d0c12174a15bca4b149e26dc48485270f9a129c38e8db11c8d091e21b8b2c83fb1174494892d25fe24647bd8e5f02da54ac30480c3020201bc6d08407039905d604c8e651bb622cc2268247267a02745a38cf1022a05d471982ff1b42049c0f588ff03fa37ec05086fd2a121bcca9e81d517322e74412840727f2501c3bb8f8b0d8a1d2c15b94830e9251246a689eb0e060c1caa48e5f031221840ac938293d72e645ce95491a9a38cc6eb8e5e8e0735347288e591c662e645ce95491cbe06244308159107e44dc88e907b094e27ac8a042ff813239945a38ddb116623fc226824719e2045499e809d02ea38cc0fe957327e507f622e881905fe20c470b417591664cf404e8cf1013239946ed844d048e54f40ba9319024e385c21a81fd08da542447f86f317322e7441283cb06ae3dda1e5c46d2a1223fc379870304c2501c3bb82b70e920c7a187ccf1024e54dca9641fd9bb62d1c7328dfb26da0abca868f3d129e35344ad80c51e8905d6459809917322e749f9846f267a23fc333844d03aa4fbc41894c3003e00640ba83650e4e07f40fc842d276a0c3c1e548b3813255d49ac88b2965b194485f48b38132376c673843903a241f4aba9391168e39946fd936d1e7a38cc459824708321cac72f84472aca385a459c2af0efa51c4a868671129e397c4ad952b01863d12123c7550eae4e3c72840998132091c45994df16592d2e2008ef8965b101424a83452ad122ce2148098848f02643d08099080a4f0c22080991c8a091c98c95090eaa4cf404e8305268e12541908c2706a233c409381152a7a23fc9d786f31032199c459877d165a0bfc69a8b6516c203149fc8c3b0e4e501c3bb8e27012e1d249fd4b2d8efa33c4093953d263223fc9d795090de64cf43338b31165a347c9fc80c50e4e501c3bb8c3b012e1d249fd8dea9167091c47f88252786110404c8e45263254243aa933d013a0c149a384950642309c1a88cf1024e54f49d786f30cce34b45a58b4927f21c9c7028f8b280e1ddc04b85650d8a1d246fb88b327f6381c0c48861107e4eaa6fbd3fb1a5a381c6ebc18910c220fc0ac9150916734b43d888ab27f6381c0c4886102b245149bc914c85ff) (ReplayFast.packedGroup 6 0x42de2679178a13b18fc31a85a6a12f087c64850939e4e125421e8350a1231244965846b10c139b62b385631cd93dee7bd92eea0fb39bc07d448f887637dc247507b928212e27e8c001259e0dcc91d4fcd8b2252da7c7c0191f1d3cae21e8f2a9ef74b842c892829eef10ec6fb84909ee74f543594f6fa312132c8bf4f4788822282506d19f222a28326f0c4691bc13d1647188fe9e8723ac4514f37801e003403e840e9e5b185ca0b4f2586b24f22784c44125f515ce2b986a687cb0d7c1f294568b870d1421e85c29e0b2394a7a4eff90623812242c3310909105e46684169df311044748eb69dcb4d641c24edf879e1212768c8e52a8922ee23a88ba9d8f1da441ac8e10b511cb6306872d09f91dbe470825e8a7b1dbc41a88a680d301a429e4e439c86139c26d91e09d670f9c7824b1d880e3aca522c66116391ac60ea8a4482eb112c0ba445b88b61ac20b2c3ef02c925c61fd89709d2f10fc793412b82563a5a3cec79d1d8d1f1e33387c6881b199c2064ead888a38947568394957b2af4548821b14c12af6104820f14b9215e42b85d0945f28bc84890b705e6425a517cabd145e469a767c17329753af63458ebc9d8b34ec37b8d509d8717942f58bca811708c4045436182520d8275ec38b15ba08845484e938cda19bc3358d6c9d1f04540e24e8d8cfe174a496c639125939be00b800d016d39367e984cd1fa9390e8f384cf23e9382e6798d179fd6345c8064e099f9a3f142668fc69c0b111c4534df7884210641c74def803e004405d45af906616ba6c1c22f1b051f3611487cc9baf199c4534ced88764f72588c5630ace33b2583c1d7160d2c365888329161936c671292f499e733cc93684cf252d360e11982e49aeb33cc7f58d17899a3fe2679c4db09ce494264dc64b0c92393263fc67f03110d862c48360988b31146538329194131161978325197530f63338c30984f089410f8bfc92e71b840bf43ab88ba25cc1d54bed97da31842f38e5697db17b42ef8c6297d31934325864919e52ed63258649176914e610f821318fd130e331853886c30d842614bcd8452087c66f47418452087c64d471f8e821c7c3a08c1d0436321a3a0c2270e811c7e107871e96e347141ce914896cb087c66a4b47826e04a474a4b2d8ac63382560c3251bf1246648c8ac095f34cc468b842c9583360c1928d78957b0bd417891c8945f0bec9064a0f8452084c68649eba34e0e74890496da3b246ac179924092a31a2c9f9492d8c7e155a48cc32f065235d2459c66b0b7d20a600b8b7090270abc29447cd844a29b2381c7030d0a112c0ba8297022e1b6445e897d104a108431988168e071d9461646b18ce605640fa4625aa1a254451c45f98cbe1a14616889f114a20a420c879f117d16a632f936e882f0a5c34284170ec630b2215c45708aa35c220bd08b277e106445e43b591fe0ed4a84440f8c224d740e743ad88ca28da121c2430bf50c4620189e8813307dc04c831107590fd61ac94ec8797084469a43ad9b420c561088d1481eb10b41d683148133026423580f5087e07549988685117a4e5c3cc879f03aa0f2a0fbc1f7064203d404c9357293610fc35843e9887e4ea21e5c6671d890ef63308a0e876310fc77f437987d20fd41b441fda91607f436c431980c23c2404241f781324d5c04c80f506320ec418893f3080e3dd433388ff2a1220b4412933d077a03ac34282971aae1d3404c80f503aa0c441e583190e5e103c1bc868503ed103e07a81d50132424c84d868511724c943cc80d90db2423c1cf8b768797522c342829703ef22e499281f6877b2144426886910ca531c3a643bb8e5e22421d8c43f26bd0c6604c935706310e9e086842c86f32bd40628b4886330c641a98a0b01e90db657c821117390c6607a8099087e11aca59431181320b4407a43059b3636441e78da085fb19842d442d188ee075422693311e590a8e057813103cd04361de810c848713ec21f8f2708ee1a249cc83bb1e2e048406081d5021a10b400582d103ce0c749bb40f585460bf41518307056e55d49c8809901ea11dc76a824309f6211c2038689261e0304090818708ee3b541828f06860f2af410e8b98860b01ec75e42b7958208745ce42a381ea0264235843d0922124c1a284052ab109c60db9398848b007c00c80d683fb10ac01180d682eb1dc4091c82d114103d607a82fd013203d4aba8175024203049c88689261e061c23b939902c613ec0eb8b4703fa111c25a82452662048c3a48ece83fb4e4420382b705fe07f413882990de221c41298047039d09c620391770552224c759807b11e907f620382a50546219403d81b1284e07f48ad90cf06ea45920fec27103f90bfe667821d1c2d09c61b9837121a907f68ed90d3206e0ddc0518cce82eb4eec1a9412383ae4cc47b940f58132110423580f50d5e27a4249840102e903d604c846b0882075c27d80c10d1227a40908493273203d400581fd085a3114086c10d04e103d607a812285fb368410e8c9c856f376c10e8cb0848b0fec122807b054509ce732821d1a0109c64098368849301ec12482a683fb4eec1a84175a6ae0d4207ac3b1077610b418880f482470ec41dd8e6e813302645f98bef024654f4678933d02ea02ac0fe8c7b024e09c4733821102d235c2138c123013205d40fe94df18f507f6111820b1cce)))) (q (q (ReplayFast.packedGroup 6 0x4b9423e921325c24b9c082807301ee0b041b98f2b091e35da082cf8710820bb415d91cf01f7017c1798923278e0cda07bc07305820dcc6bc83131b11027e04f927709924afa04fc4d1020901ce7b791a0806b037c388887110d600d4263925d25421374082803901f647f403080e7216100d606f8711098e1cfc432887110d6497495092b320be1ba426e8591006a041401c87e90fba47f495692b113fe148483d8a14809f0184042402d90e621ac0168fe5009e03e48ef404f90d621cc914887124862194926802d1fca26ac4cf891300620d5c04f912f0332013c039409f90d621cc914887124862194926802d1fca26ac4ca93bd06ae48d407b8289013d03de1df809f9e2246b2016c35710d6219443988712486327c914924d01be1c4404f91df005a48ec01cc4f902b500b614f86e901ee48d42db912f077e46b40cb89a3269e12c4a2880390a3600ec8729249005a45ca0cbcf11246903de91a80f70d2217ca07bc6e913b2275c9a793bd0962514407b851b0a3a00ec8d69249209213048b940f78e1a4f5a04fc86b10e60f6c91d809f01ee412204fc86b10e60f6c91d835710ca49349148871248600f404f9249072e45cc01d9451132a065c14786bc832f49341cb9173007651444ca81970d7b46b471c9234832f0efc8978691032e3f321cbc299072d027e435887307b648ec1ab8865249a48a437488712486327c3e0851b096226644cd8a1327a61af43ae86b710420dac04f91730532468a04fc86b10ca21cc4389243193e48a41ab809f0d7b0aec160884122e50f6e1ab887310ca21ac92692290dd2037c38884f907b61cfc3f487dd2492492c36d86bd20911b6e29080350e7627fa35ec03d1d3648d485090d10ffe243a1edc35710d6219443988712486327c914829922e6027c15d82c1057e4924824853511fe02f21abc87310d648a44389243099648d20adc29f02b50d3e91a84cb245106be91584cb243d037e3988735222a037c1ab886b02e9041693584cb2529037e39a810510d621c443288730db61ccc37886ef01be35ec0d783db12f624e435e834f1ede1c0c265803b246a070c9594703a4524a248f786b386e60b0411d434f8f7e36741a791eb22ba0dcc35946bd8d7a132c91891870f7a4aa235ed22523d245f493f8373066608ea1edc1af1af61bbc378887310ca21ac1ed85ef0d7a48948f4917d24fe11fc1b981ad07bd1af62659231230e365495445efa506132c95643db835e04146bd80df0e6a1bc436d887310ca1c4443585ef1ede0f6c26592351b2a4aca1edd25d24524a248f78373058208ec49b930b035a0f7c1ed832b073227dc77d91b48bdf06bc0828d7b01be1cd437786f10e661b6c439886510e221ac3df8d9d069e45748f583730d6617bc49e46b3a2ba08f411d9039057636ba1a7c4cb22be36548fc430ba19e47fa0d7c1af10d621c439886ef0e6a445406f929925421efc18591f2835f21ac43886f10e621bbc39a911501be04146bd871110ca21cc36d8733035e0d3c49b930b1276284c49e937327a60c2c35e8d8f1b721acc3814db9a4861efc6ce4d8fa5ce1efc90746b386e6363c359881d094e1adc3af82bb058e40fc6d7d50920f9363e1b9803b0f7e02340c589db07be0e641958efb13ee473a35ed19925c248fc96e920b06e611fc1ef818b01190d3e435887110ca21cc36d86f10e621bbc39a911501be06bc6bd834f0d7a2d4e8cc923f25ba1ef601d81c28d7b1af4381d1630f7e468235ec03b112e0b046ce81c3241d0d3e43587310e6a4454185c17506ad06be910927722f249bc93987ad0f7e0dcc93891e524a20d541ab830b05762d4a082cd7b01be445439a86ef0e621bc435e86c30d8221cc432871110e221ac0d78d8f020a3fac93b917924de49cc3d687bf005e49c48f281c3126e4944985830b0f4e1c0c1a7430b85de0c2c4fb91b2820b21ac43886ef01be35ec0d78daf020a36e427087bd202d36e68028db5899e4a2a6d7d00f099e4a62082c86b10e221cc06f8d7b035e363c88a87350de21b6c4328daf20263eec80b837300761efc11f81051f9536be435887110e6037c6bd81af1b1e445439a86f10db6219426780312542460c94e87bf06e6070c8f98105927624f450993d30d66207425386b7020a1d7a6c7d2211fb2133c91641af9af61bc436d887310ca21ac0d78d8f09963ffc7db90d31b2b00ec2c883731ee6070a6c7c86b10ca21cc36d86f10e6a445406f8d7b0dde36bc0d78ff51fa63ed47f887bf0f7a0dcc7e28fe91b6a24f49b985efa7a61acc2f785e107be363c463884f096a36526c7c4b51b1d36d611d8105857604120d7c4d909ca45d492c921d035e00bc1b9823f127a4dcc1ef848124b936be6d784d909ca49526d7cfdd203a3ef47f7859106e600ec3598da9a7aa08fa6d3c37324e536768e991d9099647526c9d22d243a13947ea4d81a3b616448e94d7ba22a1cd43998d9d01be1cd4377873310ca21c443585a902ea4ecc44f8da91af6369c32c87571b5a232c7bd40df8e6a1bbc398873310ca21c443580de993f3bcc92640dfaa1212d42d4817511424ecc44f86591b5e327c6c98db91b0236d46df85eb023e02a425390eb01be413a717c8c91c5d4456377886510d63d1a86ad1bd099646d2869cfd309963f52867c7bf257d42fe7f883731fa53ede7da84cb1f6d) (ReplayFast.packedGroup 6 0x3e842c684c7133e275c4618027002a23fc0a58ca90323198c2bd4005824a09644cd9013053a06445e584a717720014285c6850cc64c92002c1250b1e129c4eb8bdf0c922f8c52b8d75201a1ba44cf85591ff23a94754849917ce19b4462802d273a40544f689f30e1220244d98909000a1d1c3a287ca800b27ec4f189a30a1600142624191894a50e44eb812504b235d4806829d0322131c36086c90e7e21ac016884f03ee35ec5fc88c9193d35ee4658c9f95ce110453dc66311450646252867f0ba206440168591094e2efc4cbcbc3118a2f1a2c8cbd517a223145ec4377a0261b04013801511fe12d4450814b132e3e847dd859706ee2d7214ec4a52af109664eb84a504b255e46bc4259824a132c7ff84a52af21b0436484c7024a132c2718ffb0e7e16444eb8bd517a217c453d84071d9e3f545ba825917220a7464f42598996138c7fd88cb079e00b48008809073e09647e082831f6d2dee1098bd0853b132c2718ffb09d6131c36481a11b2a3eda092c9d7098e1b243608e9f1fce3fac26b84eb1fda1cfc14e84031fa62dec7e2828903423efc7db857b00be1c3409288f71af216cc33f84c5264a268c298853312723fbc11e8f909af33b0c5ef85e117a104962638fe70e1a017c36086c909ae3fb439f887710ca07dc7f985e5024a4f7a6bbc4a52871327e33f84a5297a17425bdc321098e1b043648feb1fce135c7f6873f28820a767f58fe709ae3fb44eb8b7b005a3fcc2da8c9f0be217547f5829d1f8a2dec0398fe709ae3fb4442847d1225327e252943917bd2dee26386c10d923fac7f384d71fda1cfc4eb88c303ee0a747e284c70d821b247f58fe709ae3fb439f85e50be22b9c465847f150e101c8694ae797462e544628ba905db1a040c8407f97c601fc5ea429d9fd61b2427584c71fce135c7f681a11f6e1b0439f82891f7e0a747e989d7035a17542408073005a21dc7f990bf073e0bb22eac4a5173a29b42f285eb0d262e545c8802d0baa0ef475e49d9802a008c9a1865b0171275e4eb89d9099613642758e9f1355290e7f38a1589c63fea4ecc9d709d615dc4eb84eb13b23a844d549d993ae13ac26386c90d821c9427784e50d3a4974929873f13b212042418d93053a47824ecd25d13b249549828ba301c21eb4851854924ad276600a802301da03e482591e10a6a0b7c05d49d79336267c4d5c69d28cd267e4cf8feb1ff21324802499f933e13542709250933f36d492f499b8e4a3a9a42bc4a510ad266632b9534932b19e45bd46a18cf2191234ec4a3094a1a74350864492ff4c340e1492180be0bcc4bf892289d713ac490496589ce3c6a490c9211fce13447f4492189ba132c7fb44eb89ca13aa489d0d31c9a3f644418fda832312940c848f78cba442a403c73d0102140a3ffcf5f26491d764dd85228e77158c57346c58d321a7c99244eb89d6136492741a58f520aec28a86c50dce1ceca5a92712536133c0d2473b805e0aec50b890527711b168cd917923061d0c01886e5099e1cec3ae4505807a141235dc6bb0d8a1dda12cc6eb007636a412c406985de0bd417990a500d246ca3e0c67d0d511cd67218e088e67169492947118a6a4a8a381c6110b590e2e89e81f321550e0e1c5838287b719641ed46f185824ee2377c57f0c5e548235ec73709f91ad644084908d2322ac3d68bf88beb1edc49045f38e1e290a2f7c7e90e7d0b7616e9194849b1b74126451d870a55d228dc71f2656146c106820319cd146e6a68219191d13e642985d0845b0bcc3a1822c89831c342e684b1a61a225a1edc4411e850efe4b2833680cb019426684d7209d019682584e320b1010603280410502021a1cbc8c929c90d5e21f81e684b316443748820832f10f41a4849282b7111c32c94f081ef11ac9cf40e38cfa11a49cc40358a1a4dc2016c87110d600d4016815b051e43548e7407381ee065c801402d90d621c44328873005a00d41df835704b201cc14f80f724b901ce8f7807321520bc41cb80e31fe90e5e0d69289053245fc1b9925d13ee0e5c4a44073a512131c92e80f705320184039837307b612c404284c105da0e7489c44c1a3de4a2424a81b108fa16b41c990f10b2a384a258d289007e01ec2d6839327e243c21edc18b034e021401f90f084b321ac4388865005a00d439c83bf06ae131c38884e50996027c80192b305320a7c374859100e6066401d8373038624dc49e893f261628649b593d31282208425c86b70d6a201c28a85cd216215ec2a4868b25620bcc3c2825911520e6443085b3035a17d21abd27725ce4afc1ab80f725410d5e14c829f2342484c01d81c3126e4c2c950870d00be17344918356877f156404f4397a6e623da1abd0bb0627152497242eda74e421a01ac87110d600d404fc09f252a497426e92a0806b00d40ad803d01be1c44263873f0fee1fa402082e710ca21cc01f839310e216b4016886b00e60664176837106e64422176cd8d1aee0b047bd4199a42647f426591ee82b721c4435815a806b21ac438803502b703dc0ad8197a4ba1394950415b90d6400a082c02f13b503de07b9017099e49da07bc4cb09b23fd201ac0df0e22131c39f87a9005a21cc432887110d600d404f87e90fba00e408284cb23de4a1c24a847d035a132c8f78f6d251217bc07b91a305da0dac86a83df00be4e944914105a426)) (q (ReplayFast.packedGroup 6 0x1c9400e801509de00c41ba84cf253e4a74404810523060a4c02a91f323720e7c5b7833516f90dd61bb800504b21c940638559003a0054928927524e62024082917900aa13ac8d98375073e057c5ba866b0b7619249ce94930b35041601781c30dd60dcc38440318316001412c84c7097621ac43b84bd03ee0ddc39280c713ae0e6401892730a1604148bc450b83161b0400e801500aa13ac1b58253092e15ea018c3990316001412c84bb10d621dc25e81f706ee1c9400e80150062133c94f929d13b6460c149805523e646e4711948889df062c0028259097621ac43b84bd03ee0ddc23d84ef07320f744bd897912724c2c2858031099e4a7c94e9489038646e414191828a174944939908723660a0c8bc802f038513be0c5800504b21b2426384bb10d612f40fb83770e4a031c4eb86d7004e007400a81cd039e13bc23493591db615ec9b1866502960dac27584cf253e29048dc44ef800a096425d886b004e00746bb818889d749d452091b2897712f40fb81a1000a131c39280c713ae009c00e84a3094a01cc25d84eb08824b7c24881a90af611a42778663039a31fc32244ef9516231454344eb800a131c39280c713ae142c2bd44bb80e6068400284c70e4a031c4eb858f119613bc57382ed2a3e13ac25d868903224c9225dc027003a062456e81590975163e03984bd03ee12045d144bd8342001412c8885080601cc25e851b89de2e8c4648bf889df232c3a244eb96de232c5be44bd800a09644428407080621fc43981a109f623fc38f44bb86ee001489e84cf22650686360800504b21b244eb86cf0da6354c0d081f7110a21fc201840700e62e744638bf311fe146c43984fa83ef0ddc002922d099e48820d0c377000a096406389d7098e1b2425d84cf03ee49d42758289034246cc8bc9489005e251449c81c3097a49ca275c377000a12ec26786d313ae1b0436486cf1aa6479427588e5066a2e72275c377000a12ec26791e503ee0f3436989d70d821b243678d5300e6223423f87bf0f6e2e74937927109d622749af41f7800a275c0fb825889d71b3c36484ea8977001412c89d7097607de43581f689d71e9c220837a8977001412c837713ae12ec94e84bd90ee07da25dc377253e00149288031079a1b4c4eb86c10d921b3c6a98259098e031c40c888d11ca05145ce8bd1094e2efc24b8b31066247cc14481a12372460c4bf948886ef001412c89d706ee00b46bb84ab828a35e21bbc00504b2131c36086c906ee1cfc39280c713ae12ac2f584a3094a15ec0a28663291e1642255c8c303ed0dde002825913ae051439c8b150bd62c6a12cccf309b213bc2729252800b031c00282590fe60ddc68b43898dca0e2212cc0050f52031c360801504b23fac68b87e90fee1f7439c84b5201e3f2c80882510dca1d0c7dd838980760b043ad8a17120a1bc212cc14500e6001406389d70d8200542528d7906ee1fa43fb873904b212d4128887f10ca3edc86985d10c622294a7a844b0956132c7f783891f8912ae7fe8fc707130b04488437794860a7626584d71fd909664eb81451af2001406384a50fd21ce425a889f1e8e18c42e8885710e6434c18285eb16290516417829c824b169c3308142818f13ac4cf4005828a35d4806800510fe3f6443b807310ca267c4cd812513ae20bc4188259018e0ddc9928667071203dc27d8ebc87131644253899686ef05144cf89d7024a266c6ba900d000a21dc432807310fe3f64417883104b2031c80a86850a8a164480884a711562f1a063c6c1004e005425184a50cc6097c32282531f76031c0a48fa106e22d9c462868516d5031e360801504be094c7dd818b06ee3e841b885a516ce24f446580c686ef009c00a89610295096600286c10d92131c0a28d75201a21dc39f89d703ed0516002812513ae132c2718ffb10ca20bc6bb8d78800b275c00285b3028a0a746bc4145800a051412c837711ee35d4806899b13ae128c25286630712191403986850b210dde12c8145098e1b043648d75201a1cfc002812513ae1b3c14e8bd517a20e240398377119616443bb947d17210e2643588cd202a20fc5ec4259828a096414e8b7484b305146ba900d13ae09640168851053a164212cc6c10d92131c6ba900d0e7e0fc47ec8145024a404c37480051ff212f425d9015101209644548843146a28f49f2894310424f7c1b98fc305063eea12ccff9000a40548098809028a049437484bb133e266c12c88f714aa2f545ec849909461294331881b0c8a28b42a289f90ef6404212cc4c7133e275c2bd4145898e267c4eb857b04b2404c09285971f4212ac2c684c70d821b246ba900d0e7e267c4cd80050b66275c013801509461b4c252858f00e605140a581490cca062c20386451fb222342a2886120220e644ed8fbb05263f2ca3985f4828b1b2436983fd1fb22234430839906be051414983891f960fb423f8ba3173a1d164628ba8828b3f648098027002a3eec1c789db088a062c0a2458f84b2404c09285971f4212ac2c684c70d821b246ba900d0e7e1ba40028ff9097a266c442886b12264054404858f06d61d1c3a28fba8e8f007400a829300aa3f2c7e1839f27be25249b9847d07ad1d160e18709927a4f4c40e458f8d82009c00a814b0292062c97c82531f760dcc4ed883f16d5096612c88cd00e5096680981250b2e) (q (ReplayFast.packedGroup 6 0x1fc43eb87ed05760b842248185034a09dc266920925b20a0c99286611696120c1bacb8b094e2e42141c63125e909de936917921d61bfc37180372a8d06960028023279e128c25281e51475061602b80c7000a061437f84cd214a47948bc927124ee0bd437187211406281c9858967232a0cdc8d9847f051648820c2d26d24124b4c96c9197216a225c17a84c1127647144b3828b066e11fc91e40db8946061429884a5018e1d5409281a50c8a19e433f85470d0e09dc83580db216909de00a84c7003a001404280c7004e0a7c14c82a1267a09dc0c493f50a3909de99e8145004e00540e4814b088e20c46fb848d0a3906960c2853100ae133403287ff0a8e036c8524185818e1d5409284c702be06843f88185241203cc835418580ae133403280f323c9057e3f481a0824b00142a9829f000d040e55e8a8280af0014063805723720a1c8f9828123060a3c94b925109be4a2c081893b142604943768f71098e057c0c2929905822ccc17381a503ef15ec34e89d8834b3dc425184a50a2a14cca5a81a50c8906162638005018e015c8dc828723e60a3c94b925109be4a2c092815f0502460c7b8818516661dd40d0c9ab0af5061636786c105760afc3bb853520b1040e92886ed007600540118102824b494400280c700ae46e4147929709be4a2c14091830dda00ec14391f3002a008c0928103820627d43789059057607da092c015098e007400280c700ae46e4145922d050e47cc1409183051e4a5c92887a9010a062c376893d12724dcc502847d0e420f7437d83992536061c0d04057818e0014263801d002a015c9168105880e021202bc0570f52494408291830dda031c00284c7003a0054042812523e60a7c94b84df0e020dd494587f9254104961e6918304aa494419082a508fa1ea4376803b01fe4a2c3ee87e925364a6417982c1077e1bc202bc0c7000a494402b928b09be4a5c150922d053e47cc36086c9098e04148c186cf003a005436980850316061495087c908fe2e8c2b38f2d1aa5015e928810523061bb47b880c7000a131c36786c90d82007400a86d3024a015c2a4808525361c1c13b922d050647cc14f929706ea4a8434e857b1aa6151c10f93250cca2b121bac18b09021c840ae8a0321ea4c2c0d8943d22790a0e916818b2536460c12a832105e60a945a68185254211fc5d1837b08ce4cb213bcf710d9e1b2436086d3053610048f98ba3090608a4950869d1aa5015e9288105230600ec0638005002a008c8558057245a0a6c15091f3252e46544a28939020627d482c82bb058207de05d85352531015e8558125020a460c0638005098e007400a81a123e60a7c042929703ee06c487a93ad126e4c2c02b41f7a27a0e2c1ce8aff2a5a2df20d0c0e7215504960638005024a4a5c150922d053e47cc0829183098e007400a80850316061495087bf0f6e4a6494d854921560684a33857a834314d406e9058830b494401d887710d64a7494f839f13b504967b884c7030a152494d87ab0f624a64950869d0af6151c0924185802a131c00e8005030a47cc04280c7053648b49288105230600ec7b884a3094a008c85581a100ae251449c89f50b4a0aec87a8f890176079429a864525321eac0d2c5452535015e02b818b0e0204148c180050d9e1b24a1e825b27be44f417782fb253e06c494d90f50f4e057445a8481254106868558057003a1c0408291830d9e1b2401381a1128a50f412d947727be44f417782fb07324a7c94d87a7024222dc45a831d0311068682c92510dda00ec36786c1004e00549a7893913ea08fc11e85a505760dac94c90f50eee4cf428a814b0b1a12e20c2c4c702bd04160829251018e001414c929709be4a2c14891f3052a48b47b884c708fa057c0738ba301e642ac24a90590d3a15ec2a3945482bf3dc43da87c50f764a6c95092990d3a15ec2a281258a624c92082d251018e001414c929709be4a2c1488295098e007400a808503161ea494b870124a21b848f9922d0d82005423e810504a60dac9ba41058f5248b48f9929701ce42ac23e87010576041495087e10fda4a6c94c82f30e860cdc7c28962820b47cc46180f320b20b8440240c7802a00742638087000901ce26691e480d347fc26491e480ab462c0004051a32e0b0496840318a422ca2017c02f24be133495a402f89a613249364005898e1b2436089d7018e0014392825906ee00c439f85f30bde1ea43f987f700e601540928105005e2c6c02884cf24de49c437382c10e0a1d0c03493b9126e24ec50c89670f02232419b40518fee1b2400e801500464a6402882c1292209dc584931f23860b9c0d2844901710496063800504b2131c36086c900621cfc3f985ef002a12d41284031800a096439c803080a349448dc92992536014416084b1124504161bb8005216e460a02ac377000a479426791f28063001412c84bb10d621dc25e81f706ee00c402a84cf253e4a743748809024a46e414181052305049694e8809291215544a290f527ca04941b5881c824b009c00a84a502490156002825910d621dc0fb83770e4a009c00e8015094a494493a9273034245e402a91b302be15542d985bd21d644cc0c2818108de4df4092c125029106861bb800504b221ac93a887724e6202408281f6806305140c5800504b212ec4358877118612f40fb81a106ee) (ReplayFast.packedGroup 6 0x251449c806509321b940d2908922da46748cf8809073e1524116919a834b0b0444b41859246096c0c293df12da152484f4185a5c6152485c4065a4de4664004923f25ba00ec02cc97f27bd014602b80c701b600140018299051e0a8443b886b00621c342e68945127201445a9926e80a3015c06380db000a000c14c828f054221dc43580310e1a17344a2893900a21b9c160823b006e369c910405180ae031c06d800500060a6414782a110ee21ac018870d0b9a25244f293730186009c00e916d233a467c1cf8a0d101221142d9847d037a4c4a01bc2c1098100c68d991ab22ae471c8e591cd0dda00ec378837310121c22001c0db00ae031c002803100061ea401b926d216a4b4437280510fc21fe496992090e0a1d0c17a890f04ee061450d91c5095224e414086f1232d014601b80db000600c485a8059238a4b442a98057018e0014263801d002a02140c5805124120a6c14887e5068e0d0491e919725a60bec0d28b2080a31c3496c926d0f521b0400a85cd12924dcc03282bb00a2094c14a836b120648f2032c70d0b9a251c4b382f109820cdc8cb847f052a48f202cc0c7000a0a1c0739208806f000c3d4803101b6015c0638005098e1b2400e80150dfe1334852926f0dba016403291b305160a1c91091e5036e287401b890f05de49c49b187e1073249dc23f8721141207ce0429373037b062c1ee41b780ae133400186ff01b649bc36e87a9140e1c8201bc7a912ce287419b890f08fe00dc9384065818e019407391e480cb1f941a3834124e20bec590405980ae133400280c7000600c485280db24de01648bc801500460aec1638065020315c405d40598dba1bfc3d482910502479416e91b2806f1f8493b40038062015c0638005098e1b0400e80150046021408084cd214a000c15d803722f20a4412991e501ba019405d92f71f1100de00182bb01b6015c08084cd24de00c48528553000a131c00a84a3094a008c16082c723ca019407880bb236614cc322854524e21eac3a182fb295224944fb400380ae00c408084cd214a016406d926f0dfe0054263801d000a0214063824d22f2000c4fa8937277a131449b930b00ae016406d84cd24de062c06380050b6608ac93a85bd226606dc0d8922121d64f7c0ae91b308fa09fa001d0a5000600dc87581b1037a44cc8b8922103e62a4c57f91b30f7609fe14391e4849b1b7402b84cd0dfe131c00280c7052201048f291b30f760b72115c6dd0dfe24e4502822b23660a1c8f287bb0e4108ae49c8a05126e4c2c36e80590dfe1b24369825b210e0bec1cc927110c222d439087b924ed0406018855301b6015c0638005098e1b24013801d002a1b4c93690b525a20164372810124120a6c14880f1247a465c8e2803b0e1a06949dc893726164ef448a908727be13148a4839925ae16cc0c4812110c10696386926d007608ac37280590932005425184a500460aec163906b017614cc322854525a61d0c17d89f7128a251c4a5893913f628744d481c30f061e1426292d50f5a20f496c886325ad040601880e7216900c60d280310a924b4a018c1a524da036c96886e5006200142a980c7098e1d0c08087af0f5a482496c82910d3a465c2bd85470a2a4c94299906b058e08f449d8a130ebd040606d81a525a21d0c02b870500620014063801d004609345d1810101ae0bbc19f87832412288c13b8969238a0cdc1408050820306940638015098e00740028085006209345d18401247a036c9688f7f1f06030c2ac806f0d92151c06a930f169a4d8c5be8459238a0bcc17b9209052204048cb424d800a00c406d81a525a21d0c3bc8015098e0074042855300ae031c126827f01aa0b12172c67d0c890b165be86c9003a1b4c5a6936306524714904829b052248f45b883cf073e06c40b68b6725ae21841c98863018109fe1088afe849b1c1400e80230a8e4c9412680d705de09843c191c51446017c9b2424da5d206420d2c031002a131c00e8005010a030c2a980db0ab2015c063806f00461bfc2668f611eba49bc0d280d70a8e152499292710f562d3413f91b305e60bdc17c91e505360a44910917902020d4c5d182bb049a2df497484b70af6106c213853305d5093636e83cf16b60932080d30f068a2df4599839b058e0b140b08917020109fe364801d261e4d8a0d2c057099a06942a49270834b0bbc06d8057099a49bc37f8031000a031c3d58743034a46cc02f827e834b49bc14582870502098491091e522f22df41608b331e6610f42218ba3079e2d9a018c57100610616968874304ee1e0c8e28a1b05020f6402894b480631ea400a84c7003a001404280db00ae031c36480310fc21fe42a38185099a482496992d10e0a1d0c13b91c505160a048cb8051112e24dc49d8a1914261e0c4ff82ef20d60694a0542778e0a24820c2c015098e0074002808500ae031c93691e524e249bc37f8743030a010449091b2830b49b43648023030a51149e7844905ca3ccc21193a304e2069679e874c830b49bc8bc86dd06ee413a018c7a901b6015c0638005034a061413b8291006249b4827917924de1bfc3718377aa4a08f2018c057099a41ac8cb92d1058e00c213bc0db1009061606380db030906960029445030b0d1c40240db80ae031c00284c7003a00540118755024a036c29a808502be068405d93cf0f52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x144002829f23c203fc92740518006014400280c705420a7c00484c7003a0054042818b01131ab424a85d480a3000c0048005098e007400a805101b602240c588ef11da175206dc00309a201443f392630fb649943d484c7000a063c8f1800905320a3c02a91b1058203ea028c00309a2131c0028885035e002436486c10e7e21dc14c828f10d6499c02a91b124d20dcc02f80508013002400181bd09a2036c082802f098e001444281af031e11f48f14105800606f426b80db00120014263801d002a021c0c28105006e06dc3fc81f2836f00240c285530d3a131c0db4185898e002423d80030fe621dc43583090d3a06120f9c47d23cd06f600284c7003a005404380db037a4874082c005098e007400a8104837b036c0de800903e61fe423e91e083e7131c00480db1eaa06f434e81b6837b036c26380050012000c017818f23c2221423e921c81b7036c00184dd09c6132c0048005098e063c2a9928d0d3a1fe40dbc57b034b000c0a2866303333e046bc418f8d921b0450840db8006132c27184dd08f60014263801d002a0c2404380db031e4a34150922a831f0054263801d000a021404380030012063c2038036831f131c0c78002830b06142bd40db88f6002400184cb09c6137418484c701b611f48fa818f8fe61a742bd887710d606166bb88f71af1036e23e91f0813f001415080c680130014263801d002a002404340578902015a004c003000a002414d82a1013e036c26584e3090647d206dc0db09ae120c8f040db8906479a004c003000a00241a7847d03320a7c04fc09f0996135c93e409fa4ba138c95340698cfa019632d86a880b312948b740098012000c00286c90d82120401b803900b2120c8ea40598d821b2401b80390996015e24191d2806f00dc26584d7244500de91784e3243900c68fa84e323c100260018005013e002426584e309ba4a34018829f054247c423f922a8063000c00484e309961374946809f006e12049154009813e000c002802f006200dc2408008806f005400e8005098e000c2598a3110fe21cc2eb85ad0d5a35e2018c02f053e0a84004847f23c213448f1402f805e494c274924e805f135c2689260801306bc268921c8007015c001802f018e1ce402b8005018e000c017828f006246cc02f925f0542002414c8055053e01a401b8059013e1f245d180db10ca49d49ef93a500c9036e939848f06e62d9a032cba3004e00541cf88f907ba2df41b583710316119487583e90285016643b886b24e649d41b98051a7be0e7c9d283d6806f00140638057000600bc1508009053e11f4034403180ae000c0638005005e0a84004829900aa0a7c034828f099200ec8df805f00624adc01b805108fe027c0168877257a016495d4051851e46fc01d86ed053e009c00a805100ca0c9c4fb8145128a252449c93730b4a070c11f90fb25760dac4328149257a062c1cf83dc80cb1c3402f8897126e4c2c196825a80a31c3402f86cf0d922e8c028889701f62ccc49b92b928fa4c2c0c787a680a31b3c36082bb057e1ddc830853711ca11049fa88a316fa21941cf92bc806f015c00180c70e7200ba018c05700060014063802f051e13248df805f0542002414c8055053e01a416081a5126e4c2c9ef92bd08fa1ce43aa886b06160192004d221099248da001c057018e001406d800305320a3c1508051001248848d5923f22da069401b805f126e427c9858923037900260288031018e001400182a105320a7c06d8057030a00248cc91a10f7e11fc0db87dd13ba466a0dbc4951745002602b818500be014401880db001249dc97081a5006e24dc85d930b12460c4a004c0510062031c002800305420a6414f80db08fe002416087bf0e7201965d18f2b16650026028847f00ae061402f8065000a000c06d84c7003a0054432800927be0e7c0f98948830b01440188005018e000c14780db238e473c3df847f05420a7c24a8739174501960288031018e001400182a1051e0a6406d8065236646ac8ab91c72396473c3728373036e1efc49e838927a61adc40e406580a200c4063800500060a84147829f01b6015c02f870d045625142e68065030908ae1508299127206dc8d0822b045906de0db823d0dd60b040d2823b06e64882116d19922da1efc23f8f47174508ae49c87a90fba08ac11689dd233108b649c81b7045a08f693787bd247d08b649c81b70dd60f6416087430eb508ae938919b034a4b6a032c0570e1a031c02885cd00be248c0028003054200b4032909f037b1524920406580ae1c3406380510b9a017c491800500060a6406d84c7003a005423f85f7010a01948448549233501960c5806507be25ec49c81b70dd6070c11d803b058249ba0dbd273034a4b72032c37106e644040d8914a80a300c4063800500060a841478299053e036c02b91d922c6469c909805f00a224dc98593df242212542408865241e0dcc25a8b5880a3031c0028003053e479414c916301b6482c0188897047a0aec81f95091f1100c6063800500060a841478299053e015c43b886b006247948ec9163234e483c908803b00be0162018c00310d621dc063800505420a3c14c829f01b6015c018870d00a2017c0328185128a24e40db9179244249cc37386b2836f031c0028003053e0a3c150886b00ae036c14c887700621c34028805f030a) (ReplayFast.packedGroup 6 0x27e9c586968113000c35e8b8480ff00e410f8b9c80b3128c7394039800600e4016815080ab196ca83403b8cae15bc35340398cb215ca016c6590946129401640378f820542019c01d002a4f9c019402f8a921ab2016c1d705c900264789466800b2bfc1028ac48007007400a84c7000a02140168009005e001436486c1000600e4a5f4003805a154c00186770cb24c92001c0030076132c26b8015003a131c0028087005e00b4004855308020404148917b0d3a00dc5a586c90da601542f085b50b6e49ec89a81b100b243b41b8909108762d7202ac003005a154c017803b0996135c34e80090d921b4c5958891212210fc7c48abb01464142016c0030956002400284c7003a005401688ef00aa1014315808680ab007400a8084805b12940168e8c808311a448e402d805e005400284c705da002436786c9003a008c6bb867f010e02142bd8773036200b419f87a701ae3c3a016c009002a131c00e8005010a1dcc0438407005a000c01d84d709961254431886b24f243b42ca8b7b15d900b600284c7003a00540428009000a131c00e8015080a021c56f802f000a131c252857b26b606c474640098012128c25280410cb219e402a8b950ba21aa4461802d0aa6191202ac0090006178402a405b82da174a020c00900b6000a01dc02f0012000c020803b0ade016e0638b9c8083010401dc6c100761b24263802f00b617bc3aa812502bd010603f843d0d8200ec36484c7005e016c2f780050532027c01c8535008101fe360803b0d92131c017805b0fd217bc3aa8125013e001401c80030d9e1ddc29881450111016e078805b01b600ec002802f000601fc3d486c10d92131c002802f0072007400a84a3010a52fc9a2857a80ff1b043648039098e007400a8087010a1ce400e8033098e1b3c36486c10da652fc2bd8d530bca17ac03f40f1803a1b04002802f0d9200ec01c805b01b6210400484c7002a2c8c078833317461ce404340f1a3ee457c163903a81b700bc01d809f0d82001436480390012000c263801d002a008c05d80b7010a14cc07881d506fe022624a869d0331016e017803b013e1b0400286c90072036c02d843d248d016e00a80050076131c01786c10d9200e406d82e7003a021402d8009011203c6078856f1739036e01d8005098e007400a8299010d016e017803b013e487436080050d9200e48f08f550012131c00e8015010e02148878299031645d402d91310362439c1b883df12f624e411c82c1057e4954825853502bd016e8d7839d00b60f744bc930b1246095c92b82f10a92428a01dc00900060014263801d002a00ec9298087010a062c06d829b05220a1c01b9175235e057487381b1226250f41ce870a81b700ec8f080fb007604148f08015098e00740028003005e154c042808708020404152849501b606142f591e1002a008c0798213209602dc21f837f26722bb20c2c6cf0d921b043698b3111de4bf2082c03b23c2005400e84c7000a000c0178553010e494c14a80fb02024784263849501ce428c0c285e50bd623bc2bd8549020a01fa0c2c6cf0d921b0436988ef1aa61524082c7b524ad040634e849481f7002401785530076494c0788b9d0d3a49743e28577174503c60048003018f17ac02ac145172100ee00284c7003a005401d80848083123421182e28077000c271803b230a000c271802f0012001426386c1003a005404380410522015412980c7164603c4a648f891552028c82d40f1964600540118b8b0176029c82d40c7a3ea46ec00a801d010e10ec99c8a47003a005401180d7215a0bc4590833301ba2d34080905a80ab000c27191f52376005400e84c7000a021c0178055087a4ce406380e72159031e00e802301ae15242338a2880ab000c271805501e6416a02ac0090006138c02a922f000a129404480b5018e43dc9ad85931721031e55481b1227e0b6c10f839d15ba2e749748b6e8113002400a84a500462e2c05c84a71722014609a82fc8077000c2718055245e154c0178009000a131c00a80230dda00ec02891bb01e247d4063808920b603ec15d8897127e25040828b8b0172129c9b08b90820b145405a853309720b6c99285eb15ba19f45ce40fb802a008c0828b22818f000c2718005098e015491780512376005401780f123ea154c01180c701f60aec082c2c10e2202ea07dc4c7002a03c400e808700761bb40118897127e250424a869d01b62cc405d85eb0a2a12e206dc6c9003a28cc2e19362818f0014263905b0113005407880f323e9015600284c7003a0054a32405184aa00ec37682370006002400284c7003a00541e68051127a24fc9b9894100aa12e404482a5010d022628a800309c6154c0178005098e007400a8023010e0224951852120b602ec1a381f6811300bc26387f1034101560c584e30b260f7487b839d036244fa028c03b0dda000c2718553004e005444b8733047e0aec87b836b00a24cf40a2814a80a300bc00a8023017602dc0f18535271e1a740d2402f8006014401784cb09c6137494640518012000c00284c7003a005402884cb09ba031c14c82a1053e01540d7803b010a062c06d81c3252221dc04440db802a131c00e80050006002402884cb09ba031c14c8055010a0a840d7828f236e24f49b9818b07ba0f7c1ce8371227606c48794051800a131c00e8015010e)) (q (ReplayFast.packedGroup 6 0xae43ec8687085a3d1c9cc837d075e0da2186cee729850ade1ba8b8484370fac51941f7849a2af20a1c8ef032d020e02c8563010608a45c5408380b20014109873b0d0e040c03f8143087e11a49cc938d000a007400a87df0696140427e81b90105050e2b18059043e2aca081c5630ace2eaa06ec01d002a1af439b850129b61f0a06bc0dd000a035c02c8bc700fe005401181030fb2050c0fb81dd014a02e410d41f788f6230c06b81f68437001402c807f02061f6406b8bc70ac640f4002810301ae1dac59b832506d9050e06b8bc70ac600540118ba90ed62cdc05d832f014e40f2081c00501ae01645e3856301ba230c03f80150046542425a85a9159202e45b5814317b2029408f902c81bb001406b8229175223bc00280d700b22f1c2b18103000a035c114805900fe005401180dd20d202e40ee81f78426086a06ec00501ae01fc081920704522ea402c8bc7003a008c06e80a521662b242fd954c8207001406b8229175201645e3807f002a008c3f18349166e02ec2b180a720d101fe00280d7061a01fc1148ba880ff0c3400287e10fae01fc08182c10f99040ea848ebc80ff19b4186810300b200143f087d7056e0c4c2ac82e70d2e08a42ee8b9500fe177c55481f717210b9e002877913da4bfc17342b7aa120ada179c43d242e065a081c0050fca1f5c3f08103045251cca84821f1551040e00287d70fc20bcc081436d8f2e2d42179d50905e5086e5d48ac90bf62c12081c313000a1f943eb87e12a1216a40a1810314ba2adc54f8aa90bda04749fa8f4722062a8c44083d121c9040e00287e10fae542434585450a92086c0818a6c862700143cb80050fc20c343eb95090fca1f742ba85450a924fb4a8480d706da0c4ca96838286db2e144648bb086270074364936300060c4ca4b81b903f60e0a189c01d002a021c5868734861b00143f287d70fc2152424a94f50c621a2c126840502050166002857100b20012003cff5000e400a173c8b108ae11843cb8b4081ab234c9a84007899a406a002c0050626035400342858c2e29720c7c21714d9035633d865906d900ce5ea8ac5150e3ca408d902c800f08b406d80058d9e1b2417384a3000a00cc2a78679045a001c3d380d504262bfa019c03305ce152c0c78396800b1b2436787a705ce03540038033077e0012003c0330d921b3c3d382e70946001c01986c90d9e1e9c17380d50ef208b41dc856b118a19b41cd82130946199429d809d050a1d541df830d159a289c19989d3144a104420482cc861b128c14283bf0eaa2b3419987ce800f19e432b89990a9e1d541868007264903d6a6692ea80671b2436787a7006618c433c822d0a9618f417380d5004e1b4c011838b089a33c439382b10612119c19d8a3301ea10b41c0836886130bc411640338d921b3c3d382e70946153c0c7830d00664c9432c838b04590b9e36486cf0f4e0c4c360854505ce1a8c34f856f264a107c4529487231a0c22173c5450d921b3c3d3831326b208b41c181010c320b9c2bd43c18cda19bc58243bf8946199405a853a81ab128c34380d50a9d0ee61098b0485e308a417843138d9e1b2418987a726b200e411682290202084c3d08adc87632394965439b89460e5c3ba84c2872f128c7c486630a750e2e36786c90f4e4d641c143898ad6158c5e14383843e084c5484377887e1232189c03901b608b217cc4770625036e17c847701b60c4e466831c81b70be477a82f908ee1a2406d8027003a36aa17cc0db0203084c1128a6081b7036c114810105ee0bc61098adc81b711dc17c800301b608f418940db919a0bc417c80d706ee08a406d4377880a12549dd909286db23349928425083e16e445e42f788d60bda1a7caff04122b1219bc46b146d0be630c80d70d161a1417c83370af60b9c080c8a90d160e0c46c84050426087c08043378d0a00742518023278a153217cc61902420c2c2a482f901ae0bf4342847729320bd4189c8cd043e08a4557951117090c2e060886d16890bf62b5856717590bee2b58e6c85eb0bd480384cd09b63fa217cc88310e213ea17bc8d92a21035e46a80d685eb493c4b2928c84af113416d825681af1a1406b42579d6e095a06bc795003a128c01187930aae0ee406b42f3844e088452e42f183ae3ce20fbc14103ed0bb623b831c85d71da4a8442e783aa199499242b78c9a192c559424d91d254243b58ef90cce1134126422d856e08b45ce42e59062239447f42e3894e47ba0f9c1350c2207ca16ec8ff0fde229a15bc47b06da0adc343818e85b71dac4de42c58ed226f2160c4a50c12016e341805a856f11ec15b42bf8cce1134a8482959d6e096a145c44b0ed6228213fc44b276d0166331805884ef26f412dc76b0e4d095e333824d80461c9a11fc685031d08f630c88068287009c00a84a50296050c417865f267508ee47482398ed653d2116c22d11ca0264a51834b163508b62018b1a845711a440f41039e82040a0fbc4a50cc216ba0f9c4a505f9078e43f85ac82bf10ec0af41c388ee1caa0dec9bb0a4d06de41881af888e0e420d2c35f08e21a3a0d0c8e5013106666c091d8831f07543339324830b49ac290906882bf0d7c1f08390828b0d7c1f08465078104965df8ab3043629d2082c469185d040654883b1160903ee2388eb281e319b41cb40db8cce01fc55440c7915e) (q (ReplayFast.packedGroup 6 0xbc60008edc819f000406742e780023a52163c0011d99032600080c88587000463542c18002216a144c0010e45045e000811681b3000406c428580021f1a140c0010f1509ee000878e84af0004a9d425180024d72127c0012a8109360009532847f0004415423d8002532a116c00127c50536000814c8437000436c4029800200a20fec68104f506ee98b8c5d042e337a0c7c085007e07ba0c2c03f00c627f206dc0010ade143432d81d50cf2191406d80b11d2a03a6085932908324bd206dc65b0a750226000953d2a75020e213841d071900e68618f99031a3eb2013cbed004d00b6008943e804f396472f85e318c9007641894f280030004041822904590016a7b8cf0800727144dc40018002022400288c3004e2e14001802d003a08b2013c185004e08b430a8038804f230c000801d81b6095c28d4005811200040c284a5047e2ea400e800300722e141168a450cda0bc40028b91058219245ca85df0d2e27b497f818e803b00040c28027003a00b41168f3d05e100b630b8184804f0614000860305820c2200ec00116de22a43648027003a1b4c5ca88610ce220fc37b8a51126a272401682f115ba0624116845b02b203a48a986a3228900b62ee8089030a000400e802d045a001434b864b0c921032002c001000a15642b183031715022600081851552087c044418f8dee3cf45b74083810606160028185045a00e40c781d50d8a26520c7c001031e2aa41118a5c831f000410e818e830b00043e641018cf622e202cc1bb1e4d005634481f2800301641168015000204020a1c8e504bd000600a800100b208b40c288e52aa100ce196846128a500562148059045a0e0c02c822d01b6000497c8005002a07f42148059045a0f04019838904260ee45698aff118a0cb4230877d144a1d543338f04811711940a140238cda28e200ac001087a0014364801508ce0cec1588a4704360c5a00ac0010d92009c00e801500464d8c2e1808a83fb119c19d8a2883ef11a40cb403380020d244778a5300020d2447786c1002a12541fc82510ed60bca000c059045a00cc000818483e7234c9cb4185844a087c52e417f91ca12d20a1c3e10099040e19f837681df280421640bfaa321252019c0330003000400a8023267a199c05d85351e0900ce02c81430459000605f80010066039651b840511ca08f4a8d400180020164116800506060402019c0e50002001401940e581ca000c05f800100b208b41cb82fd0cca10fc37c82f481cb000c000801d072e16c41d940dd88ce0d0c24640bf9df20002019c30302a1000602c822d0066040c019801d002a0374072928f24c60004043817e8003100c06e80e524c64a3c0c28033002a008c000828f0512402490184cf01de419405f843f091a11a40a8400181ba039493181f300021bb400292c9251e06148e0805f03ee0a7c9018923128a24e41e4828520c907de06e80e524c64a3c019817e83e70374072928f24c60614019884102ff4024267817e81cb00cc0c286cf0d821ddc07287e703e6000c444849483e71ce4589418580661b3c360801d002a06143bb81f70696021c17a8b12830b0374019928f24c64b04266817f97562c9400a80230176508206ec755000a4fdc78240338d9e1b0400a8023098e07f406e877703e614040198001049e0a0414880bb030a0b0c0bf926120c6093490042c3800a419c90282c305cd05fe36e8015004602ec3d58bc31666029c82b903d02fe40d20c2c005251e4b2493192c1238225cc901403383e61b3c36080dd0eee07f4002801500462394a848185017e00cc96492c120ca1ec45e18b3301522b12019c8e50d9e1b0406e877729ea197c00a80232a1202fc0fe818503e6016411683130f722ccc163834f085200ca189c00525860c4c3d68b328627005401182c70176418a173c00524ca00540118b290a4202ec8334285a88a15420f9c059045a07f406e82850e7a036c27f884100021b3c3608777000a12944728ed11e0a3d1c0c2863110ca16442e88b190bbe4adc95c86912579061600a80232a124b3405f818503e641a215cc46726910ade3ab8a94850b220c06e86cf0d821ddc43e8f4681bb23a406e424d8dca1b6a0fec0050aa2128c2a6868700b208b436786c90d821b4c1c481fd06861cdc0fbc00511d2200a0f9c2c71651016600284a30072016434d86a30a99016600280390946016434f933e824b134c2768fe680b300144ca83db088200e434c9325084a1ad2002c059045a001432d81d5264a016433c822c80ff11bc9cc4005800a0164116807f11e6379203fc059045a01fc5548083031d035e32c9434811308b4041c617007101fe02c822d0072088c10e828480b308a402c807f0106049400280d727da008c00a80b917162aa4052904d0112186430882b681af04943e6800501ae230c12b40d783e6049406b82c105e1035e02c8bb5024a08a45c881250106035c33682e7172a177c34b4125800a0934092814388520e0a092c059000a0054011831308d204940a180ba824b0494367800506da0c4c23481d7004e00540118357269619840a488e1032e3a5c15c8380824b07dc041807f00b200144748023002a02e43459069044a04940528a5c86270014126838283ef001418981f686db1e5c002431388d2075c46180050d9e009c3698023032e110481886430922) (ReplayFast.packedGroup 6 0xbce00982f28973004c25c40cf8026033a173c01305cd032600980c88583004c160428980260a2208bc013022d0a1600982848503004c140427b802609ea12bc01304ad09460098250849f004c127424d8026093211fc013047d08f6009823c8437004c10d4029802600a20f4c1e703d2106431893988b2716d48fe459188c24c1a2c7c7f50fd654222b9c2af1e911556212863d117d03d697580f5258e139c80545538c2615ca2a5cfb90c89151e30a857289f316042fe867f09f11516472844106ad14f633188a68a77238ca5245379bde530a141c283273114ce3668776882306e420843c590960d9c1e245218ca2047c2ce450b905e539a277c44d1bad13b61ff81b68207119c08141058876041214ec4d9053913ae26f896489670f44792431d8c720c72011c8c500450f2646784b2846708cc1e441a587ce0692274c6630a7911f623e8cdc877f235c1df44d19e2e371225cc1d71db5123621a956487bb20a477e43af888a0eba163c6cb058d0c7632085a282770ffc09d430786964f6a178c3f328390a561fd8eb8846b08d417842778d02096e220846b0463234c24681f2816b113424b8775016a342c36f8a9a845f233c75b40fd88d6236418e40b785621db2012c8d107b900861ac95628027008400980fd060e08cc99e8025118602dc117823108ee1342118c01301fa13b2117c44d0cce0a52012c0fd097208bc0128b54845f20c412d402584b6206400980fd09722e641838cf1022a1134119866704620094117802106d609dc5cf84eb170e1c9c28595091b0613bc239847709d22cf41aa8ba5105e21ec43b80230cda2e34a6182a714a2168404085208a17004c07e84b917320c1c285823289d7004c07e84b9173209dc183933d04662c3c27580b70a171d5428544eb81fa0c1c97c801304b608cc275835308e613b212dc307089a199c01088a70a663d6412d4533860e199c22688a70eaa004c07e84b9173208cc285c4ed09d32e7c2b5847308ee14ca25cc30719e20454119844d0cce03f400986d10d961b0c36a84ed09d208a4239846f08ee4c645b08b4916ee2fbc2178329079e4f044c5898d131e4bfc4b589090dee121c5ed881929ce229c6a987a70eaa1df428587ce890f0f3c1ac953e84ef0c1c1628307089a199c0108276860f03f4009830704522a9207ec013004212e424382390a6e03f211cc8e91df2110433382390e4d121e00984b90a7608cc243846708d6113c333821316022b3c57d866d0efa23142b5832d09822892243c46729161b44365846b0f4e1b0c36a8b4915ea02646a98bef018a121c196877d213114ee25c801301fa12e429bc21f04262a32299cba5167a2e7c298c66d006502dea8480b689a3230c26880988a432e342f58b8089a314842688b9e8a43232c4628ba485bb113433382dc8a37180c0b685d68027056c009450b8ab215947868bba89df121c276c4ed15b208a457a44ed842608445cc402f8c2e00ba275c87710f65092274c223045229fa1d1c895055e1df41d144dd90ea13ea268c8c917e90af615e8160873f199c0f4439d89a20e741cf911e873b0e941ce91a489a347741ce9122898f423c84d83a520f11316497910689831d5478244b983ae11a425c447f8cae11fa25ec19f1f290ea633c911884bf185c01d40ed829e4a02042c655299d006e41f83a88027534c3058613004a185ca61801314de085c555401391c6534c30b80250c16530c05b86130026006c042825f029208bc25e8a6514b2047c26084c5099e03b481444c581da40aa25ec22f097a047403884c19f3a3e6c7cb84cd1f46222443e8f9906e63e9a25ec2171539097ea69860b0c02185c53b825f15d212ac1118b8c84bf082c53b40b78026008405b825f228d12ee471945a846708d411981d5089a10b225cc441266112de0408f0287530d641d444b38ec212cc45f86310c76229420e87528967106421188a50c6a1d4a258c29d1fcd02e600b800d0171012e33f804a895711a433e8f1701c6247c0eb8441260a23ac784849105a603ba254c7751615128e29286290b3511f62518e4108fa08a471a44a3894653a2252c65b0cfa541a251c61718b611f41118e3489330c8c9e0448f8cee541a23ec8e508fa350c105821318b652e4720448d829a22f223fc6790ade1aaa23ec8e526b211a421f84932aa254e2207c43f0cb6407c20792f488871a1c213d3031e2e0a22081c4030205105e42e885904351046780801111e9103e0718001123d1036343942e87bf11a4a5743a1909e20941d083de819b0ac405580cd255510262a480c087d70ffc0e443e98eaa4e6a1efc68111710f7633d8659117a053445f43d98cb64c721d0c79f0f32086a1cec3a1073a46a21cfd123073e446a03bc07d00ee00a2000c093008600021ebd303083207b21e4c6590cfa113497a901f2a7a4e1c9cc809300010f06225897d02ea22943b2821a829b1c54452874902990efe42886a481b715bc33c80db285d077e22081de8003000462b43b9800237821d9c0011e6d0ebe0008db087370004756439780022d1a1c5c001081d0e260008af88707000471243818002105a1bec0010bf10dde0008f7882d300040b4437580023a721b6c0011e3d0d5e000908a861f0004187434f80021e8a18bc0010f350c4e0008a98861300043c442fd80023c1a179c0011da9)))) (q (q (ReplayFast.packedGroup 6 0x1fc4e889b1038201c203fc4bb003a2e4c0428ba70ce201943378b830bc2128424e86290b822b6c0a781550cfa01fa042c01d04162b6c23b823280cb007406d8b8f0c16036c00e8065174e02145c740db8752036a2bcc47f178906ae250849d0355036e03288df17ad019606d801d00ca2e3c0f08aa680cb036c47880650cfa103c8468ab480cb15e406d851911e219bc250849d00ca2b845758a8f134e10fc1bf8ad52596297c56b85e902aa117400d89750b81019647880650c2e534406d83a91569019606d88f10cf2082c53c8a5b0c1601922bcc8f101b612ec55c8bc90cb6182c9a14519897619c433a8ab9081e2bc206dc51928da036a28cc0db09760ea453c820309562baa06dc1d1112a12ec00e84a1093e2e3c5c9867101b501fe03f8b6c81b7036c5c4865313c226ec305849b093e238c2d486ad0eaa156429144c3912a19c411b44a58c9e0c2e29280030b350a0624d849f014a194c29241c1803a19bc5c1855f0ad22e240e08ba080ab19dc02a42378942127435242079a6223444b040db8c1600ea012c8250501007600e802501b6081c476861714e608646878ab0840f00940e0c50d0af21da426140dba9c6009606d80250446084452f40db804a007406d822314e5036e01280db040d015e23b82f2804b009410e801d0c2e00ec2528ab0804b009430b801d0cf200ec57280550ca9009600e8bc104be00745e08a85041a2bf406d8236803b009433e801d0cb2541a012c0250cb6007428c402584220874547401d804a00740e08b03041a015a0e0c01d004a07040748ac68383009435a801d803a19640e041ab8baa06aa00ec30b003a185c11b430b91ae0f4c32d867b0c0200746ab8617150a083457e830b08ee1a6c2a084d080e3126c24e807109e50f4e46d8d0e846f0f4c5614025804a185c10380e98cb619f430586171e8a4cf4678953d11c6056c6c581490d3651ec2a180e8840f088c10e8a5a804b182c30b85dd004a08dc1038a5f04322a3a103c207041a296a11bc64f112a0074250849f046e270431781d30d6f19d44d9462faa0a2bf211bc64f0936128411b4025804a2baa2aec62f0b35149e99e8def06190f4e10c8a84804b083401242378b3220647a240258c2e29e200ed4d30c16009432794d30c2e00741068a78804b00740e980250cea231c44a81f10a2a19bc24d84a1093a127c4d985d5135a26d45259341046e1494291809d0f56054499e84f10bba195211bc01d03e219bc2ae8150804b00941e9823711c607847a2950910321d54293865b17ae1adc8c88be48d6f126c250849f0c9e178429180030b31149e33d950911fe1bcc32d81d503c20a5c412848587421654322858b021633c21e9c01d0cde0b2e0f88150846f19bc2ac855d1a622eba02bc6171511009601282070039009600e85150caa009430b8a5a804b083400ec659004a087400e88e30b5e088c52d401d804a19bc24d8233267a33c4a9e847708e6027400e8baf169e157402b8b3501561af41118a88803b4cf404e8025046611cc237844f0f5211ec33788c70d6e0074195849b093a0d4c8f0401d89362d0c58f8b3b0aba1d5c1988527137e242c4ac848505960f341e983cf046e298c00e8b388d6f4cf4012823308e654f467880ab0d7a1adc1118a628d6f231c24d832b0d6d1af609381688d6f238c50591ee80af1d5c218950d1d46255a012c21d151e113432d87a908f6126c35b8b0311a20094a848ad1065607b44ce952923de16ec02b46b78cf2231c44a821d151e113432d849b093e4bd408a88e327de46447a286a915d62bc440c86170c9e3dac33886ef14bd102609088d1081234c235ac61704322a2232ac655118e267410e8ac68cab1ad435b88e30caa4d0a35bc6b70cea087424d849d158e234492e46b7933a074c337849b0942127c32c8207155a2ad4563855d0c9e22544d989b50a461d543ab8a97089638ea35ac2071561009623a80248d6707444c046a7903216620bec35f02f91a962ea89cd0b811a764e689c30b351a6e33e865b0d551a4647186aa8d1f1d54277466f8cb2154a32fca6b171e53f455345c58942127441f85c48c572f4c09a8ac28c53128424e81530b81185640c83da8bf31a0ca4645f786be0f8c75f8ef7005117d62fa927d099e4a9a2fac4e709b649720d7c35f035d068e158833d0502068c48d45f38ed6233ca8445ef8cfe17f42c085d08bab127c25089808b4f15bc99945838cba20bc84e85a71bce160c3b1821a8b87113433395228b77234432c888110ea228c20c8aee890b10c424240e983aa03a432243df887e0f7a2dcc44d187916de3aa88c32a1108c623584410cc608c22dac4212669040646b81008b5f185c3e045a58fa213ba2d1d35902a116863a490208b2b1bcc2a2c74b0435004e00985448887004c2214231802608c212dc01304b509de00982768003004c0004077802601da20bc013082d0536009814c8783004c1e043a180260e82012c0130049109e009842681b7004c06d440f8026103a044c01301110ee600983b88767004c1d943af80260eba1cdc01307350e5e00983968717004c1c5438380260e0a1c0c01307010df6009837c86ef004c1bb4169802605a21bac01306e90db6009836c86af004c1ab430f80260c3a1a7c013069d0c5e00983168627004c189430980260c2217ec01305f9) (ReplayFast.packedGroup 6 0x4d40f5932105010ea623482f28503444c20d80ad02560dd401484190c223ad40fc423788e603240fc415f80ca00740af88c305d6026446182eb0cd608dc1408ba1118a2e9c168821315b50a0646182eb089a0d5c46588c9052e2fda11bc8c305d6126c1bf8cf112c2045411b828104722f4c46282f717ad0a0634a8f5a846f1a547ab415f8a2a019424d84a102be11ec77c837f19e2045411b866b0426090c324859b138627bc34b80f10381090e2148aea8473126c250849f0c92157211bc01d0341057e032801d02be2e6c078823384222bda078ccf1267a54f407841ab919a02620afc065031608a432f864902be2e9c0d582c5174106ae335856b0d2e27b497f807f1de2074c59f935915b5057e324866b089a126c250822f174215ac34b89ef119a270c35388fe81e302b435e4065803a01945408a5b01e2192453c8ed1047103c60788a89003a2a04333868504b629ac10a803714bd03c600e8a81093a12840d5883b1166241c52689cd0cd6127c44a815f01e226044618a6b03a6297c47f88691d2d06ae00e8a810cd6126c250849d093e08cc45989cd03562a2444a8f69130108ce1198237151206ae46681aa846f0074540866b112a08dc4728239845229aa11bc44d0936128424f88ff27de206453c859913823dac4d94233889a0074540849b118654240d58a89119220fc46288ab14d629a45428ef907da29cc3ec87f10ac649920d5c01d15020b4452f951d08d60854535415f8cd6128424e88b30356241c2098de2806b057c01a41098bf611a421f81d52a1218b4aa8823905a60d44216810901910196112806483832b9456d8ef90ad62bf20afc58505cd036e344823080cb019400e8abf179e036c5f8815f035f082c57b415f8d1211dc226842681b7007406d8af7041a3b445cd40db803a269c5b1807116f21134237844280e319c422e883f02aa17141e8835929ad019600e820b01b62bdc55f8071093612740af925100ca126c24e8fe681ff220444388a280cb16cc00e858d035e126c24e80650c8e193c5de80ff2262113467886b1121a0ddc02940ff8b660074226849b0c3613dc24e924f029e05545bc846f03da07e40ca806101fe487451591e0835f126c24e8f5282bf007410580db15ee2afc038815f0c9e2ef400e822307be2e6a0afc6710936128424e8193033a1a742e040db80e2126c24e8f5301b5054e1f381ae81b71924032c671112a126c250807f046e270403240d7822a0e7a038c20b003a01c41128af6810b53e42924071803a01c4042822517e1021600e808505a22afc1138aa6810b089400e8abf020a090a038c01d044a2fc446c801d00df088c5cd4065831a166a01bd469267a33c40008120803b01c4037803701b6021400e806501ae2b1c32d902f2962027408a857901c7126c250849f094901c6037803701b6019433785dd00e217845d783d9155901c6037803701b612ec5f283d9157101be01b801d097601bc46f8be480df00dc037867300e2035c071815f02a62a220afc01d006e01bc03880d70ce6038c0ac951716fd038e0328651003a126c250849d0b8227344e186150b3101c60f880650cde17840a8406f806e007403788df160501be01b80db010a0074032846900e201bc23f945f178a2da4052828120fe091a038c01d123e14b42a4808509361274927406f897612ac00e4037803a019424d84a1112a0704338803703a2194403f89c100de01c42f084c30356166c2cc814f107e045408f881901c62b5c0af8ad480e319c444a85d5139a0074032866f15c2038c0a784c30b8a178c5b992e914e101be33781f102a200dc0e08671112a019432881d1040601fc4e089ad03ba021400e849b094212742f084f3098606ac2cd806f029e056441d811500e210140e2403781b611fc11981c101b60214032866f0cb20ea42ee85e1006d0ea600e83db10324c143aa867100ca126c250849d093e16644e089c7139601fc4dd85c103a6148c0a780e315c908ce06d801d00ca191c327867908fe1aa4558840f15ca082c30b8a728383225406d801d00ca12ec0e08ab90a320ea43278232875312ec00e840f15e2074c817809d01b6021424d84a1093e27844dd8525046711fc5db41c18976019432881d1112a036c042801d0936128424f8659260a0f6c0ad875510322d7c08f859f1382271c4d989bb0cd2148c355856f176d036e478801c810b0074478808481af237c00e40858ab2035a038c01d00ca296c534811f0116299a00ec0650976007433784a1093a127c5c18b930bc201c45358085174e225433880db15b619f49748b6d08ba20fc2df89cd120e293445788c30382156434d86ab154e191c35941c1897600745c98085174e19c40388a6b01b62b6c9748b6d08ba20fc032866f17061784250849d0b7e241c52688af2a9627444d8849b09e21ec44af8ba081b7238c00e807114d6036c2ac8d2681b7074c25d801d172602145d38671112a01c453580650cde2e0c2f0849b0942127424f847f1712193c4c084c300fe26bc0a78159138213cc5b6859b00de0fcc7474085803a01c45358617133901c600e84bb172601c455381d100ca194408d849b0cde2e0c2f084a10b36270403f8ba7031616344ce83bf02b616ec5b68b57028e0f4486c407f8942127c44a8671136501c603284bb003a2e4c3378b830bc2)) (q (ReplayFast.packedGroup 6 0xc5cd801d00fe01c45e78abf000a0e8421481ae8007007403f800304462a02001c01d00fe2afc0d881e526362d8c343930f16f20d641dc81270086045404e8071006e2fc4001801d261e2de41b6814f02da4a045ee4003803a01fc5e78abf0936128424f88c3118e23fca848beb10321d543b48bbd077e14ac001859e835f2f742f18a80828304fc03780010bf101c600e807f157e00142ee844d1da252545cd8bf101222f740d78a81036204bc09f814116c608340388af716f21a1c17393848363007403f8cf1157d06be03f801d29fa2afa042d327090d01fe03f8085000a084c54781af1572177c2f28ab5155a08a45538469080a0ecc17941af810a084c547807f0ee608a4553407f80fe02160028239010a08940d7821314be0e8411484e8835f06bc2f681c6835f29e42f38bc8810b001411c8085042608a40e08429035d021600284f309e233c498c849b093a12ec0428f1d03623f9c07090a2810b4cf424d849d10c621bc27780eb24b248748ba8373010913c667881272a7a4cf42ee8093000213c2279c5dd19e205b499e953d2a56049c04984f180525554a7d84ba89d32e3c2f68a6a89871cdc2ba84fc8977126c24e869324b912960b8933d016302b40588028890b22d40a643df8d0a199c0ea88cd11fe542414b8825105a121211cc00504721774226949529fa2a242f3809117c908e62c680051da2089432f866d044a08e42ee8091089a4e6c3aa94fd14fa179453883a914e6158428f821514c64d6452f43a989d215b439685828473142ca7e8a84812311349cd866103aa16042f784f90122550c4248544838f177c53e41c195e2177c57541af9726177c5c740e38126071c75a803d005102161098ad480df1a0c2c0866103aa07ec1eb918f04ad01961578590800b01bc03281af038229f4002820f15e1001603281af038229f4037808501c600145db822907be2e4a002c44d0cda126c24f864b04722f844628561000a1a5c1d48bc884731134333866d112a126c2858ee711c22f245af811d04723dac7ae88c901fe3a5c5c941c1835e021403780e303820e84336889519e2045425281d3041e08e47688a78894b089452f41c180de08a40e043a993de26dc1f48522838306bc535822500dd06be0718cf100ca038c0d781c1010a01bc46283a90cda225424d8115026a12945c782390c123d72252c065035e0704042806f118a0ea4042889500de19b408a80e30c12231424d84a51eba08e431544a5880a110a1d4cb9317c2380458b41c1835e0214037866d112a038c03281c1172633c4a9e94fd022a2f2411c81d307522bc20e0c66d19e2045409a8131024e084c0e0816d06d9070624d84a115d619242cd89c313de1a5c2b181c0835f08a4037c0e300ca00745ee806f150206bc5cd821115ee54ac678953d024e0b9a0d7c01d01c602140328bdd003a01bc540877315ee19d40e9837f112a33c408a84a51df20682037c01d00de00741d081ae894b007424d84a1093e2f3c1df855c88872384127860910a6209a1dcc01d07aa0f3c540930f16f10eb6a84887909dd0e86341804108d20b3e99e8cf100024e62121c6670485096e78a82e6810b038c0328084844f05b4304813307d5057e2c48177025a512a042c085119a096c1134085810a113400e93ef02be2fc45e28be504b62e9c167821316050b3e3b986b12a7a0ee212dc01d04522fc20afc8ff2a121bcc1d082d1003a2f741098af0810b113400e849b0942127c28a815f010a089ca8488ff27de1d5440c83bf075a096c5ee8bc9059e2f82113c8e5119a2e9a042c15f003a110c4668bf117ee2f942b0800517ae160441785fd0b56089c54440058c96126c24f8085093612844dc89c50009110e0af844d003a542447f93ef0eaa20641d682d104b62bc410a8bdc875b14541df801d0936128424f8bf117ae2fdc167c5990ac21d744e3425b8de60e820afc515003a126c250849f137a142ca73824f11c21d541df8819059e16644e389bb0a46096c5ee815f17e10b3e5e4815f17ad096e2ac855b04b60a5c5f2425b82be2ebc30282ce82bf1e340fe40e381c62a9c00e8abf02be11a41098a8e82bf007455f80651572057c1078a3714b5057e00e8abf151e1dcc03fc22514b5019603f806502be2a9c12d8429151d096e03f815f154e096c03281d308862b1c2618159075a2a82221c07f02be2a9c2358a3700c90f6641d88cd09f5038e00e80e284b701fc00e8abf0c922ad40af8ed1154d090e342825a82bf007403f80e384522afa03fc06502be090c03f94fd077d01fe00e8bbd01c601fc5cd40e38cce007424d849f06fe52c49a58bcf022a129404e89c701c626ec2b2852b17d61d541ec407f803a2ef424d844319e204c4093807f03a63d7457b8233836a0db203fc1270262007403f8bf1046619cc57b82e7024108ce4e5801d094212742e0814f06da08ca221c667003a126c24f89b51382129422185250a5615943aa89bd17d5129600e849b0942045409a859b179d090e032815f048633c4335849b0942127408a8131026a049c1df8bb30b3627044e585c1029e0db41098ae4848701940c5856319e2045409a933d013a038c11482130486197a221c01d013a029c0f78449165d109e1ba81f8882754f435e43bf803a0efc5e7864f17790f664749508877f19243258bb28503) (q (ReplayFast.packedGroup 6 0x192c2b184491a4a0a8c0ea88a908c201bc3338cf1267a049c055802902e23c748c9885318aa11e41e0842d10c60b5c277406f8cfe19b4151931b06c2357431980ab005205c42ed80c71d19000634182dd000211cc167930280030b741d0849f05ba08a41128001118601bc1768c6880df089411488c505b6319a000c49f044a08a462182dd0d0600dc634800103f605dc0bd806f0cce4cf4a6180ab075d01be389806e80034be462f856308920344144825b05b60004a618c670b1214c43aa83ad1d1908b60af8f1506da0b9c0bd8257045a12ea12dc15f04b5127e16e82a302250dd60b68f1c82271cac210952b02da032c0b486bd02250b7616e93cd05ba4fb40b68609080e073403d86092a5605b41b3c683019623ec0b442dd8e821dcc613423b8cce048c11d82df29ea0b7484283671c021fc47968d13042636ea1b3c23b024633c4093837f05be23fc412858b210a282c202866726964c6ca7a80eb0882075405f826b0e4e025c35081230476199c9a5931b05be53d407590851416101422080bf04d628dc23382f70eaa0b7404c836704260dd2135c40519e2049c333934b002609ac05842df91ca048a13ac0a115e613bc35f85328477199c09182751df208ec293427582460b9476894c30cce3c149a582751bde14d447282dd093e50d404c427585ba048c22088e52596060c333934b1e0a0b946788ed10792530c47f918d05be091424a840310d2146413a8d131b0a366406284c68793006400681488587199c16143759d2635ac6958d6d118a00ca1b3c4f109563a1a16ec667024611a4a58953d03310426a9e86672962239476882e50212530c083911683331a1c4d284b88247066409182dd0422088ca6a8c2485bb048c0cc8d4b0416535463142d991ce0afa0ccc12303320fb416c821d0446303a16ccce5042e318a146c9610d59092e471847e846f112c9f741b589f213ba0ccc0690247092c0918e5f042214b41ba8d6901e24c6471394fd1d0633c4093844d03aa54f499e828d1c0e11cc0b1830f046e37ac05d8e3f036606d41978095079e10b44078198851b53f498c8e271d0633c4093866703aa54f499e83291e7a1af41b686871c7e025c0d981b5079e46040ccc2dd0331068e470844b0ed60a2c0ba8825034509961a082650519048e125821305b214ac114821f1a963394162844d03d6395c32483671cc62254727856302450a0e16e88ff09de1f542e14123a632385499e809d19e2049c22681eb2a7a199c1d98f3d26b20bcc34386bd06da376471882831bf2113c04b843506b20abc8c0868f0a51045e3c98ebb28660a5c1e48419108e045c12681228af305d408b45278a16149a23ac8250611092e296824b1cbe3a1c04c88c304220dd4678933d2a7a53f46b481271d0600dc74484751bd603c473d8f6326b2381a2aec0af0051092e29682130452087c6a58e6119ca00dc125855d26b237e22aec44d03d6395c6788127006e398ca9e933d08ea37647b180f11c9d11d605581688497092c73088c51cc50efe38e88770b490ece6788131077e4cf218bc68507650b0e2bc8475089a07547ba88cd0aba23fca848825105a1aec18b82c3270202841b48def073d157622688cd11fe4ecc1ab88250ab9160e226949507bd15e64668175078225f42aec317109a22ea2a2c6670473233411c410f9022043c2c5453f8ee21d9410d452d8a5631dc1118e5e8a5708a41f1c22518c5020e1f1824106be020c583424b9196232474540b381660bf2041c0831dee092c159812d0051148e34484770765128638c88608507128414142ab8e72101c155451f8426087c64645199b0a0cb46de43758452087467f42839b920ca46ec416388e60ac422482a302c608dc06483751e464c0a0b1c163024e0a0a27fc46911de544227cc8190b3d0a8e22482a289ef101451944f3918612fe3be8590818f20ec2ee80c688033a5c9aa840106a1037621f840501b90cf628684bf0d0a0926637864480070cf400140f7880a11a473588d90d1203dc51f80dfa12603a417980df049113c62b58ec889d31ce444540038006278a19ec00312010606a558180838310f40e040b7867a02da25dc5131e4112ae2b585631cf912a647785fa89430cbc560449f84260894612449d88d62364617449b8cb6185ca6743ed8cb2238c2d7400199e2000499e40d588d603521dfc0ab0d790ee6333823a81d31a1407443b3919a05d407442fd8cc614343ba853f0c8903a645e884705f901a647180e900d10dce478847e80b319f4234844111d612ac02c94ea86cf233c168434999e2049c99e953d046e02b41ba4239852e0f0205ac2b1016a0ce425441c791e24b2a0e0c34911de0fb2017c477270e235c01780c0829b15b427f401d829a1742001c003043e00720d8c367129906be3048587096a20c41ff824d10a6223206bc8531092086a03fc7551069007600e800300fe08745cd407f803a000c03f8217150101fe00e80030852081457b4071883a5202021c787079100163b888a6800701fc00e8abf000a0b140018af700860262002c07f003a000c57b8005008723941088b9a800b01c41df807f003a2ef40018af7179e2afc002804307be2fc2021c1d30942127c44a86b6800b54243aa88ff1032126c250849f136a2704295859f013a035a001c01d00fe2afc99e801d00fe) (ReplayFast.packedGroup 6 0x2a607680ae80ff02a40e88359036e287c03f8c7481db149c9c840af8342175c2188c6518f231cc623832b272202649f98565118600dc63d953d0cce33c40cc846f18b202bc07683cd1dd60f3c6278831048237da076d3c1081610bc627822d025a31dc076836c815f54f499e877d1316263c97f89091de21f3c63b8755015e0eb416b9170886310c42ebd35927e510c66328c3f086231e46398c470bae31ec46385d08baf4e4401b93f28bab301441f8c0e881f196420745d1814e1d5c2e88624881f464402c427984f2103c81786791ce2155a13cc1d508ce124c2488f8b186209e418f45d38066174630e8f2e8b8b238c12945c3983a231c61540c9856211b406444b19c16096425843eb980e318408f8c4a86cb0cb41b28c428583029c0528bfe847f1a2423b94691e2e3ba200ac447160e234c00a83e109f61d4442f82c1047e0fac37a8dc68a3311a42d443f9896a20c422388ad07f2207ca6d85188b8311a418b45bf88764b2a2ddc507134113a60aa883f1ddd06964ba8eee82ff111c41884b507ce0d7c3b38761131209ec27440fb8a3205fa041c8510106069407d806b168916ae1958cb281df1a2423b8f1728d204840eb8441002a27a400580ee83e70ad40f941539062054a2d4c6672a7a066467845a58772149a1bbc0cb06ed161e22083b08af354f4a078cf08ae71d9c3b0827a8ac3239484045478a8e232c4628c688a8f31f44648c66895308a461c4379868612a2044c08926b20de229bc3df2985094e2268667267a54f467893ef04a50e861d08ddf119637c21d0c8c9118a37721a0c3410f223df21bcc001011225449ca84671da2207c29b42b784c20a9a0f9c46d27a105de0bb88c9119635ca0bbcd4f118a354207ecc91118a324a044c08901fa0ada021c46b0d024e640bb804103ae110446980d513d207cc45e800b10b22174216810d06f2010c1a842b7856e02242a38225043e0e8460545478426089461042b7856e02242a38225043e0e8460045478426089460c44c78d16500215bc2b7098e022215bc2250a9e15cc11282b7118a158215bc66d0002151c15b8561843e304a15bc561056d15ce04488ef0002149ca6d8c268abb087c601454f843e30522a3c21f17fd0fd6230889507e914b67688be880d71c5c035451988422622288c8250435131e4728090898b030c7a040838892020a084c42902110ea630683a8816f51648864047808e02da257c8cd0af10b0e59382c2895b101c97942ab868e0aaa0d7c8e1035d1296193857282cf059c252449d918a131a00dc45d0035126632d8546834722b40d14117919e045a0d8c84b0361105e21d849c8037055400d430d8a160c32021c8cf0086111c24c823f0c6622843b3824d082e365a24cc447047e228a001c4af095a000a0fec8cd03f90fae22388371141097608d8e1281af10c424c40918cfe02443338cf12a7a542447f90810292503c379858907be144406b85da811300049f680890122199c99e8cf12a7a094e8408def029106de21c81d106b2131205bc0b71bfa0ccc6e140b7865a0c946ee409ba606108c04d83d6808f0cd4194832f1b9901161298047008a0e7a044c5a50c0a130c4a885a50c0a0fac33f80b70112161c6e9939910c6108420c8f8d05ad022605b80cb01124fb205bc1d70b4a18141f5867f000214b405b81212606108420c8423106215740db8f8d071e095c12e85132556223c9fd80bd03ca214c2e78518816f181433f84f71ba602dc31988630d7238121f5c0010a9e25442d2860522e205dc1f594c327d91576466886f10f615742e893fb0c665064a4388a68b4b000434588e10af64fb40ea85b90cce2334470867f0a5a15449e583ad0d7614622c3c86f110e175a2aec86f110e529a2a7c5b927d914de29b933c8a6718cc45145318c625182296c67f0aa2153ca5385110e2a4f8227cc64109f114ae9ff85d6817302e478543bb88060eea28cc74f0f4d019ea0580670bad13e6a0a842c89770acc25d44f78bb621b42e944f182da54ac12dc39704b5131e2b5853087d716041f544ab8c9a1924671449f8ed620d21f5c82f2af10e56345839487bf07647b34005889620b400241ef889200a4083813103dd0e562bd82fb257d0e3622492f486cb0ca419a8c48867715ac2b18e528513199c4298289078105f61f3817c85db0e54434838c815f02ac05742dd8fe215ea16bc2e70b123a32167c8530bad0a2642488630511001e2fa8006815f02bc12b409b8c6a026a144c53f09dd02de4968e8c816b02dc05a41df8c12201a037c17100dd041e055855c81930d94a4e40918bfa024200ec68308e64c0c9cc817701910006000868b003a147435788e5169614e200ec001020e00744a8833b08ce077a083c01d09ee084c11482db0002353c2b5844903d6352415192f90c1233c499e8127015600a41678eb1020e01dc14442cf9a8e1a2c6a2857b059d01be0b38028803b01bc172801c820f181c16b401d80de112400082dd0cfe2394768866719e24cf4a618a0b11fe125407f83c9281616240838869003a4e2216ed4e100dd0b5e01480771c3d0b3e2f58f18851321cc281406f80de00041098229089225440f582db1a9e23141ef8d5084b718241f5406f84520004109895100de35441518cf1267a049c055802902e2031e4278f1c80df084c97c82291a8e))))) (q (q (q (ReplayFast.packedGroup 6 0xdac1bd8384873714c49cc439384522d921c4c2291aa10b8e10f822919d503ee1b580fb05da4d641714383844a153a171c0fb05c5091610f8c8081f70dac1bd83f70d16421441880fb11ca09147bb8adf05222c7414981510af603d21bec21f013e324a1bdd35900990da60ac813a83e7076c0f943638cca1ac41d7429d8c9a192c60542599c1612c412c829d14290cae44384dc80f30d8c634406d84c601e40364327a426164c90d431d8cce460427742ed809a2544171c2e52729027e335856b013e3bc216ec8e907f108fe192942a842b1ce4449420f844a30aa09bcd1d0bd6346a06fc04d01be084c69140df81be013409b82e502fd079e7688cbe82ff084c10f8c82826f04dc10a8209263232ea09bcd2504424c6464140df809a037c691820f1881037e02680df044a306410482e518010426456817e81bf01344a8408399420cc46614057813e1bda026c04d0452015c04184291be5020e21493190105015e026805701be042410f8cb680af037c026822505ca015a06fc04d045208946214083843e32ea02bc21f1801013606f8057009a08a40418523118604dc16a840526a504de46181f703cd020e06f852300ae037c114804d000210a470d8e152a5e020c97c9361193604da0f3c2db010504de97c93611c22384c2b185df0d2e3cf44f68f131c19037e02b804d045204dc461823f03ce0b740418689261e28fc27d847701bd0b7621482d59c32231470d41e7918608a40f38e19118a00dc70d423f80ae08fc114804d0852020a11fc057026e230c0eb850b19e2199c16294e7057e4cf409385b9104a025ca95858b281904de09b80570452013411f82d501ee020a06fc40501bd0b5601b8136847f2fec09b41ed902a0da20f3c469080104de02b842900ae01341148e1b1b9e04dc0f38e18826f118409b821f1c2203c466441e7809a08a43438057043e3324678850b0cce539c22681270262104c0f6836d0226144c18e8d3e8107087c66440578452013402b808302133b44074c109003e530a048c8c519a5020e112855c80af0894625404d809a024423b83ff088e20c446680e911421bd402b8392809b024420b80910d1211dc0eb93ed024251a478b8445295e032c044838303ce01340418f15046a0e2416a823f07360bb443d84fa809b1a241ee8def0bee0f9c428804c835f11846748ca719c2231409bc32705c50246114832b043e10a404888c30d160ffc98c8ceb118a20c41bd93a1096a33a47a68ce119c622b466f8b11194e02f462284a7014e40e416e904c81234c64675866d06f633843258563012233a424e80230eaa294441c89c909e2338c34b85df19c902466708831088e0ffc47088ad035e04dc7a68ca7017a338c66f80a701210dee41884471dc614f41be8ce8865708a4195822b044a301c1bd8c6886fb1d5424e437b8cce3bfc7738755093a319a1b2c5df18190d8e37b8c528657077411593ec862f232c71742e38cda1df43ab8d5a85af0c8c2d542c1844a151a09dc83f0dee273c2ec413787fe1844419813b07ca224c446836322d1015e09b80568017075c23b80c109f604840059468852f19d40ac883f07550626008800d0311002e00583a6834b06944e7954a847318dc31e82390aa9069633884e882ab0e0c678401b8ce2006c41f8155034909e66c883591b3503ee220881f106203ea129c7550a79091633185608473121445e4045889a199c30f804483330abc191896f12d625544c682cd0b6e035a0cbc8e1021505fe470817e82170fcc41a85731c0501ae22b899080872334021404d88e24df4026806b118101fe1be9495262a10644ef8414808705d42258297062e08e42108043185a144445040438c661d9429f889b095e205a004c04300fe23c4a2d800881db0cb42c840af8cb6544a004c95f1da2016400480ed11d61964220867929d603fc24a8345015d03b61ed93050de61aec3bb8749260a0f6c412859500b223ac32c84410cf253ac07f80bf09220dec21286450b16091449640af97fa081460b400991d60f6c2e28a0b092a220400440a9a05e0f6c98286f311d6196422087270d761ddc04a80970e9209e2048c4a720a901fe021895f008601fc0488197008601fc04880a90cb2112c03488e302b608dc2a98c07114a312c63081bb014a1d54123907f1d5d02a6021807f012206640489359015208740348c00815302449ac836508a6148c32c844b00d2238c45280af232215943aa88c70efa048c3388a24812302a462f80ed183a31a433a8895283e15940e993eb0cb6112497a8927013a19e432d81d511c6056c0f080912a12530c63081230eaa042c327857f0b761912116cd3d0b1502a6054941f04220cd49f5865b0aa605442a285c311c6078450582e3184503b62a293ea80ff010c076807e836f4d6462140ed81da319c0ccc21d00d2304a076c0ed032f317c10e8069181503b633e865901da30e43ab8565014e10246349359188603bc461855304a6423484081bb180e31848888c4a81df15942e940ed866a01a447180bd058210249ac80af06a6231c82240af843a3052054c211184101fe02185c527d5010e05480ed08d202bc6399031088223a43218c47032e0c8461f82af008631ec44a84610b520ec40828c1118b2313c21c807e8087010c07740ed81521abc2d280ae815302bc05482db2721) (ReplayFast.packedGroup 6 0x57491d40b78eaa10d432485590a6a1a5c4f689ef13a6270c2ce8521010a0dc41b78f4f1ea20af48244085a2b20b2405b82af0109001e0a888e5000d04ae472868b0e5e21f4009857b05f63f42025c049001e03ec345829305222394220840502a20ec407a813b14f615ea011c64900960124472839500261b1c2208405001e03ec09582b907761cbc426885310aa3b5c96c816900464b943d98e20825703ec095416987761cbc42992d90046134c950404b8c9203ec007860900922394220840502720ae406f89e9009634dc1be8d3280473a4c34b89ed25fe084c011413b85221bf49d78189038904e602488e50882101405f412b843e325a085cc8d0bbe322a025c3b10095021664c8a471971012e1048cd3199633341b48cc680930124114800f009501f61098d4880db35240428d448093084c036807d267a0274678811529fa0124114800f1a9202140a881df1a1901b603e80fb008a0124114800f0246084c335933d013a33c408a94fd0c9635242b180850bbe15fc0a8869713da27bc4f992ff138624242ce881911fe13bca7388cd0eaa353c1c48ec5093a0ccc69283bf1a1a02040364049801e08a402482131a8d032e0b99310810b192c2ad84a70bd6020c4f786970c4618841854083936e270c251407f810a114476f406d87de0ada02bc44d045d012600780490452012e1098d1880930124162807c8093084c00782291a9e15ac19980fb1a5e10d403e94fd19e24cf4022844d1a92045409380b100920d4c69282af0a1a020c0258075144234ec1ac845900da3cd47988fc911fa03844ae805706021a14a11406d8c920ccc21a856d0a6a054429e85eb103216744e083a307020e22025c00f141d012603e933d19e2049c0588229001e53f46a480fb008a353c19993210cca075428680cf141e020c06582c70096054403f86690092549a025cd490096352c19e806d0712053c0b7813b1a7501fe99e8cf1024e02c4131807529fa35242b5807f2739032e99e8cf129fa35243248115089a15ac2b6853502a214f42f588190b3a270c4f786970586549a041c57d0afe34fc33f812280ff27cc484844d080e0d5c1df82a680fb003c1c2405b88c6117c6ff4057aa4e12fc6a840239a6e34e401180de80931e94a56403582960764a42400f8272003c5fd8035001e11dc02b805b0ab20bec3078049026a048488982f3288a14140f181ce809300d405e805700b60bec07d800f08ee048406880cb04a2183c17984ad00fa012202dc057001e00d4345935906a6011c02d40498b5a41dc024405b8c2211dc34488cd00fe13ec903827110e6140c2bd400f8852015c00781230bfe160402d406b86b20f3c94040518c220142007c06b00ae020c8898f8b03d6106c0958419026a19841bf93590972003c01e861107161c0c203887b10d224641a6832680d7087c035810b02733b4402b410b8452329a035c21f00ae3b4404180bd00d6015c07d839b11c2042c1718229112a338406d8cd5014e292c22e83591db253b407bcee51975020e02b8ec700d7015ca7e821f26b20134343930f01ee020c661847d00d610a4674408381ee00d49ac804d0d0e4c3c02b858d0272020c6528ca100d6061a041c4350ba232e404181e6827301343358cab197a335c199877d055e01ac2c884c519c103de11480f6806b015c28686870cba075c41786450272161401a8169081a4c0c20c8423273614d428741e783ce32ea0e1c639260504e609c8702835f3b4466a406b885e01ac11082d6833310bc0354083886a06641108082833308840358cc480af015c01b819882630d2423981d719e2199c187844d024e1c9c15a842d101e0a0c13a40e3802204c407181e88333015c0cc85b92a564cf422686670e4e025c67881272a7a4d640eb80fb0d0e0db48c0831d1a7e539c35d942912590666078805681af0abc191842f079e066406b8487131a20644e98ed309dd061e2148ca681ef10a467540db99d61bdc66a4057830e087c9ac804d00ae11dc0e180db17d20c0c0d788dd01ed06bea34814f038639ac091839307b219ac2ec89d5120e25dc4f889e7165a1a5a02bc187043e036c5f4822926b2015c214804d017a0b8c6708ca71976048c3368563188a029c21a81af08c20abca98952b02da335406183590b221de41bd85dd0bd62f342ba831a86f719b444a869713da05844708ed880af08a406d8be90852177c1718ce10ac61a1c987805680d70f3c03540db81b619240c340db843e036a0a6c6630ed215c4a8140db830e053423b81c306062fec06d43038bbe28dc09140db838639aca34814f01f6036c1cd81230cd60e4c1ec85d913aa241c4bb89f113ce1a5c2b58ce8829b05340c3c429074d0536214818702460534181872a829b061c091952b019603442868201008e0d4c0b695310d06198c1ef860906f617ac5e6807702990dee1c986090a56484c4f591a7224247641d2886f2421061e17181871e7a0dea1cdc22919910dee2ef80570726156437b883f149a241c2ec814f0ed20e6c181c4191dc1061e2ef85b305c61a1c9ac930f06a6011c02b83930ab21bdc41f8a4d120e1764331814f22e24e6418184191a7a061c76b839d01fe484207dc36b01f60dec176935912a10eb62f885e518c50dee98c837a875708a46a343a7843e08a467140578cd6015c1c9437b81f6)) (q (ReplayFast.packedGroup 6 0x52740f7834f04da034c2da409182d6527a026c5190016005c0268c688113005c16d80068017160c00593ed002e04ea03bc32f066a3482028c017009b0ecc003402b802e022400080068017307c112800b009a010c00b80fb000e084c60d400b91a611ac088844106d600ac112824300160cdc9c9400b86d6234c22080510b82002a028c1dd08d6077a015c4fb13d20354a34812100160434434949d05a63d1a00bc8c3002e00ac028807701223d9418b82d4812300ac03b809111920b8a048c02b00a201dc10f81c480ef0144109801711860244465807705a23dd469b4091842600ac00b88c300ee0b447ba8d2e80ef230c9ab802b002e01341c2405180ee3b9c028407780ee00ac77240778452014400b804d042600ac773821f190d01461148017022e00ac03b804d034608946258131043e014203bc2130056005c69c88c91a5d0146015801719922324669402b918600ac02881d9042601dc082816880ef0144172821303b200ac214821f01f90146109802b1da201dc048842901d200ac03b80508123005c69b88c51a7101de46193570426005c026821f04863212028c017043e0242015c8c307f2084c11280170056306c03b83790ab900ae10980170852380468440179186030400b802b00a20e8411b82c10226232c462821f01ca33aa089c02b002e030402883a1118608dc160821f037e039633388ff042654f4678933d01d605da028c017018200ac16080c10056005c109817711860144333844d11fe33c49f7811280a30144060802b118a0b8a028c017018200ac10981770576230c072821f037e199c47f8cf100a2044ea9e933d01d7049c0eb868706da104c08980972301039600b80c1005603944648da281cb08a4734407b8e5e101c134827b03c60f1c0dc82a68057089403d802b002e0304461868b01ca18b41099401118a083a072c02b01c901ee112802b043e01ea072c0170182062203dc0170182304c4628c148057005c1b588c30d16110401586672a124cf40758a3728e6119c505835101ca09ac2bd83b518621542015c213043e10a400b80c101f9005e461802b003e005c015836b11860bac12782db0b7208a4109807b02620d04686407b842608a4015824f0e524cf404e8cf111860afc04a95090ec21d5447f882d104a0baca7e844d002e0754060836b03d201ea043c435064a204a03dc11510321a543468693118601f41d5807b08f2453a03dd19303c6048c30c815c80a3101c0f58611026a0a048898419039e51140e18050802f00ac461801f0056230c34a947329b613fca8482bf2a7a02fc2c787f1002e021c17a8150803f007c15f402b837a030417188c9043e230c0158ca7051620940ba876b0e821ce41a383090ff900ae0de8ee5029a03040de82e31192087c67080a7057610d444a93ed070a1a5434688c3197631141578461032e0e9c343930f19aa0d6429487550eb21d0439c840700561824448889310760822015d3ed0e720e1405e82e3044a230c091883f0412228458e8419179a0bcc253802b00f641447c891552095082605e8693118620944168309100215d45e684a7209e219c82941bd888240c4060814d044a230c345821f04121abc1c18089180211a42308c0f0b0e3b442488c050baa30341e6868706b23bb40de42099186536c214853883db0fcc13d8aca83d333c434382bf2a7a4cf40938097022651320d7c6190985038ea95811302da038a0cbc435106a065c0d787552981079e7378f0a803f007c18641e387e609ec44840c191864d5c34a868d03b2045c4618229043e160c1c0951f00860e146748cbb017a338466a8047194e0304090835908b210d41578757014e1524765852883b3010c0ec41df946e4e520ecc8c326ae045c220937b06220d420e2c1bf118a33aa0dfcd05119233a20ded4d70bb102460488cd083230fac12e8119823204746714189986a231461b4169844a504c0b44187912a287a0b4c225185105762bf859d02a2271c25381bc80ef01dc0268c1a8277010c003413981120f8a09bc9a706c5016e22a805a8257089414e4111883e08e2064c1d9019103d6472840e81bf037c6fa407786d60bb2024c11103d9004e46183be801f01dc9848028800f012476882130026001c007804911de51cc1a58d06800f03d40098049001e039409b800681eb003c0098244810b1de402540138092021417b8013001e239451b8467042654243aa8d671a5212746888e011ac90216009800f0426087c645404b8a264fea009c0130092021402580bf91d2542430c873728e61fc427e404b8096021205bc7571045021600980e50091004e00780130bd60542009c013000f012400788e52a7a4cf48429509000e0b14700858f0fe23e2c04380f502a1001e02488e511fe33c407d8045087e101400780bf04d60e540df887d000d004e009804b809210140078adf0a71008e10990968027008c02488e5072a004c00781390e5e4b649508a4924ed008e02490850c120124011800f0272012c202812b0642182447284410c921a2c0a8851f076219ac2bf8007037e0a1c0dc85670d2e27bc4e1815d1032219c2cc8521094e02149c7857b1d22335a042c6490d2e27bc4e1868b080a1104472815d103214844e98a37089e0ec421a847b03161d54042813b016e15ea0aec8a303223f4209dd2c721fe) (q (ReplayFast.packedGroup 6 0xc3c23683f3000a011401080991186084468f8d6f00ee01e40b28261096e35642b4953d267a009c01480b1056a024c0368d5e80f3000468a4021849e1e44137872910aa1c6a002c0050005004e0018079000201440018d4d00f6004c02280211186002c175824f0b720d046d04021800238cc41f815906b219c437b8021052e29341e6830504aa241ca7e84b71cb23a647234013800201ec71983591a9a014400181a3016a02647328e511186159437b8021052e293c52883cd060a09544848935067233c499e845b024e041c073807500260aa203dc00100a2000c002804500fa2384a7389bd049e20b43b0807b1b4101f600080031a9a00146ed84630ce233c4a9e933d024e368400080cf1cca0ccc04c88c307e611b41308027096e00a405885a3056a39442b4806d816e0c7a028c00300a2000c036807982c604c2036c00100060b0c1088d7080b709fc04c40058cce0012028c0010586399a003c8e30781000ea628003000e4c6406f4007800601b4003842905ee0b940008e0f1a6a38b40628c3b0efa38aca3a834b1b21001e02d80370b66199c678953d267a53f41d9800700a1016e001931900b501b62c38f3d0006016c099815280b7000470b805780020f2a026c419186100ae0708fce800700ac001866719e253f499e953d000e000c2d9804d00a303c499e844d0cce1c9c04b8c3119e2049ca7e81d50d0e19142c58d3d0aad01361d98002805700dc001400781d6539a001c0072a0a0004026802b000501360269505000d0136000800700060844162850b137a0b6c6af8d630eaa347c0538e75035e255c7558d58800f000c00394c5000200ae1088d2c800f53140008003000e08446b780990652231c0cc8d4129fa4cf46788d63024e345401381070162347c7b18d5e804f0fcc0b7826700ea5402003c001000608440d58d708007001c00180271c0200ac97680478002361a015ccf1087e23a472288ff0142075499e950920e610b422792ed000223a4a848755267a3be41dc843f06d63804722809d06fe225405f8db71b6609e46bf8dad0c9e157c0434027800650b40078003800e19c400182c525f2097c00080471a9a37ec6ed800b1cca031415784f28007001c01394fd12be00046788115267a02743338671112a2e5c6a68e511bf639640e98463018a15fc32788e111fe542415f827f10321d540478ddb086a0c941578a1f059a0d741ad894f12a624c44ad89b3138a07d411f85090b3e055c3bf8002804f001ca6280010ce222546a68e511bf6002c73281d308c653f4678802711860cb42b28e59022a292c52894530afe193c4e189830eaa145c0da40278002002c73288c32821001e003802705ee1994a58812706fe16cc0ea8ef90056003a013c001000e19942d981d5089a009c73394fd203e33c4056812705b20004733802b8a1a19e42b78645045a1532013c057040e005e466800b80020262003c00b002e001c21f81d5267a33c4a9e88e91c0202ec47f8e45012a0284216846b25da008e0008dc0800f0004003895f1ccd001e1e98006802f0ee400094dd0be6399a005c00b0cce506c007c0010341002e005800129fa396424d8e5c8017002c0008353008e16e40078d511bfe399c72a8499018a392c2539094801f126c003400b8016003c000936119e2199ca378e8511d6282ca21400fa6c2160c72e400ba9c2002c00785831aa1003e6788115267a02743398007093205442f085831c6e37fc02d8e551cd20564062864f0aca129c0fa80831265002e9b0933d19e2199c04e80ab022a049c0f7800702de199c2bf85b303aa126433c823d02a239542af84a70bc2193c2cd89c71376369429283ef04ce141c12483c6800f00042c18e66800308a410f804d001e008c345800127224e5423486430696309a000c00f002e001ca3f8017000e009c026800f004600040a68ce08003005c00380010246013400780230d161474336800b0c96158c34b89ed0d0e4bfc98780da804f0004091804d001e008c2ef849f074d008e044802311d2007a011c089044a0b140158c5f047602244a882250cda002c00b864b0ac616a4237807914a2272434b85dd075a130c62e400f809a003c0138023272a4d641128c13180212743aa80510cc63c12028c01701a604ac04f8ed101a9008e214802300a205fc23381de80a3084c00b8007000232340a18ed10a5a042c04f4027801e0134072802726b2009c10982250206305a013c6670a32089410984c71832130424e400f809a005c0078ce927da001c028802701ed014632584ab28623382013c04d093a1d5400b93ed000e0004091844b013e177c9cd83a6801f08943368017267a54f4007895118ce009c11d813900021a0c00e80ad0952310c12b877d055e07ec06180ec804f08940078951036e08940078c67089a127401387550c9213bc4178c60804f16cc00b868b013e12741f48026801f33c408a933d013a54f4109866d002e001c9b0812725f20004055833b0476014464d80170016351c03e806d0bbe186434b89ed25fe3b141f9800e809b084c112800b009a0b8c60a8429192501360748213044a002c072804c81d3084c112800b18d201446a840e5802e538400340d58bce0d92069c2250056303a064c50d28110306470801e809b01346154005800a033433382b10892075423680c926fe) (ReplayFast.packedGroup 6 0x32407c412d8f524cf404e86672a7a33c4043800b11863bfc4d3812d0eaa4d641b680910efa03bc04780f9024602b412b416588de16a49c8806580ca04963d4801680cb0ccc3d4800b1186021c03282012a5654c40b680910186047c157877d094a16444ae862707ea096c0754065810e0ccc3d4800b1186048c0028671016a074409280eb26b202443be8065091a030ca96811e824b001405a80a30872021c33887a90016230c0929359012104964188447010e1744312825301f1021604282f509d60492047c11f010e069408b408585ea021427084c91ff502167f684d524a5006e047815b02ce00240b88d610036080c67b401b82d2394c220808f0cb202140b78e8102ce00240b1815302ca38f473e801b1cf105c6047816901ea394a0b7c08f02d2237c729416982ce00240b4820d1ac105a60b3800902d2086467b416980d2023a0b3d4d5011d059647193ee82c710fc0e341498b0216240a4415d91c6239407841598cfa055e32c869082a7238c8c840ff82b607840a440b78cfa238c32c86ab0c020fc407f841903fe150c268402f816e00bc0ae8c810cfa056408ec16302ba32041f680b6805f00bc47180b6805f02dc0ae8c810cfa423405b8601195a054c659815706d600bc65a80b702ba3204657816517fe051c08e801b194a03d465383d5118e43941f88c9482cb185c05b402f816e237c653802f02c7088c5ff402f82ba320401780b682bb05741088ca680930124322415d84162ffca3680b682b353ac65341579946056c05b415392be02da03cc0970a3201e2023c0470686054c244800a82a7054c23391d082a70d0c245800a829f025c1028078808f011c1a5800f067e054c07a814f205e320c33c94eb042e185c60c414f8cb24c144758345286a14d427a8def029d054e475847f0cf253ac10586170011053e1ed815b105e50b4a61414b8072430c25e41439186002a00fc8e9080a007a066c32d064a033209dd2f9272104e6033821d012d03a6277844d21064cf2042c0e9010a34dc09c80f51c3104e60428d3701d204e41f68c50827303a40428d3700d208646684085810a08146684001800209e2004c001001104d60008f3e8267000461f41318002372a095c0011a59049e0008c468243000466d411f800238ca08bc0011cb1044e0008cfe8223000472f410d80023a1a085c001191d041e0008d5e820b00046a04103800234d207ec0011add03ee0008c6481f3000472840f78002391a078c0011cc903b60008c4e81d7000470b40e9800238aa072c00118b103860008c7a81bf000463c40dd8002304206dc00118d903560008d1e81a700046f440cf8002376a066c0011bd9031e0008c32818b00046c840bf800235fa05dc0011b3502de0008cb0816b000467340b18002340a055c00119dd02860008cf4813f00046674099800233ea04bc001193902560008db2812700046604091800237ea047c0011cfd02260008d00810f00047334085800238ac32d820b18a2021c71486770c061aa44788084810f082c0028c50810b3864010820d18a1001e32c8006810709ec04840558ed6015439c834711c2201203fc0011bf6087466040758002336c10e8e3280d7000417f4055855601fc02a952b02460484a96834700f6016c03b84070e7201ac470800100aa048c02d80771c6620fc03d8e1719ce1ce4203808301e603e4073808511223e4c308861900ea16c472c811f20e902160428867051502160008739080e0d1ca1d8ed710c212843fe8341292e0a946fd808105c2408c5178e4709964092041c00100aa048c02d80771c6620fc03d83470e72000470b8ce70ede1dac24f844b05160ba43fe8e59104a511c08f8ed70296435a035c0010242087466d8ccf107e0f3c03588c3090647743b5828b10163b5c3fe406b800201ac0cc814f065207e42398cc080ff108c159842680fb0004139407b8482015402d851d07f620c44b88df705e501de0008d03043a399a02ac8e5169501460009566809b0c8c6384021809a0004002823b00420b1403d8098809b000402580050476182402d8667089a33c403e85b9091e01343938e6700fe00046a6867508c639446ed80991cca230c2b283330eae0214512404d800a08eca95804d0e55012e002823b0c120154000805b000a08ec333844d19e20ef499e809d00a254ac03e842b00fe0264461807b04221c9c68f8d711ac635bc03b8d5f009615943ab864f0ef24bc203fc6090886093c0d982ce80fb07f406388cd02ce39dc1da4051800233c4093933d000a08ec30485b9058a02c404c955510de014203dc1670c1219fc28682cf050a218c78e406f80023132036c0011ba9019e0008da080b7001411d8289000a08ec03382a3019a016a033c00504760a24002823b06ea01b43048067267901b6002823b054612ec02dc06f1e39015e0008dd080a305c478e4045885e01fa013c00100b5001698c80048043185c471828c800b000ca5c88e30007000400180050042037470b82db0262015a010c001000a000c04c935900ae239470b4005800a1e840014013880e0852002c001002601440018005004204c40228027049e0c543948264804f000404c88c3042201dc0cc8d4080430004002801300a2000c0b181a30132230c0108d6f1a820cd40cc40218422004a002c00100a2004c22b86710006)))) (q (q (ReplayFast.packedGroup 6 0x111c00682ef03e60f9c0bc8155003e4e42006c46f03ae0d7c014800d07c24e44678838701d100362238b07055a11bca98802900560044006953d2722024c00a90710b7e0114070832111860b7c03e8671097e030c98981f8805711bc343930306ee4e62014c0391e7a00e4014802b008e3cea015c02900724c649ac807e805300a400087a900160b7c01c9319088e0bbc196804100ea233441883ff00ee20fc0288031027225c411a839102520e5c1b6909b00a600aa018d31900021ea400583ff10da21ac09c82ef27fa0cb40408031004901461a9807b06a901062148039a632147402893190b0e1472014d319088e0d8401c83ff00821474009805106be05cc23290710b7e022c0a2804506a20a1c133829504fa032c014838f0b96171c0ed851311321912028c1490001010698c804080730bbc100851d07ee00e2026c4a7004900e60238ced00a1009602680390596351407b83ed009a00940dd404d80b2009402d804d042e036a026d46d11ca002c3d484411c8a0002012c039004a01340a885192a0a3922026c03901ee14640a84025804a00e40a480f6807300e40a883ed0072054423d8069037500e623d821d0072008402d40398446036a012c06902a1001601c81950295000e00187a912be0002001c95f0b0e2384001824f0e52030400282f10245000e28e800327220fcc3b0876708de05ac04183c5049a09a409c400391c226f400194dd0382019c13f40038b0e26f44708003114a1964033400380da2384035806f105a086c001804d0ff626f4012841b083211040388577272101c613d83f303da0f0c134834c80df23844de853b113e3d1c033406d80da19644de86310b0e04ba036c00311c201c4452404d91c201ac01287310e521ce410d8587009901ae41281b10c66227a026c79d069900964de88e100064fd43fe87390272000c47087fd0e521cc432c853b114a209443e841d04361d4c31d86a880071ea44af800100061ca439c87df049e4fd409c40038f52257c000858711c2000c4af87a9000226f4026806c800701cc3d4895f00021f649fa87670ec209ec3b58769021201ac47082f107e6048c4458003104a009405e80a301b201bc81d9043208240cc81e903700be134c8b040738f52257c00087d927ea03049c8406d80ce227a035c06b009b20b423a4031809a00c4039406b8fae26f447087a91e8e14ec44f800100cf18c40974025905a009202dc0ab0cb2238c02d8c8901ea16bc0dd405b8156196447193e91812016c1068cde80b702ac02cc65902a601640a8404d80e6132c26b91e6808b11047a5401f808e41c2009d47f001d000603e80890002002477180091df203ec009832f027604ca009c0091df203ec07680e50ed2004c06e82eb09de230c40c8d7d0089004e0048ef9043a03ea000c07d00260134000947f003d008e01180eb0866027a011c42f086e02d200fc07d00260134000805b02710006000812511d2110400f84051e4e053a00fc8e9003e1252000c0670642031405f80010176025421a80a7024a23a402382af08b201ac0ee80050cce542403c823b04ee1d540e98187004501ae214814e80cf0b7408c404d829a01f2009c07d029a101c009807d15be0134221851c809b048c002851c802701f4009840701a62fec47080d500ce048c002806b26b201fc02a804c80d703e410e80a0802723844188971002608d427681290465013603a807708ba2254091806b06b2013405a80cf01c6045a026c359027a02f4338845d112a087403683cf023a026476082af0c9e15fc02689850a2e411a06ac4070e724c52069c44106964ce2044c07d031602249c8818b0181028e09e80a301a5022603e88e9041601f41fc818b011211046aa8ef9042e03542348493069601e206ac0d50216040c082810702560abc19280a7086a542447f8cf106b20f443aa8819022a53fa044c3b903ee1aba03ec08901be0434002813700f9037e02e80fd026e0844078408981be085c1119401011214640784137801611ec0ae41358966047a097d391261e1472092c0210271046608c8139000a089c0914119a6321472051c0a701460282064c19102323322039d20900e647ca04dc57727ee50da02ec05d19e2010202ec0c90082026c033857900ce026c06491d70082017402080c90cce026c033868309ee18fc29b40c9808217f4341813f025e0b9c330814107ad017615f800a8083010409280a1029a04da020c09b00ce1a0c0eb81d12722085c9ac9531008211a4220800901da049c07280c30cc605341188437026a0d6406480df01c213e4196877d112a0ab402e41498f52003a09ec0a5014e00ba092c125026f019c0079390824b019c28a8009042e049405a846903e211041838078824b019c28a82230011026e17c809a8127024c10b812681c302c410b80e0813708ac033868303ae05f49c8815f024a04f41b682e702f6095c09b8513013600240f282230c8a172409693cb125a03c42ba8f0b0fba096407b412580ce33c49c84067aa56019c0b68609039a072401f836681c710dc0e882af01460584494824680cf18243b9840700ce146c071813880cf1cac20c860910d221bc0b685331d1901960408066803b01949c88165023e1ea4092808700ca03ec00588c303ae33c4a9e8667025a03ac21a84b3024600740a480910ba2) (q (ReplayFast.packedGroup 6 0x19403e800300c6051c01c801d006e01440c192cb087a023c04340278882009c01d8065002e124496584690305018e01d8065002e08ac2df8182804f00ec24a80030102005c023800f00fa553c03180ab004e023418c834500cf0274048882d0b421dda013c02700fa005c023800500b6051a031c49508ce0cfc5718491011a10ec062405f814a10fc1e48068807b025c0d48fa31f3601c47ce400180ba000201cc009010600e401e40598c8a4604033888a80af030c67e4055814e0154036807f245d015691180752439013e3e9809a808302fc01f9239017e0654a079142807b03047eb4039833a06a486e4025801206540d690cb001e00240d481951f2a06b486590c7004a4324014803901720e34a874039801206540d48f95218e023401c829f008201c48624039a04e03cc860402580da431200ac025002a062c01c807100aa48cca3591fb01ce42bc027803d01e6417202ac195033e031a01cc18b0072489c0ca819f00bd00e6a3591ed01ce429c027803d01e6414a012c015007201c403d8ff2802b4a9400a901900e649ea00ad2a50316023493d806d00b200548a68063030a3c2c882906f033e491414d80f32429005600a92d7031602340c68195220a4914a6c829b00c2485407390bc802b177400a802500ae4a92012c077010a496a00ac5dd002a0154037802500f2024a012d001004a496a037c18b011a0a8404a806f2466066c0d380c7a282061487c4095a44e066c0d3805fa26e0614877405583164a7c0639015011a0a7c1478299242249d48e6919f00da017c38692bd012a24dc98585cd124642e42a48054812b387444b80950576543a063d29f00e649d2003c70f000e277a062c1470009030e67c883f19b103060cf8f9e817f43f40cf923880b34a4c962807124d100d6004819f00b201c4874402180ba008401a405580aa4a1200dce5b009a006a000c1570001014e02980008137026c00040bd82b2000205dc0ff000102de05b8000800f001c00040b582020002059c5a7000102c629d8000815711fc00040a5a2d6000204ec3db000102667a2800081234c140004087a6d20002040c699000101f6305800080cb1804000405d8cf20002028c67d0001012e2b780008093238c000403b91e2000201bc6ab000100d6354800080671a8c00040298d3e0002011c65b0001008632c8000803b195c00040178c2e000200ac03b0001003e3098000801b15dc000400b909651e2000c003001e00dc000809126b202aa000c0ab000211dc019807d006e00040058419003a075c006836b005203ec0108565010203e430c805d0d0e198c24b850d075202cc43d9181006a01940e54001806e005408f807d003a075c006836b005203ec010800103a2008c0058017010e0174343803305be15944c380f9055a198c2868049293900ce03e8037003a112c0058087002a047c0eb800d005203ec01080010286017434382df0dee19c4525803312561d549cd8117048e027405282fd01f10036006803700162394075403788f600dc04c804b043a000201bc47b015500a610b8001004e085c000822300a201f40a180ab002a00dc096802880a3017400588e50155009e4728003004e0144005402791ca199c21f88a3004e282ca858494815f3e3c2d840ab8a3a00849f940a99faa3f6c03880aa802748d4009922880d33c2c0c74015802a02a200ec01d019d00560348014815b3f4c0ce90d881573f4c90e807b2445028e1118d9e802b14640108014814301c47d8409f842e088c67040838102020c00d40979f32436c03990d880b300240d4819f1fee43cc01f804e80ab4b8c03792ae808744d489f80731f6500e6800808924b500be4558e5c802701cc7f24001800200bc05093910a3a003404f80430142004c02c8120802702c405080b500260004017809700aa050c05140018002048401c80a981420166343812e8073028428e4001814202d41cc800100720cc4006809f00b202c40cc811300ba1472051c1990145029e91c921f00e248aa051c05d02250286001800e813300549c8404791ca011c001800a8117031c12580088027004c045405780ae01dc037927a80af4b5c038927480270fb49ac80030132004c02b807d065a024204cc07d019a0ccc0984095a0da01bc8294093a00240540378ff2811f00b473781808117008428e402589ca0092044c4e70049021627180248107157c01240818ad2009203fc4df004901ee26d802480f31364012407789ae009203ac4d3004901ce267802480e31334012406f89960092036c4c9004900c601883ea80d7062c4c940678b9e043a02dc15b00190166001801680a7146405781630305014623f80a8808f0dcc00440458e1e277c225853f101a228a020c19f032a433201cc7a9028500c60c580c8805743840ce8fe0805303ac0888135010d007e280808500490056006933d26b2005400f80ed001203ec056802911860afc0a1402980124be4099933d013a33c408a80d70b5211bc072401fa6b2005499e809d006e11341118087000601f4005801d0efa230c06792f901f203bc3aa805d0b524e6c11d846f011d00560488223024d0036014800d002a08ac9c880370002007c111812c803f199c77f933d03ae002418985350a5e03449e5940c802b00a400a400d8052003400ad3f305ca1aba006c35f0052) (ReplayFast.packedGroup 4 0x21c4013802b0b7a006486d402b8032438a013cfd50b7a3f8a009c0170012064c0ca818d001e004c00c80a88027004c86d4019801e005c03e94d9015e00fc00c80ba8047449403891288027437c03890d88017000c0118017001201ac005806500fa004c013854327b2016c1e440138016004643e80348017008c00580030066005c004800f00fa004443e88710026067c0d48fab1f363ea424080b119e2001c04f80b51f4a013401740138046002c00b8009001e004443e802b0066004c001806b012e21c4014808100fa02b40ce8597005a15043228045016100b67f180b51fbe22ac1118e5c802300f40ce819f0151002e0078065002e23d4008802d289e075c0058543004f00a4040803300ca01f402c400b80ca005c00788f5005a075c008944f082211bc0468029010201f4147800b0a86152a011c017001e019401188f5017a00b2011c023001e007c43e8017004e00e401ac01700fa016c04c8146804f007c441804e8047007c43e80b08007000c013801f10fa0272001d4a3001e005c04680352a9e01f40018345067e0c6402d802303ce017404380668047008c02f4035804e00ec00b8065008e003c03e805300d2018c0a3806d00a20edc24a803700060074041808d053e015401a804080db00b447a4069802e014c013803b001e))) (q (ReplayFast.packedGroup 3 0x43b2008c01121ee3e7404490e6802306747ff85971fcd003610b80568017000c440809c80133e8c0388f9a800f000c4408034800b000c007801700fa02341fe80068007000c0258003000a220c0554007879216c2002c01f000a000c03080b2800b005c0078f0b000600749d840038002002c00b8009001e004c00180050032001c0119126800f00240cf8024800b010c00281a901423eba002d12700f63eb2001c013002e0024006800b0006004400240038006005c0048033001e01f4046829f000e067c0088024800f44bc892911f0906006c3df87b72256001c8964013800601940918017001206340ca81930026) (q (ReplayFast.packedGroup 2 0x14201800927d60e341cf804b2a1d0026001800f002e001c05b808c800f000c44080990006005c003804727d602dc0454007800e000c44088751112003c032801700fa005400593eb065600341f383f10026002400880a28027088c018400d8246003400880090236088c675883f19a90026004807300f6) (ReplayFast.packedGroup 0 0x92008400080290006003c00b8007011a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35500 : (runProg 6 (evenMask 217) (s35500,get4 s35500 0) p35500).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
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
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [12] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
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
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h72 h80 h98 h99 h103 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s35500 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2890,(R Z6854 u99 99),(R u1 Z3 1)⟩,⟨Z776,Z3774,Z7661,Z776⟩,⟨Z1456,Z4907,Z1456,Z1456⟩,⟨(R u124 Z2274 124),Z5546,(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨Z187,(R u124 Z3094 124),Z7084,Z187⟩,⟨Z1018,Z4103,(R Z7761 u98 98),Z1018⟩,⟨(R u16 Z1625 16),Z5058,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2420 109),Z5813,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u8 Z376 8),Z3325,Z7275,(R u8 Z376 8)⟩,⟨Z1172,Z4250,Z1172,Z1172⟩,⟨(R (R Z1867 u98 98) u99 99),Z5183,(R (R Z1867 u98 98) u99 99),(R (R Z1867 u98 98) u99 99)⟩,⟨(R u49 Z2579 49),Z6262,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z560,Z3591,(R Z7531 u99 99),Z560⟩,⟨Z1345,Z4514,Z1345,Z1345⟩,⟨(R u109 Z2110 109),(R Z5323 u20 20),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2809,Z6630,Z2809,Z2809⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z2970 u60 60),Z6887,(R u65 Z29 65)⟩,⟨(R u16 Z793 16),Z3824,(R Z7690 u98 98),(R u16 Z793 16)⟩,⟨(R u93 Z1489 93),Z4928,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2302 45),Z5613,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z257,(R u126 (R Z3206 u125 125) 126),Z7127,Z257⟩,⟨Z1035,Z4143,(R Z7781 u99 99),Z1035⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5088,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2475,(R Z5994 u99 99),Z2475,Z2475⟩⟩,⟨⟨Z480,Z3422,Z7336,Z480⟩,⟨Z1201,Z4316,Z1201,Z1201⟩,⟨Z1943,Z5218,Z1943,Z1943⟩,⟨(R (R Z2650 u20 20) u60 60),Z6418,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u16 Z578 16),Z3642,Z7551,(R u16 Z578 16)⟩,⟨Z1370,Z4539,Z1370,Z1370⟩,⟨Z2162,(R Z5368 u20 20),Z2162,Z2162⟩,⟨Z2831,Z6757,Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3020 u60 60),Z6976,(R u65 Z64 65)⟩,⟨Z920,Z3866,Z7714,Z920⟩,⟨(R u126 (R u93 Z1530 93) 126),Z4966,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2324 109),Z5698,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z299 u72 72),(R Z3263 u125 125),Z7176,(R Z299 u72 72)⟩,⟨Z1108,Z4172,Z7803,Z1108⟩,⟨(R Z1788 u39 39),Z5110,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2509 113),Z6057,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z504,Z3496,(R Z7368 u99 99),Z504⟩,⟨Z1234,Z4380,Z1234,Z1234⟩,⟨(R u103 Z2006 103),Z5253,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2681,Z6486,Z2681,Z2681⟩⟩,⟨⟨Z607,Z3707,Z7607,Z607⟩,⟨Z1407,Z4607,Z1407,Z1407⟩,⟨Z2211,(R Z5411 u20 20),Z2211,Z2211⟩,⟨Z2856,(R Z6809 u99 99),Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3051,Z7009,(R u65 Z115 65)⟩,⟨Z967,Z4056,(R Z7742 u98 98),Z967⟩,⟨(R u29 Z1568 29),Z5005,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2362 109),Z5739,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R u126 (R u124 Z3301 124) 126),Z7245,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1140,Z4215,Z7826,Z1140⟩,⟨Z1831,Z5139,Z1831,Z1831⟩,⟨(R u49 Z2525 49),(R Z6130 u98 98),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z537,Z3542,Z7504,Z537⟩,⟨(R u93 Z1286 93),Z4450,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2044,Z5281,Z2044,Z2044⟩,⟨(R u126 Z2762 126),(R Z6543 u98 98),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z696,Z3733,(R (R Z7643 u98 98) u99 99),Z696⟩,⟨Z1440,Z4679,Z1440,Z1440⟩,⟨Z2244,Z5464,Z2244,Z2244⟩,⟨Z2874,Z6836,Z2874,Z2874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u49 Z2895 49),Z6858,(R u1 Z12 1)⟩,⟨(R u16 Z781 16),Z3797,Z7667,(R u16 Z781 16)⟩,⟨(R u29 Z1468 29),Z4911,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 Z2278 124),Z5577,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨Z191,(R u124 Z3098 124),Z7088,Z191⟩,⟨Z1022,Z4119,(R Z7767 u98 98),Z1022⟩,⟨Z1647,Z5063,Z1647,Z1647⟩,⟨(R u109 Z2424 109),Z5856,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u65 Z440 65),Z3335,Z7291,(R u65 Z440 65)⟩,⟨Z1180,(R Z4256 u20 20),Z1180,Z1180⟩,⟨(R u45 Z1879 45),(R Z5195 u20 20),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2589 49),Z6350,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z564,Z3613,(R Z7538 u99 99),Z564⟩,⟨Z1350,Z4519,Z1350,Z1350⟩,⟨(R u109 Z2122 109),(R Z5341 u20 20),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2816 103),Z6654,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u126 Z2978 126),(R Z6907 u98 98),(R u65 Z34 65)⟩,⟨(R u16 (R u8 Z797 8) 16),Z3829,(R Z7696 u98 98),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1494 93),Z4933,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2306 45),Z5639,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z267,Z3211,(R Z7136 u98 98),Z267⟩,⟨Z1040,Z4148,(R Z7788 u99 99),Z1040⟩,⟨Z1725,Z5092,Z1725,Z1725⟩,⟨(R Z2484 u80 80),Z6003,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z488,Z3451,Z7347,Z488⟩,⟨(R u8 Z1209 8),Z4336,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1948,Z5228,Z1948,Z1948⟩,⟨(R u124 Z2659 124),Z6442,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u16 Z582 16),Z3649,Z7576,(R u16 Z582 16)⟩,⟨Z1383,Z4552,Z1383,Z1383⟩,⟨(R Z2184 u98 98),(R Z5375 u20 20),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2840,Z6762,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R u124 Z3028 124),Z6991,(R Z87 u98 98)⟩,⟨Z925,Z3881,Z7726,Z925⟩,⟨(R u93 Z1534 93),Z4975,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2330 45),Z5713,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z340,Z3274,Z7180,Z340⟩,⟨Z1117,Z4188,Z7808,Z1117⟩,⟨Z1819,Z5116,Z1819,Z1819⟩,⟨(R u113 Z2513 113),Z6070,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z509,Z3503,Z7377,Z509⟩,⟨Z1242,Z4402,Z1242,Z1242⟩,⟨(R u103 Z2013 103),Z5261,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2708 113),Z6502,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z614 u80 80),Z3713,Z7614,(R Z614 u80 80)⟩,⟨Z1411,Z4651,Z1411,Z1411⟩,⟨Z2219,Z5425,Z2219,Z2219⟩,⟨Z2860,Z6821,Z2860,Z2860⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u124 Z3082 124),Z7015,(R u65 Z126 65)⟩,⟨Z971,Z4075,(R Z7746 u98 98),Z971⟩,⟨(R u93 Z1582 93),Z5011,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2382,Z5749,Z2382,Z2382⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R u126 Z3305 126),(R Z7249 u98 98),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1145,Z4226,Z7835,Z1145⟩,⟨Z1835,Z5144,Z1835,Z1835⟩,⟨(R u49 Z2530 49),Z6182,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z543,Z3551,(R Z7513 u99 99),Z543⟩,⟨Z1304,Z4467,Z1304,Z1304⟩,⟨(R u8 Z2049 8),Z5298,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u126 Z2774 126),(R Z6561 u98 98),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R Z719 u80 80),Z3739,(R Z7647 u98 98),(R Z719 u80 80)⟩,⟨Z1444,Z4694,Z1444,Z1444⟩,⟨Z2251,Z5476,Z2251,Z2251⟩,⟨Z2878,(R Z6840 u98 98),Z2878,Z2878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u113 Z2933 113),Z6865,(R u65 Z21 65)⟩,⟨(R u16 (R u8 Z785 8) 16),Z3811,Z7671,(R u16 (R u8 Z785 8) 16)⟩,⟨(R u29 Z1474 29),Z4916,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 Z2284 124),Z5599,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨(R u1 Z195 1),(R u124 Z3103 124),Z7100,(R u1 Z195 1)⟩,⟨Z1027,Z4124,(R Z7773 u99 99),Z1027⟩,⟨(R Z1655 u80 80),Z5069,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u16 Z2453 16),Z5958,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R u65 Z452 65),Z3357,(R Z7311 u99 99),(R u65 Z452 65)⟩,⟨Z1190,(R Z4272 u20 20),Z1190,Z1190⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5201 u20 20),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2603 113),Z6370,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z569,Z3619,Z7543,Z569⟩,⟨Z1356,Z4528,Z1356,Z1356⟩,⟨Z2150,(R Z5347 u20 20),Z2150,Z2150⟩,⟨Z2820,(R Z6721 u98 98),Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u126 (R u124 Z2985 124) 126),Z6951,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3847,(R Z7700 u99 99),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1502 29),(R Z4945 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2313 109),Z5657,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z291,Z3235,(R Z7144 u99 99),Z291⟩,⟨(R u93 Z1070 93),Z4155,(R Z7793 u99 99),(R u93 Z1070 93)⟩,⟨Z1733,Z5097,Z1733,Z1733⟩,⟨(R u49 Z2490 49),Z6018,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z496,Z3460,(R (R Z7353 u98 98) u99 99),Z496⟩,⟨Z1216,Z4352,Z1216,Z1216⟩,⟨Z1964,Z5237,Z1964,Z1964⟩,⟨(R u124 Z2665 124),Z6461,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z593,Z3656,(R Z7589 u98 98),Z593⟩,⟨Z1390,Z4588,Z1390,Z1390⟩,⟨(R Z2188 u98 98),(R Z5383 u20 20),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2845,(R Z6770 u99 99),Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u124 Z3032 124),(R Z6995 u98 98),(R u1 Z91 1)⟩,⟨Z933,Z3885,(R (R Z7734 u98 98) u99 99),Z933⟩,⟨(R u29 Z1554 29),Z4987,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2336 45),Z5720,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u103 Z344 103),(R u126 Z3293 126),Z7207,(R u103 Z344 103)⟩,⟨Z1124,Z4199,Z7818,Z1124⟩,⟨Z1823,Z5123,Z1823,Z1823⟩,⟨(R u113 Z2517 113),Z6081,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z518,Z3528,Z7393,Z518⟩,⟨(R Z1250 u72 72),Z4420,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u103 (R Z2026 u99 99) 103),Z5267,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨(R u113 Z2720 113),Z6531,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3721,Z7625,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1416,Z4656,Z1416,Z1416⟩,⟨(R Z2236 u99 99),Z5434,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2866,Z6828,Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(R u124 Z3086 124),Z7029,(R u8 Z159 8)⟩,⟨Z981,Z4083,(R Z7750 u98 98),Z981⟩,⟨(R u93 Z1592 93),Z5020,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2394 45),Z5774,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u8 Z366 8),(R u124 Z3309 124),(R Z7256 u98 98),(R u8 Z366 8)⟩,⟨Z1154,Z4231,Z7848,Z1154⟩,⟨Z1839,Z5153,Z1839,Z1839⟩,⟨(R u113 Z2552 113),Z6210,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z547,Z3572,Z7520,Z547⟩,⟨Z1321,Z4474,Z1321,Z1321⟩,⟨(R u103 Z2059 103),Z5306,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u126 Z2778 126),(R Z6574 u99 99),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z724,Z3760,(R Z7652 u99 99),Z724⟩,⟨(R u124 Z1448 124),Z4707,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2260,Z5505,Z2260,Z2260⟩,⟨Z2882,(R Z6845 u98 98),Z2882,Z2882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2946,Z6872,(R u65 Z25 65)⟩,⟨(R u16 Z789 16),Z3818,Z7684,(R u16 Z789 16)⟩,⟨(R u93 Z1484 93),Z4923,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2288 124),Z5604,(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨(R u65 Z232 65),(R u126 Z3196 126),Z7114,(R u65 Z232 65)⟩,⟨Z1031,Z4132,(R Z7777 u99 99),Z1031⟩,⟨Z1659,(R Z5076 u20 20),Z1659,Z1659⟩,⟨Z2466,Z5978,Z2466,Z2466⟩⟩,⟨⟨Z471,Z3395,Z7318,Z471⟩,⟨Z1197,(R Z4292 u20 20),Z1197,Z1197⟩,⟨Z1931,Z5211,Z1931,Z1931⟩,⟨(R u113 Z2616 113),Z6402,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z574,Z3635,Z7547,Z574⟩,⟨Z1360,Z4534,Z1360,Z1360⟩,⟨Z2157,(R Z5357 u20 20),Z2157,Z2157⟩,⟨(R u103 Z2827 103),Z6753,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u126 Z2991 126),(R Z6972 u98 98),(R u1 Z44 1)⟩,⟨(R Z904 u20 20),Z3855,Z7706,(R Z904 u20 20)⟩,⟨(R u29 Z1508 29),Z4955,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2318 109),Z5666,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z295 u72 72),(R Z3258 u125 125),Z7156,(R Z295 u72 72)⟩,⟨Z1091,Z4167,Z7799,Z1091⟩,⟨Z1737,Z5103,Z1737,Z1737⟩,⟨(R u49 Z2505 49),Z6034,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z500,Z3489,(R Z7361 u98 98),Z500⟩,⟨Z1228,Z4371,Z1228,Z1228⟩,⟨(R Z1971 u98 98),Z5246,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u124 Z2672 124),Z6470,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z600,Z3674,(R Z7598 u99 99),Z600⟩,⟨Z1395,Z4600,Z1395,Z1395⟩,⟨Z2199,(R Z5399 u20 20),Z2199,Z2199⟩,⟨Z2851,Z6798,Z2851,Z2851⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3037,(R Z7002 u99 99),(R u1 Z101 1)⟩,⟨(R Z958 u20 20),Z4050,(R (R Z7738 u98 98) u99 99),(R Z958 u20 20)⟩,⟨(R u29 Z1564 29),Z4997,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z5733,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R u8 Z354 8),(R u124 Z3297 124),(R Z7238 u98 98),(R u8 Z354 8)⟩,⟨Z1133,Z4210,Z7822,Z1133⟩,⟨Z1827,Z5131,Z1827,Z1827⟩,⟨(R u113 Z2521 113),Z6097,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z531,Z3534,Z7500,Z531⟩,⟨(R u29 Z1255 29),Z4428,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2030,Z5272,Z2030,Z2030⟩,⟨Z2753,(R Z6538 u98 98),Z2753,Z2753⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3726,Z7636,(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1436 u60 60),Z4672,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R Z2240 u99 99),Z5458,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z2870,Z6832,Z2870,Z2870⟩⟩⟩,⟨⟨⟨Z177,(R u124 Z3090 124),Z7056,Z177⟩,⟨Z986,Z4095,(R Z7756 u98 98),Z986⟩,⟨Z1604,Z5047,Z1604,Z1604⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5798,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3319,(R Z7263 u99 99),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1166,Z4236,Z1166,Z1166⟩,⟨Z1863,Z5172,Z1863,Z1863⟩,⟨Z2575,Z6246,Z2575,Z2575⟩⟩,⟨⟨Z555,Z3581,(R Z7524 u98 98),Z555⟩,⟨Z1330,Z4495,Z1330,Z1330⟩,⟨Z2070,(R Z5316 u20 20),Z2070,Z2070⟩,⟨Z2787,Z6610,Z2787,Z2787⟩⟩,⟨⟨(R Z771 u80 80),Z3765,(R Z7657 u99 99),(R Z771 u80 80)⟩,⟨(R u124 Z1452 124),Z4720,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2267 u60 60),Z5536,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z2886,(R Z6849 u99 99),Z2886,Z2886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2891,(R Z6855 u99 99),(R u1 Z5 1)⟩,⟨(R u16 Z778 16),Z3793,Z7662,(R u16 Z778 16)⟩,⟨(R u124 Z1457 124),Z4908,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2275,Z5547,Z2275,Z2275⟩⟩,⟨⟨(R Z188 u72 72),(R u124 Z3095 124),(R Z7085 u98 98),(R Z188 u72 72)⟩,⟨Z1019,Z4104,(R Z7762 u98 98),Z1019⟩,⟨(R u16 Z1626 16),Z5059,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u109 Z2421 109),Z5838,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z406,Z3326,Z7277,Z406⟩,⟨Z1175,Z4251,Z1175,Z1175⟩,⟨(R (R Z1868 u98 98) u99 99),Z5186,(R (R Z1868 u98 98) u99 99),(R (R Z1868 u98 98) u99 99)⟩,⟨(R u49 Z2586 49),Z6266,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z561,Z3594,(R Z7532 u99 99),Z561⟩,⟨Z1347,Z4515,Z1347,Z1347⟩,⟨(R u109 Z2115 109),(R Z5329 u20 20),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2810 u39 39),Z6631,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z2972 u60 60) u62 62),(R Z6891 u98 98),(R u65 Z30 65)⟩,⟨(R u16 (R u8 Z794 8) 16),Z3825,(R Z7691 u98 98),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u93 Z1490 93),Z4930,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2303 45),Z5633,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u8 Z261 8),(R u126 (R Z3207 u125 125) 126),(R (R Z7128 u98 98) u99 99),(R u8 Z261 8)⟩,⟨Z1036,Z4144,(R Z7782 u99 99),Z1036⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5089,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2478,Z5998,Z2478,Z2478⟩⟩,⟨⟨Z481,Z3424,Z7341,Z481⟩,⟨Z1203,Z4328,Z1203,Z1203⟩,⟨Z1945,Z5222,Z1945,Z1945⟩,⟨(R Z2651 u20 20),Z6422,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z579,Z3644,Z7559,Z579⟩,⟨Z1375,Z4540,Z1375,Z1375⟩,⟨Z2172,(R Z5369 u20 20),Z2172,Z2172⟩,⟨(R u103 Z2832 103),Z6758,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3021 u60 60),Z6980,(R u65 Z66 65)⟩,⟨Z921,Z3868,Z7717,Z921⟩,⟨(R u93 Z1531 93),Z4968,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2326 109),Z5701,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z300,Z3264,Z7177,Z300⟩,⟨Z1111,Z4175,Z7804,Z1111⟩,⟨Z1789,Z5111,Z1789,Z1789⟩,⟨(R u113 Z2510 113),Z6058,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z506,Z3498,Z7371,Z506⟩,⟨Z1236,Z4383,Z1236,Z1236⟩,⟨(R u103 Z2007 103),Z5254,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u49 Z2682 49),Z6489,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z611,Z3708,Z7611,Z611⟩,⟨Z1408,Z4608,Z1408,Z1408⟩,⟨Z2212,Z5420,Z2212,Z2212⟩,⟨Z2857,Z6811,Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u124 Z3079 124),Z7010,(R u65 Z116 65)⟩,⟨Z968,Z4067,(R Z7743 u98 98),Z968⟩,⟨(R u29 Z1569 29),Z5006,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z5742,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R u8 Z359 8),(R u126 (R u124 Z3302 124) 126),Z7246,(R u8 Z359 8)⟩,⟨Z1142,Z4216,Z7828,Z1142⟩,⟨Z1832,Z5141,Z1832,Z1832⟩,⟨(R u49 Z2526 49),Z6138,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z539,Z3545,Z7505,Z539⟩,⟨(R u93 Z1287 93),Z4451,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2045 8),Z5293,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u126 Z2768 126),(R Z6546 u98 98),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z714,Z3735,(R Z7644 u98 98),Z714⟩,⟨Z1441,Z4680,Z1441,Z1441⟩,⟨Z2246,Z5468,Z2246,Z2246⟩,⟨Z2875,Z6837,Z2875,Z2875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u113 Z2921 113),Z6862,(R u1 Z18 1)⟩,⟨(R u16 (R u8 Z782 8) 16),Z3799,Z7668,(R u16 (R u8 Z782 8) 16)⟩,⟨(R u29 Z1469 29),Z4912,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u124 Z2280 124),Z5580,(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨(R Z192 u72 72),(R u124 Z3100 124),Z7089,(R Z192 u72 72)⟩,⟨Z1023,Z4120,(R Z7769 u99 99),Z1023⟩,⟨Z1650,Z5066,Z1650,Z1650⟩,⟨Z2435,Z5859,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z441 65),Z3339,Z7308,(R u65 Z441 65)⟩,⟨Z1181,(R Z4258 u20 20),Z1181,Z1181⟩,⟨(R Z1894 u39 39),(R Z5196 u20 20),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2590 49),Z6354,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z565,Z3614,Z7539,Z565⟩,⟨Z1353,Z4520,Z1353,Z1353⟩,⟨Z2133,(R Z5342 u20 20),Z2133,Z2133⟩,⟨Z2817,Z6674,Z2817,Z2817⟩⟩⟩,⟨⟨⟨Z35,(R u126 Z2979 126),(R Z6908 u99 99),Z35⟩,⟨(R u49 (R u1 Z840 1) 49),Z3830,(R Z7697 u99 99),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1496 93),Z4936,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2308 45),Z5643,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z281,Z3216,(R Z7138 u99 99),Z281⟩,⟨Z1041,Z4150,(R Z7789 u99 99),Z1041⟩,⟨Z1727,Z5093,Z1727,Z1727⟩,⟨(R Z2485 u80 80),Z6006,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z489,Z3452,Z7348,Z489⟩,⟨Z1210,Z4348,Z1210,Z1210⟩,⟨Z1949,Z5229,Z1949,Z1949⟩,⟨Z2660,Z6450,Z2660,Z2660⟩⟩,⟨⟨(R u16 Z583 16),Z3651,Z7581,(R u16 Z583 16)⟩,⟨Z1386,Z4556,Z1386,Z1386⟩,⟨Z2185,(R Z5376 u20 20),Z2185,Z2185⟩,⟨Z2841,Z6763,Z2841,Z2841⟩⟩⟩,⟨⟨⟨Z88,(R u124 Z3029 124),(R (R Z6992 u98 98) u99 99),Z88⟩,⟨Z926,Z3882,Z7729,Z926⟩,⟨(R u126 (R u93 Z1535 93) 126),Z4980,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2331 45),Z5716,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u103 Z341 103),Z3284,Z7181,(R u103 Z341 103)⟩,⟨Z1118,(R Z4192 u20 20),Z7810,Z1118⟩,⟨Z1820,Z5120,Z1820,Z1820⟩,⟨(R u113 Z2514 113),Z6071,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z510,Z3505,Z7380,Z510⟩,⟨Z1245,Z4404,Z1245,Z1245⟩,⟨(R u103 Z2023 103),Z5262,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u113 Z2713 113),Z6514,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z615,Z3716,Z7615,Z615⟩,⟨Z1412,Z4652,Z1412,Z1412⟩,⟨Z2221,Z5426,Z2221,Z2221⟩,⟨Z2861,Z6822,Z2861,Z2861⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u124 Z3083 124),Z7016,(R u65 Z128 65)⟩,⟨Z972,Z4079,(R Z7747 u98 98),Z972⟩,⟨(R u93 Z1583 93),Z5015,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2383 45),Z5756,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u8 Z363 8),(R u126 Z3306 126),(R Z7250 u98 98),(R u8 Z363 8)⟩,⟨Z1146,Z4227,Z7844,Z1146⟩,⟨Z1836,Z5147,Z1836,Z1836⟩,⟨(R u49 Z2531 49),Z6186,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z544,Z3564,Z7514,Z544⟩,⟨Z1307,Z4468,Z1307,Z1307⟩,⟨(R u8 Z2050 8),Z5299,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u126 Z2775 126),(R Z6565 u98 98),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R Z720 u80 80),Z3756,(R Z7649 u98 98),(R Z720 u80 80)⟩,⟨Z1445,Z4695,Z1445,Z1445⟩,⟨Z2253,Z5494,Z2253,Z2253⟩,⟨Z2879,(R Z6841 u98 98),Z2879,Z2879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u113 Z2934 113),Z6866,(R u65 Z22 65)⟩,⟨(R u16 (R u8 Z786 8) 16),Z3813,Z7672,(R u16 (R u8 Z786 8) 16)⟩,⟨(R u29 Z1475 29),Z4917,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u124 Z2285 124),Z5601,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨(R u65 Z221 65),(R u124 Z3104 124),Z7107,(R u65 Z221 65)⟩,⟨Z1028,(R Z4126 u20 20),(R Z7774 u99 99),Z1028⟩,⟨(R Z1656 u80 80),Z5072,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u16 Z2454 16),Z5962,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨Z455,Z3359,Z7312,Z455⟩,⟨Z1193,(R Z4276 u20 20),Z1193,Z1193⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5202 u20 20),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2605 113),Z6378,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 Z570 16),Z3620,Z7544,(R u16 Z570 16)⟩,⟨Z1357,Z4531,Z1357,Z1357⟩,⟨Z2151,(R Z5348 u20 20),Z2151,Z2151⟩,⟨(R u103 Z2821 103),Z6746,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z2988 124),Z6959,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z3850,(R Z7703 u99 99),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1503 29),(R Z4947 u20 20),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2314 109),Z5658,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z292,Z3237,Z7151,Z292⟩,⟨(R u93 Z1076 93),Z4156,(R Z7795 u99 99),(R u93 Z1076 93)⟩,⟨Z1734,Z5098,Z1734,Z1734⟩,⟨(R u49 Z2492 49),Z6022,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z497,Z3462,(R Z7355 u98 98),Z497⟩,⟨(R u8 Z1217 8),Z4356,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1965,Z5241,Z1965,Z1965⟩,⟨(R u124 Z2668 124),Z6462,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z594,Z3668,(R Z7590 u98 98),Z594⟩,⟨Z1392,Z4595,Z1392,Z1392⟩,⟨Z2189,(R Z5385 u20 20),Z2189,Z2189⟩,⟨Z2846,Z6773,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u124 Z3033 124),(R Z6999 u98 98),(R u1 Z92 1)⟩,⟨Z934,Z3886,(R (R Z7735 u98 98) u99 99),Z934⟩,⟨(R u29 Z1555 29),Z4991,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2338 45),Z5721,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u103 Z345 103),(R u126 Z3294 126),Z7227,(R u103 Z345 103)⟩,⟨Z1125,Z4200,Z7819,Z1125⟩,⟨Z1824,Z5126,Z1824,Z1824⟩,⟨(R u113 Z2518 113),Z6082,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z519,Z3530,Z7397,Z519⟩,⟨(R Z1251 u72 72),Z4422,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u103 Z2027 103),Z5268,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2731 u125 125),(R (R Z6533 u98 98) u99 99),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3722,(R Z7633 u98 98),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1419,Z4659,Z1419,Z1419⟩,⟨(R Z2237 u99 99),Z5436,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2867,(R Z6829 u98 98),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R u124 Z3087 124),Z7039,(R Z165 u20 20)⟩,⟨Z982,Z4087,(R Z7751 u98 98),Z982⟩,⟨(R u93 Z1593 93),Z5024,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2395 45),Z5779,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3310,(R Z7257 u99 99),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1155,Z4232,Z1155,Z1155⟩,⟨Z1840,Z5158,Z1840,Z1840⟩,⟨(R u113 Z2553 113),Z6214,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z548,Z3575,Z7521,Z548⟩,⟨Z1322,Z4475,Z1322,Z1322⟩,⟨(R u103 Z2061 103),Z5309,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2779,(R Z6578 u99 99),Z2779,Z2779⟩⟩,⟨⟨(R u16 Z729 16),Z3761,(R Z7653 u99 99),(R u16 Z729 16)⟩,⟨(R u124 Z1449 124),Z4708,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2263 u60 60),Z5510,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z2883,(R Z6846 u98 98),Z2883,Z2883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z2967 u60 60) u62 62),Z6873,(R u65 Z26 65)⟩,⟨(R u16 Z790 16),Z3820,Z7687,(R u16 Z790 16)⟩,⟨(R u93 Z1485 93),Z4924,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2290,Z5607,Z2290,Z2290⟩⟩,⟨⟨Z244,(R u126 Z3201 126),Z7116,Z244⟩,⟨Z1032,Z4136,(R Z7778 u99 99),Z1032⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5077 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2467,Z5982,Z2467,Z2467⟩⟩,⟨⟨Z472,Z3412,Z7320,Z472⟩,⟨Z1198,(R Z4296 u20 20),Z1198,Z1198⟩,⟨Z1936,Z5212,Z1936,Z1936⟩,⟨(R Z2626 u99 99),Z6406,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z575,Z3637,Z7548,Z575⟩,⟨Z1362,Z4535,Z1362,Z1362⟩,⟨Z2158,(R Z5358 u20 20),Z2158,Z2158⟩,⟨Z2828,(R Z6754 u98 98),Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2999,(R Z6973 u99 99),(R u1 Z45 1)⟩,⟨(R Z905 u20 20),Z3856,Z7711,(R Z905 u20 20)⟩,⟨(R u93 Z1527 93),Z4956,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2319 109),Z5668,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z296 u72 72),(R Z3259 u125 125),Z7157,(R Z296 u72 72)⟩,⟨Z1095,Z4168,Z7800,Z1095⟩,⟨Z1773,Z5104,Z1773,Z1773⟩,⟨(R u113 Z2506 113),Z6046,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z501,Z3491,(R Z7362 u99 99),Z501⟩,⟨Z1229,Z4375,Z1229,Z1229⟩,⟨(R Z1972 u98 98),Z5247,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2673,Z6474,Z2673,Z2673⟩⟩,⟨⟨Z601,Z3675,(R Z7599 u99 99),Z601⟩,⟨Z1396,Z4602,Z1396,Z1396⟩,⟨Z2203,(R Z5403 u20 20),Z2203,Z2203⟩,⟨Z2853,Z6799,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3038,(R Z7003 u99 99),(R u1 Z102 1)⟩,⟨(R Z959 u20 20),Z4051,(R (R Z7739 u98 98) u99 99),(R Z959 u20 20)⟩,⟨(R u29 Z1565 29),Z4998,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2359 109),Z5734,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3298,(R Z7239 u99 99),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1134,Z4211,Z7823,Z1134⟩,⟨Z1828,Z5133,Z1828,Z1828⟩,⟨Z2522,Z6098,Z2522,Z2522⟩⟩,⟨⟨Z533,Z3536,Z7501,Z533⟩,⟨(R u29 Z1260 29),Z4442,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2041,Z5273,Z2041,Z2041⟩,⟨(R Z2756 u62 62),(R Z6539 u98 98),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3729,Z7640,(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1437 u20 20) u60 60),Z4674,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R Z2241 u99 99),Z5459,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z2871,Z6833,Z2871,Z2871⟩⟩⟩,⟨⟨⟨Z181,(R u124 Z3091 124),Z7066,Z181⟩,⟨Z988,Z4096,(R Z7757 u98 98),Z988⟩,⟨Z1606,Z5050,Z1606,Z1606⟩,⟨(R u109 Z2411 109),Z5802,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3320,Z7265,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1167,Z4238,Z1167,Z1167⟩,⟨Z1864,Z5173,Z1864,Z1864⟩,⟨(R u49 Z2576 49),Z6250,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z556,Z3582,(R Z7525 u98 98),Z556⟩,⟨Z1336,Z4498,Z1336,Z1336⟩,⟨(R Z2082 u72 72),(R Z5317 u20 20),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2789,Z6618,Z2789,Z2789⟩⟩,⟨⟨(R Z772 u80 80),Z3767,(R Z7658 u99 99),(R Z772 u80 80)⟩,⟨Z1453,Z4904,Z1453,Z1453⟩,⟨(R Z2268 u60 60),Z5537,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z2887,(R Z6850 u99 99),Z2887,Z2887⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2892,Z6856,(R u1 Z8 1)⟩,⟨(R u16 (R u8 Z779 8) 16),Z3794,Z7663,(R u16 (R u8 Z779 8) 16)⟩,⟨(R u124 Z1458 124),Z4909,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 Z2276 124),Z5554,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨(R Z189 u72 72),(R u124 Z3096 124),(R Z7086 u99 99),(R Z189 u72 72)⟩,⟨Z1020,Z4107,(R Z7764 u98 98),Z1020⟩,⟨Z1628,Z5060,Z1628,Z1628⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5846,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u1 Z408 1),Z3328,Z7281,(R u1 Z408 1)⟩,⟨Z1177,Z4252,Z1177,Z1177⟩,⟨(R Z1870 u98 98),Z5189,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u49 Z2587 49),Z6274,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z562,Z3595,(R Z7533 u99 99),Z562⟩,⟨Z1348,Z4516,Z1348,Z1348⟩,⟨(R u109 Z2116 109),(R Z5334 u20 20),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2813 u39 39),Z6634,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 (R u124 Z2973 124) 126),(R Z6892 u99 99),(R u65 Z31 65)⟩,⟨(R u16 (R u8 Z795 8) 16),Z3826,(R Z7692 u98 98),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u93 Z1491 93),Z4931,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2304 45),Z5637,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u8 Z262 8),(R u126 (R Z3208 u125 125) 126),(R Z7130 u98 98),(R u8 Z262 8)⟩,⟨Z1037,Z4146,(R Z7785 u99 99),Z1037⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5090,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2482,Z6001,Z2482,Z2482⟩⟩,⟨⟨Z485,Z3427,(R Z7343 u98 98),Z485⟩,⟨(R u8 Z1204 8),Z4332,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1946,Z5224,Z1946,Z1946⟩,⟨(R (R Z2652 u20 20) u60 60),Z6426,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z580,Z3645,Z7567,Z580⟩,⟨Z1380,Z4550,Z1380,Z1380⟩,⟨Z2178,(R Z5372 u20 20),Z2178,Z2178⟩,⟨(R u103 Z2833 103),Z6760,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3023 u60 60),Z6981,(R u65 Z67 65)⟩,⟨Z923,Z3875,Z7721,Z923⟩,⟨(R u93 Z1532 93),Z4969,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z5711,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u8 Z308 8),Z3272,(R Z7178 u98 98),(R u8 Z308 8)⟩,⟨Z1113,Z4176,Z7806,Z1113⟩,⟨(R Z1791 u39 39),Z5114,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2511 113),(R Z6062 u98 98),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z507,Z3500,Z7375,Z507⟩,⟨Z1238,Z4384,Z1238,Z1238⟩,⟨(R u103 Z2011 103),Z5258,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u49 Z2687 49),Z6490,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z612 u80 80),Z3710,Z7612,(R Z612 u80 80)⟩,⟨Z1409,Z4619,Z1409,Z1409⟩,⟨Z2215,Z5422,Z2215,Z2215⟩,⟨Z2858,(R Z6819 u98 98),Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u124 Z3080 124),Z7011,(R u65 Z117 65)⟩,⟨Z969,Z4070,(R Z7744 u98 98),Z969⟩,⟨(R u93 Z1580 93),Z5007,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2364 109),Z5743,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u8 Z360 8),(R u126 (R u124 Z3303 124) 126),Z7247,(R u8 Z360 8)⟩,⟨Z1143,Z4219,Z7829,Z1143⟩,⟨Z1833,Z5142,Z1833,Z1833⟩,⟨(R u49 Z2528 49),Z6146,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z541,Z3546,Z7509,Z541⟩,⟨(R u93 Z1292 93),Z4452,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2046 8),Z5294,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u126 Z2769 126),(R Z6550 u98 98),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z715,Z3737,(R Z7645 u98 98),Z715⟩,⟨Z1442,Z4691,Z1442,Z1442⟩,⟨Z2247,Z5469,Z2247,Z2247⟩,⟨Z2876,Z6838,Z2876,Z2876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u113 Z2927 113),Z6863,(R u65 Z19 65)⟩,⟨(R u16 Z783 16),Z3800,Z7669,(R u16 Z783 16)⟩,⟨(R u29 Z1470 29),Z4914,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 Z2282 124),Z5587,(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨(R Z193 u72 72),(R u124 Z3101 124),Z7093,(R Z193 u72 72)⟩,⟨Z1024,Z4122,(R Z7770 u99 99),Z1024⟩,⟨(R Z1653 u80 80),Z5067,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u16 Z2451 16),Z5865,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨(R u65 Z446 65),Z3351,Z7309,(R u65 Z446 65)⟩,⟨Z1184,(R Z4260 u20 20),Z1184,Z1184⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5197 u20 20),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2591 49),(R Z6362 u98 98),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u16 Z566 16),Z3615,Z7540,(R u16 Z566 16)⟩,⟨Z1354,Z4526,Z1354,Z1354⟩,⟨Z2136,(R Z5345 u20 20),Z2136,Z2136⟩,⟨Z2818,Z6678,Z2818,Z2818⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u126 (R u124 Z2983 124) 126),Z6909,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3842,(R Z7698 u99 99),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z4937 u20 20),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2310 45),Z5646,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z282,Z3233,(R Z7139 u99 99),Z282⟩,⟨Z1042,Z4151,(R Z7790 u99 99),Z1042⟩,⟨Z1729,Z5095,Z1729,Z1729⟩,⟨(R Z2486 u80 80),Z6010,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z491,Z3455,Z7349,Z491⟩,⟨(R u8 Z1211 8),Z4350,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1950,Z5230,Z1950,Z1950⟩,⟨(R u124 Z2662 124),(R Z6454 u98 98),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u16 Z584 16),Z3652,Z7587,(R u16 Z584 16)⟩,⟨Z1388,Z4576,Z1388,Z1388⟩,⟨(R Z2186 u98 98),(R Z5377 u20 20),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2842,Z6768,Z2842,Z2842⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u124 Z3030 124),(R Z6993 u98 98),(R u1 Z89 1)⟩,⟨Z931,Z3883,Z7731,Z931⟩,⟨(R u126 (R u93 Z1536 93) 126),Z4984,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u45 Z2333 45),Z5718,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u103 Z342 103),(R u126 (R u124 Z3291 124) 126),Z7182,(R u103 Z342 103)⟩,⟨Z1119,Z4196,Z7811,Z1119⟩,⟨Z1821,Z5121,Z1821,Z1821⟩,⟨(R u113 Z2515 113),Z6074,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z511,Z3506,Z7386,Z511⟩,⟨(R Z1248 u72 72),Z4408,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u103 (R Z2024 u99 99) 103),Z5263,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨(R u113 Z2714 113),Z6526,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z616 u80 80),Z3718,Z7616,(R Z616 u80 80)⟩,⟨Z1413,Z4654,Z1413,Z1413⟩,⟨Z2222,Z5427,Z2222,Z2222⟩,⟨Z2863,Z6823,Z2863,Z2863⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),(R u124 Z3084 124),Z7020,(R Z139 u99 99)⟩,⟨Z979,Z4080,(R Z7748 u98 98),Z979⟩,⟨(R u93 Z1590 93),Z5016,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2385 45),Z5757,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R u124 Z3307 124),(R Z7251 u98 98),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1147,Z4228,Z7846,Z1147⟩,⟨Z1837,Z5148,Z1837,Z1837⟩,⟨(R u49 Z2532 49),(R Z6198 u99 99),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z545,Z3566,Z7515,Z545⟩,⟨Z1309,Z4471,Z1309,Z1309⟩,⟨(R u103 Z2057 103),Z5302,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2776,(R Z6566 u98 98),Z2776,Z2776⟩⟩,⟨⟨(R Z721 u80 80),Z3758,(R Z7650 u98 98),(R Z721 u80 80)⟩,⟨(R u124 Z1446 124),Z4696,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2255,Z5499,Z2255,Z2255⟩,⟨Z2880,(R Z6842 u98 98),Z2880,Z2880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u113 Z2939 113),Z6867,(R u65 Z23 65)⟩,⟨(R u16 Z787 16),Z3816,Z7676,(R u16 Z787 16)⟩,⟨(R u29 Z1477 29),Z4920,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2286,Z5602,Z2286,Z2286⟩⟩,⟨⟨(R u65 Z226 65),(R u45 (R u29 Z3121 29) 45),(R Z7108 u98 98),(R u65 Z226 65)⟩,⟨Z1029,(R Z4128 u20 20),(R Z7775 u99 99),Z1029⟩,⟨(R Z1657 u80 80),(R Z5073 u20 20),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u16 Z2455 16),Z5966,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z459,Z3385,Z7313,Z459⟩,⟨Z1195,(R Z4288 u20 20),Z1195,Z1195⟩,⟨Z1924,(R Z5203 u20 20),Z1924,Z1924⟩,⟨(R u113 Z2612 113),Z6382,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 Z571 16),Z3632,Z7545,(R u16 Z571 16)⟩,⟨Z1358,Z4532,Z1358,Z1358⟩,⟨Z2152,(R Z5351 u20 20),Z2152,Z2152⟩,⟨Z2822,Z6748,Z2822,Z2822⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u126 Z2989 126),Z6963,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z3852,(R Z7704 u99 99),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1505 29),(R Z4948 u20 20),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2315 109),Z5659,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z293,Z3242,Z7152,Z293⟩,⟨(R u93 Z1082 93),Z4163,Z7797,(R u93 Z1082 93)⟩,⟨Z1735,Z5101,Z1735,Z1735⟩,⟨(R u49 Z2496 49),Z6026,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z498,Z3465,(R Z7356 u98 98),Z498⟩,⟨(R u8 Z1221 8),Z4367,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1966,Z5242,Z1966,Z1966⟩,⟨(R u124 Z2669 124),Z6463,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z595,Z3671,(R Z7596 u98 98),Z595⟩,⟨Z1393,Z4596,Z1393,Z1393⟩,⟨Z2197,(R Z5386 u20 20),Z2197,Z2197⟩,⟨Z2847,(R Z6796 u98 98),Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u124 Z3034 124),(R Z7000 u98 98),(R u1 Z99 1)⟩,⟨Z936,Z3946,(R (R Z7736 u98 98) u99 99),Z936⟩,⟨(R u29 Z1556 29),Z4992,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2356 109),Z5724,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u103 Z346 103),(R u124 Z3295 124),Z7235,(R u103 Z346 103)⟩,⟨Z1127,Z4203,Z7820,Z1127⟩,⟨Z1825,Z5127,Z1825,Z1825⟩,⟨(R u113 Z2519 113),Z6086,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z522,Z3531,Z7493,Z522⟩,⟨(R Z1252 u72 72),Z4426,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u103 (R Z2028 u99 99) 103),Z5270,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2734,(R (R Z6534 u98 98) u99 99),Z2734,Z2734⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3724,(R Z7634 u99 99),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1425,Z4660,Z1425,Z1425⟩,⟨Z2238,Z5438,Z2238,Z2238⟩,⟨Z2868,(R Z6830 u99 99),Z2868,Z2868⟩⟩⟩,⟨⟨⟨Z175,(R u124 Z3088 124),Z7051,Z175⟩,⟨Z983,Z4088,(R Z7752 u98 98),Z983⟩,⟨(R u93 Z1594 93),Z5037,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2398 45),Z5782,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3317,(R Z7258 u99 99),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1158,Z4234,Z1158,Z1158⟩,⟨Z1861,Z5160,Z1861,Z1861⟩,⟨(R u113 Z2555 113),Z6218,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z550,Z3578,(R (R Z7522 u98 98) u99 99),Z550⟩,⟨Z1323,Z4488,Z1323,Z1323⟩,⟨(R u103 Z2062 103),(R Z5313 u20 20),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u126 Z2780 126),(R Z6582 u99 99),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z750,Z3762,(R Z7654 u99 99),Z750⟩,⟨Z1450,Z4718,Z1450,Z1450⟩,⟨(R Z2265 u60 60),Z5516,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z2884,(R Z6847 u98 98),Z2884,Z2884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z2968 u60 60) u62 62),Z6875,(R u65 Z27 65)⟩,⟨(R u16 (R u8 Z791 8) 16),Z3821,(R (R Z7688 u98 98) u99 99),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1486 93),Z4926,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2297 45),Z5611,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z247,(R u126 Z3202 126),Z7117,Z247⟩,⟨Z1033,Z4138,(R Z7779 u99 99),Z1033⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5083 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2469,Z5986,Z2469,Z2469⟩⟩,⟨⟨Z475,Z3417,Z7330,Z475⟩,⟨Z1199,Z4314,Z1199,Z1199⟩,⟨Z1937,Z5215,Z1937,Z1937⟩,⟨Z2628,(R Z6410 u98 98),Z2628,Z2628⟩⟩,⟨⟨(R u16 Z576 16),Z3639,Z7549,(R u16 Z576 16)⟩,⟨Z1368,Z4536,Z1368,Z1368⟩,⟨Z2159,(R Z5363 u20 20),Z2159,Z2159⟩,⟨(R u103 Z2829 103),(R Z6755 u99 99),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3011,Z6974,(R u65 Z62 65)⟩,⟨(R Z906 u20 20),Z3857,Z7712,(R Z906 u20 20)⟩,⟨(R u93 Z1528 93),Z4957,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2321 109),Z5676,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z297 u72 72),(R Z3260 u125 125),Z7161,(R Z297 u72 72)⟩,⟨Z1101,Z4170,Z7801,Z1101⟩,⟨Z1774,Z5106,Z1774,Z1774⟩,⟨(R u113 Z2507 113),Z6050,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z502,Z3493,(R Z7363 u99 99),Z502⟩,⟨Z1231,Z4378,Z1231,Z1231⟩,⟨Z1974,Z5248,Z1974,Z1974⟩,⟨(R u124 Z2674 124),Z6478,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z605,Z3677,(R Z7604 u99 99),Z605⟩,⟨Z1402,Z4603,Z1402,Z1402⟩,⟨Z2209,(R Z5404 u20 20),Z2209,Z2209⟩,⟨Z2854,Z6801,Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3042,(R Z7007 u99 99),(R u1 Z103 1)⟩,⟨(R Z960 u20 20),Z4052,(R (R Z7740 u98 98) u99 99),(R Z960 u20 20)⟩,⟨(R u29 Z1566 29),Z5002,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2360 109),Z5737,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u8 Z356 8),Z3299,Z7240,(R u8 Z356 8)⟩,⟨Z1135,Z4212,Z7824,Z1135⟩,⟨Z1829,Z5134,Z1829,Z1829⟩,⟨(R u49 Z2523 49),Z6114,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z534,Z3538,(R Z7502 u98 98),Z534⟩,⟨(R u29 Z1261 29),Z4444,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2042,Z5276,Z2042,Z2042⟩,⟨Z2757,(R Z6541 u98 98),Z2757,Z2757⟩⟩,⟨⟨Z671,Z3730,Z7641,Z671⟩,⟨(R (R Z1438 u20 20) u60 60),Z4675,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2242,Z5460,Z2242,Z2242⟩,⟨Z2872,Z6834,Z2872,Z2872⟩⟩⟩,⟨⟨⟨Z182,(R u124 Z3092 124),Z7082,Z182⟩,⟨Z1016,Z4099,(R Z7758 u98 98),Z1016⟩,⟨(R u16 Z1623 16),Z5053,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2412 109),Z5803,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u8 Z372 8),Z3323,Z7266,(R u8 Z372 8)⟩,⟨Z1169,Z4239,Z1169,Z1169⟩,⟨(R (R Z1865 u98 98) u99 99),Z5177,(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩,⟨(R u49 Z2577 49),(R Z6254 u98 98),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z557,Z3585,(R Z7526 u98 98),Z557⟩,⟨Z1337,Z4500,Z1337,Z1337⟩,⟨Z2083,(R Z5318 u20 20),Z2083,Z2083⟩,⟨Z2796,Z6622,Z2796,Z2796⟩⟩,⟨⟨(R Z773 u80 80),Z3771,(R Z7659 u99 99),(R Z773 u80 80)⟩,⟨(R u124 Z1454 124),(R Z4905 u20 20),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u124 Z2271 124),Z5538,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z2888,(R Z6851 u99 99),Z2888,Z2888⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2893,Z6857,(R u1 Z11 1)⟩,⟨(R u16 Z780 16),Z3795,Z7666,(R u16 Z780 16)⟩,⟨(R u124 Z1459 124),Z4910,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2277,Z5572,Z2277,Z2277⟩⟩,⟨⟨(R Z190 u72 72),(R u124 Z3097 124),Z7087,(R Z190 u72 72)⟩,⟨Z1021,Z4108,(R Z7765 u98 98),Z1021⟩,⟨Z1641,Z5062,Z1641,Z1641⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5853,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u65 Z434 65),Z3333,Z7285,(R u65 Z434 65)⟩,⟨Z1179,(R Z4254 u20 20),Z1179,Z1179⟩,⟨Z1871,(R Z5193 u20 20),Z1871,Z1871⟩,⟨(R u49 Z2588 49),Z6286,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z563,Z3596,(R Z7534 u99 99),Z563⟩,⟨Z1349,Z4518,Z1349,Z1349⟩,⟨(R u109 Z2121 109),(R Z5335 u20 20),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2815,Z6650,Z2815,Z2815⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z2976 124),Z6901,(R u65 Z32 65)⟩,⟨(R u16 Z796 16),Z3827,(R Z7695 u98 98),(R u16 Z796 16)⟩,⟨(R u93 Z1493 93),Z4932,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2305 45),Z5638,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R u8 Z263 8),(R u126 (R Z3209 u125 125) 126),(R Z7135 u98 98),(R u8 Z263 8)⟩,⟨Z1039,Z4147,(R Z7786 u99 99),Z1039⟩,⟨Z1723,Z5091,Z1723,Z1723⟩,⟨(R Z2483 u80 80),Z6002,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z486,Z3430,(R Z7344 u99 99),Z486⟩,⟨Z1205,Z4334,Z1205,Z1205⟩,⟨Z1947,Z5225,Z1947,Z1947⟩,⟨(R (R Z2653 u20 20) u60 60),Z6430,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z581,Z3647,Z7571,Z581⟩,⟨Z1382,Z4551,Z1382,Z1382⟩,⟨(R Z2183 u98 98),(R Z5373 u20 20),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2835,Z6761,Z2835,Z2835⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z3026 124),(R Z6982 u98 98),(R u65 Z69 65)⟩,⟨Z924,Z3880,Z7725,Z924⟩,⟨(R u126 (R u93 Z1533 93) 126),Z4974,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2329,Z5712,Z2329,Z2329⟩⟩,⟨⟨(R Z326 u39 39),Z3273,(R Z7179 u99 99),(R Z326 u39 39)⟩,⟨Z1114,Z4187,Z7807,Z1114⟩,⟨Z1818,Z5115,Z1818,Z1818⟩,⟨(R u113 Z2512 113),(R Z6066 u99 99),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z508,Z3501,Z7376,Z508⟩,⟨Z1240,Z4388,Z1240,Z1240⟩,⟨(R u103 Z2012 103),Z5259,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u49 Z2693 49),Z6491,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z613 u80 80),Z3712,Z7613,(R Z613 u80 80)⟩,⟨Z1410,Z4620,Z1410,Z1410⟩,⟨Z2218,Z5424,Z2218,Z2218⟩,⟨Z2859,(R Z6820 u99 99),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u124 Z3081 124),Z7012,(R u65 Z125 65)⟩,⟨Z970,Z4071,(R Z7745 u98 98),Z970⟩,⟨(R u93 Z1581 93),Z5008,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z5746,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R u126 Z3304 126),(R (R Z7248 u98 98) u99 99),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1144,Z4220,Z7831,Z1144⟩,⟨Z1834,Z5143,Z1834,Z1834⟩,⟨(R u49 Z2529 49),Z6150,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z542,Z3547,Z7511,Z542⟩,⟨(R u93 Z1293 93),Z4456,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2048 8),Z5297,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u126 Z2771 126),(R Z6554 u98 98),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R Z718 u80 80),Z3738,(R Z7646 u98 98),(R Z718 u80 80)⟩,⟨(R u124 Z1443 124),Z4692,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2249,Z5474,Z2249,Z2249⟩,⟨Z2877,(R (R Z6839 u98 98) u99 99),Z2877,Z2877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u113 Z2928 113),Z6864,(R u65 Z20 65)⟩,⟨(R u16 Z784 16),Z3810,Z7670,(R u16 Z784 16)⟩,⟨(R u29 Z1473 29),Z4915,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2283,Z5593,Z2283,Z2283⟩⟩,⟨⟨Z194,(R u124 Z3102 124),Z7095,Z194⟩,⟨Z1025,Z4123,(R Z7771 u99 99),Z1025⟩,⟨Z1654,Z5068,Z1654,Z1654⟩,⟨Z2452,Z5954,Z2452,Z2452⟩⟩,⟨⟨(R u65 Z447 65),Z3352,(R Z7310 u98 98),(R u65 Z447 65)⟩,⟨Z1186,(R Z4270 u20 20),Z1186,Z1186⟩,⟨(R u109 Z1906 109),(R Z5198 u20 20),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2602 113),(R Z6366 u99 99),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z568,Z3617,Z7542,Z568⟩,⟨Z1355,Z4527,Z1355,Z1355⟩,⟨Z2144,(R Z5346 u20 20),Z2144,Z2144⟩,⟨(R u103 Z2819 103),Z6682,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u126 (R u124 Z2984 124) 126),Z6918,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3843,(R Z7699 u99 99),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1501 29),(R Z4942 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2312 45),Z5649,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z290,Z3234,(R Z7143 u99 99),Z290⟩,⟨(R u29 Z1044 29),Z4152,(R Z7792 u99 99),(R u29 Z1044 29)⟩,⟨Z1730,Z5096,Z1730,Z1730⟩,⟨(R Z2487 u80 80),Z6014,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z492,Z3456,Z7352,Z492⟩,⟨(R u8 Z1215 8),Z4351,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1960,Z5236,Z1960,Z1960⟩,⟨(R u124 Z2663 124),(R Z6458 u99 99),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z585,Z3653,(R (R Z7588 u98 98) u99 99),Z585⟩,⟨Z1389,Z4587,Z1389,Z1389⟩,⟨(R Z2187 u98 98),(R Z5378 u20 20),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2844,(R Z6769 u98 98),Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u124 Z3031 124),(R Z6994 u98 98),(R u1 Z90 1)⟩,⟨Z932,Z3884,(R (R Z7733 u98 98) u99 99),Z932⟩,⟨Z1553,Z4986,Z1553,Z1553⟩,⟨(R u45 Z2334 45),Z5719,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z343,(R u126 Z3292 126),Z7203,Z343⟩,⟨Z1121,Z4198,Z7816,Z1121⟩,⟨Z1822,Z5122,Z1822,Z1822⟩,⟨(R u113 Z2516 113),Z6078,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z512,Z3527,Z7390,Z512⟩,⟨Z1249,Z4419,Z1249,Z1249⟩,⟨(R u103 (R Z2025 u99 99) 103),Z5264,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨(R u113 Z2719 113),Z6529,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z617 u80 80),Z3719,Z7617,(R Z617 u80 80)⟩,⟨Z1414,Z4655,Z1414,Z1414⟩,⟨Z2231,Z5432,Z2231,Z2231⟩,⟨Z2864,Z6827,Z2864,Z2864⟩⟩⟩,⟨⟨⟨Z141,(R u124 Z3085 124),Z7025,Z141⟩,⟨Z980,Z4082,(R Z7749 u98 98),Z980⟩,⟨(R u93 Z1591 93),Z5017,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2386 45),Z5770,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u8 Z365 8),(R u124 Z3308 124),(R Z7255 u98 98),(R u8 Z365 8)⟩,⟨Z1148,Z4230,Z7847,Z1148⟩,⟨Z1838,Z5152,Z1838,Z1838⟩,⟨(R u113 Z2549 113),Z6202,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z546,Z3568,Z7516,Z546⟩,⟨Z1315,Z4472,Z1315,Z1315⟩,⟨(R u103 Z2058 103),Z5303,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u126 Z2777 126),(R Z6570 u99 99),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z722,Z3759,(R Z7651 u98 98),Z722⟩,⟨Z1447,Z4706,Z1447,Z1447⟩,⟨Z2257,Z5502,Z2257,Z2257⟩,⟨Z2881,(R Z6843 u98 98),Z2881,Z2881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z2942 u125 125),Z6868,(R u65 Z24 65)⟩,⟨(R u16 (R u8 Z788 8) 16),Z3817,Z7680,(R u16 (R u8 Z788 8) 16)⟩,⟨(R u29 Z1483 29),(R Z4921 u20 20),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u124 Z2287 124),Z5603,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨(R u65 Z227 65),(R u126 Z3195 126),Z7111,(R u65 Z227 65)⟩,⟨Z1030,Z4131,(R Z7776 u99 99),Z1030⟩,⟨(R Z1658 u80 80),(R Z5075 u20 20),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2456,Z5974,Z2456,Z2456⟩⟩,⟨⟨Z469,Z3392,Z7314,Z469⟩,⟨Z1196,(R Z4291 u20 20),Z1196,Z1196⟩,⟨Z1930,Z5208,Z1930,Z1930⟩,⟨(R u113 Z2614 113),Z6386,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u16 Z572 16),Z3633,Z7546,(R u16 Z572 16)⟩,⟨Z1359,Z4533,Z1359,Z1359⟩,⟨Z2156,(R Z5353 u20 20),Z2156,Z2156⟩,⟨(R u103 Z2823 103),Z6750,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u126 Z2990 126),Z6971,(R u1 Z43 1)⟩,⟨Z883,Z3854,Z7705,Z883⟩,⟨(R u29 Z1506 29),(R Z4951 u20 20),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2317 109),Z5662,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3255,Z7154,(R Z294 u72 72)⟩,⟨(R u93 Z1083 93),Z4164,Z7798,(R u93 Z1083 93)⟩,⟨Z1736,Z5102,Z1736,Z1736⟩,⟨(R u49 Z2499 49),Z6030,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z499,Z3488,(R Z7360 u98 98),Z499⟩,⟨(R Z1223 u20 20),Z4368,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1970,Z5243,Z1970,Z1970⟩,⟨(R u124 Z2671 124),Z6466,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z599,Z3672,(R Z7597 u99 99),Z599⟩,⟨Z1394,Z4599,Z1394,Z1394⟩,⟨Z2198,(R Z5398 u20 20),Z2198,Z2198⟩,⟨Z2849,(R Z6797 u99 99),Z2849,Z2849⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u124 Z3035 124),(R Z7001 u99 99),(R u1 Z100 1)⟩,⟨(R Z957 u20 20),Z3950,(R (R Z7737 u98 98) u99 99),(R Z957 u20 20)⟩,⟨(R u29 Z1557 29),Z4996,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2357 109),Z5732,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z347 u72 72),(R u124 Z3296 124),Z7236,(R Z347 u72 72)⟩,⟨Z1131,Z4207,Z7821,Z1131⟩,⟨Z1826,Z5129,Z1826,Z1826⟩,⟨(R u113 Z2520 113),Z6090,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z530,Z3533,Z7494,Z530⟩,⟨(R Z1253 u72 72),Z4427,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5271,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2750,(R Z6537 u98 98),Z2750,Z2750⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3725,Z7635,(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1435 u20 20) u60 60),Z4671,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R Z2239 u99 99),Z5449,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z2869,Z6831,Z2869,Z2869⟩⟩⟩,⟨⟨⟨Z176,(R u124 Z3089 124),Z7054,Z176⟩,⟨Z985,Z4094,(R Z7753 u98 98),Z985⟩,⟨(R u93 Z1595 93),Z5042,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2409 109),Z5785,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u8 Z369 8),Z3318,(R Z7259 u99 99),(R u8 Z369 8)⟩,⟨Z1161,Z4235,Z1161,Z1161⟩,⟨Z1862,Z5161,Z1862,Z1862⟩,⟨(R u113 Z2557 113),Z6242,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z551,Z3579,(R Z7523 u98 98),Z551⟩,⟨Z1327,Z4494,Z1327,Z1327⟩,⟨(R u103 Z2064 103),(R Z5314 u20 20),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2783,Z6606,Z2783,Z2783⟩⟩,⟨⟨Z767,Z3763,(R Z7655 u99 99),Z767⟩,⟨Z1451,Z4719,Z1451,Z1451⟩,⟨(R Z2266 u60 60),Z5527,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z2885,(R Z6848 u99 99),Z2885,Z2885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z2969 u60 60) u62 62),Z6876,(R u65 Z28 65)⟩,⟨(R u16 (R u8 Z792 8) 16),Z3823,(R Z7689 u98 98),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1487 93),Z4927,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2299 45),Z5612,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u8 Z251 8),(R u126 (R Z3205 u125 125) 126),Z7121,(R u8 Z251 8)⟩,⟨Z1034,Z4140,(R Z7780 u99 99),Z1034⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5084 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2472,(R Z5990 u98 98),Z2472,Z2472⟩⟩,⟨⟨Z478,Z3418,Z7332,Z478⟩,⟨Z1200,Z4315,Z1200,Z1200⟩,⟨Z1940,Z5217,Z1940,Z1940⟩,⟨(R Z2649 u60 60),(R Z6414 u99 99),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u16 Z577 16),Z3641,Z7550,(R u16 Z577 16)⟩,⟨Z1369,Z4538,Z1369,Z1369⟩,⟨Z2161,(R Z5366 u20 20),Z2161,Z2161⟩,⟨(R u103 Z2830 103),Z6756,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3018,Z6975,(R u65 Z63 65)⟩,⟨(R Z907 u20 20),Z3861,Z7713,(R Z907 u20 20)⟩,⟨(R u93 Z1529 93),Z4961,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2322 109),Z5693,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z298,(R Z3261 u125 125),Z7165,Z298⟩,⟨Z1107,Z4171,Z7802,Z1107⟩,⟨(R Z1786 u39 39),Z5108,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2508 113),Z6054,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z503,Z3495,(R Z7364 u99 99),Z503⟩,⟨Z1232,Z4379,Z1232,Z1232⟩,⟨(R Z1975 u98 98),Z5252,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2677,Z6482,Z2677,Z2677⟩⟩,⟨⟨Z606,Z3679,Z7605,Z606⟩,⟨Z1406,Z4604,Z1406,Z1406⟩,⟨Z2210,(R Z5408 u20 20),Z2210,Z2210⟩,⟨Z2855,(R Z6808 u98 98),Z2855,Z2855⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3043,(R Z7008 u99 99),(R u1 Z104 1)⟩,⟨Z962,Z4055,(R Z7741 u98 98),Z962⟩,⟨(R u29 Z1567 29),Z5003,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z5738,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u8 Z357 8),Z3300,Z7242,(R u8 Z357 8)⟩,⟨Z1137,Z4214,Z7825,Z1137⟩,⟨Z1830,Z5138,Z1830,Z1830⟩,⟨(R u49 Z2524 49),Z6122,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z536,Z3540,(R Z7503 u99 99),Z536⟩,⟨(R u93 Z1281 93),Z4447,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u8 Z2043 8),Z5280,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R Z2759 u62 62),(R Z6542 u98 98),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u16 Z682 16),Z3732,Z7642,(R u16 Z682 16)⟩,⟨(R (R Z1439 u20 20) u60 60),Z4676,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2243,Z5463,Z2243,Z2243⟩,⟨Z2873,Z6835,Z2873,Z2873⟩⟩⟩,⟨⟨⟨Z183,(R u124 Z3093 124),Z7083,Z183⟩,⟨Z1017,Z4102,(R Z7760 u98 98),Z1017⟩,⟨Z1624,(R Z5057 u20 20),Z1624,Z1624⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5807,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3324,Z7271,(R u16 (R u8 Z373 8) 16)⟩,⟨Z1170,Z4240,Z1170,Z1170⟩,⟨(R (R Z1866 u98 98) u99 99),Z5178,(R (R Z1866 u98 98) u99 99),(R (R Z1866 u98 98) u99 99)⟩,⟨(R u49 Z2578 49),(R Z6258 u99 99),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z559,Z3589,(R Z7530 u98 98),Z559⟩,⟨Z1343,Z4511,Z1343,Z1343⟩,⟨(R u45 Z2084 45),(R Z5322 u20 20),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2805,Z6629,Z2805,Z2805⟩⟩,⟨⟨(R Z774 u80 80),Z3773,Z7660,(R Z774 u80 80)⟩,⟨(R u124 Z1455 124),Z4906,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2272,Z5541,Z2272,Z2272⟩,⟨Z2889,(R Z6853 u99 99),Z2889,Z2889⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35500 ok35500)
