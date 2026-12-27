import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s43277 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16443662515) (lf 1130531063107223622) (lf 57349)) (node (lf 1368103) (lf 3457357) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 1144009973803499566) (lf 1728707) (lf 1728707)) (node (lf 1663131) (lf 8264916049926136627228) (lf 1663131) (lf 1663131))) (node (node (lf 11208417415) (lf 9150697582724241866934) (lf 8707800028486463782924) (lf 11208417415)) (node (lf 1433647) (lf 3252619) (lf 1433647) (lf 1433647)) (node (lf 119310502125705) (lf 1080981571400237142) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925349) (lf 810742495222071340) (lf 1925349) (lf 1925349))) (node (node (lf 9961448981879698046982) (lf 115457101795695841518534718) (lf 9002947946860493013028) (lf 9961448981879698046982)) (node (lf 9002857885867424759972) (lf 11543085091) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16040845511) (lf 139646432968720) (lf 16040845511) (lf 16040845511)) (node (lf 66527500738633) (lf 9298276037806919712880) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 963870385950048390) (lf 3522845) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1007679) (lf 783715955963707422) (lf 1007679) (lf 1007679)) (node (lf 65426915254295) (lf 112161863598126) (lf 65426915254295) (lf 65426915254295)) (node (lf 9298240007368016167084) (lf 1130494776001740822) (lf 9298240007368016167084) (lf 9298240007368016167084)))) (node (node (node (lf 1138823) (lf 136905641320629) (lf 1130534362850115672) (lf 1138823)) (node (lf 1035927981061849222) (lf 3490139) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412634141899923931268) (lf 1008906383028650038) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980353229) (lf 900806791724859422) (lf 16980353229) (lf 16980353229))) (node (node (lf 9195012228) (lf 13872496543862660726840) (lf 9002686725987477143566) (lf 9195012228)) (node (lf 131403384938639) (lf 3539325) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560262142083443769480) (lf 1144037459110920259) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7852597349) (lf 8264961095818015064110) (lf 7852597349) (lf 7852597349))) (node (node (lf 1225023080250834952) (lf 139654890193136) (lf 9002947957855609290808) (lf 1225023080250834952)) (node (lf 93696104730989123407855654) (lf 1335360) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 62127843418129) (lf 123155772080156) (lf 62127843418129) (lf 62127843418129)) (node (lf 136904835899593) (lf 936833943771676680) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14832345237) (lf 3457321) (lf 14832345237) (lf 14832345237)) (node (lf 1548349) (lf 1116979577060089886) (lf 1548349) (lf 1548349)) (node (lf 135804653068439) (lf 139650057355316) (lf 135804653068439) (lf 135804653068439)) (node (lf 13503584176538450182190) (lf 936838892849070116) (lf 13503584176538450182190) (lf 13503584176538450182190)))) (node (node (node (lf 4630618117) (lf 66528440377431) (lf 1130538762775740532) (lf 4630618117)) (node (lf 10920940896786378424328) (lf 3178857) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1646665) (lf 136350381572160) (lf 1646665) (lf 1646665)) (node (lf 14967038111) (lf 819754091852234792) (lf 14967038111) (lf 14967038111))) (node (node (lf 42332338626571) (lf 136905641107641) (lf 7674737325460087685134) (lf 42332338626571)) (node (lf 16308936883) (lf 10939072528) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939109294114947140) (lf 12080021520) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443547845) (lf 8855355988668131672116) (lf 16443547845) (lf 16443547845))) (node (node (lf 1243008891726479364) (lf 3449251) (lf 8560226107782356140102) (lf 1243008891726479364)) (node (lf 135801968320663) (lf 15033172035) (lf 135801968320663) (lf 135801968320663)) (node (lf 132506252353737) (lf 136350046027806) (lf 132506252353737) (lf 132506252353737)) (node (lf 9224444023324234301610) (lf 1130517865075179532) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 15100797085) (lf 3424567) (lf 15100797085) (lf 15100797085)) (node (lf 16980091037) (lf 112161125400616) (lf 16980091037) (lf 16980091037)) (node (lf 1549304248956297288) (lf 16912449600) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 1974385) (lf 1130522264866586662) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1543577607) (lf 136905775538359) (lf 7969885227341442498568) (lf 1543577607)) (node (lf 11068532857727317475340) (lf 3342703) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729259970569) (lf 1008918479804039244) (lf 57729259970569) (lf 57729259970569)) (node (lf 15101272273) (lf 1144024264971190312) (lf 15101272273) (lf 15101272273))) (node (node (lf 112711552835717) (lf 14020088513050675347516) (lf 7305739397988488773654) (lf 112711552835717)) (node (lf 93091568025198314593222676) (lf 131948912074768) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8707854109071898132676) (lf 112155286634512) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577798375) (lf 9150503904843137646664) (lf 16577798375) (lf 16577798375))) (node (node (lf 47830836371463) (lf 3408145) (lf 47830836371463) (lf 47830836371463)) (node (lf 66524279119913) (lf 17046683715) (lf 66524279119913) (lf 66524279119913)) (node (lf 14564237461) (lf 95669054717996) (lf 14564237461) (lf 14564237461)) (node (lf 110016382146554406048989228) (lf 1130517865209397262) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 29140078370853) (lf 3547567) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819226783) (lf 963864889196724268) (lf 12819226783) (lf 12819226783)) (node (lf 761883) (lf 131955757547606) (lf 761883) (lf 761883)) (node (lf 16175177961) (lf 891820488761327684) (lf 16175177961) (lf 16175177961))))) (node (node (node (node (lf 548869) (lf 2007157) (lf 1130538759688732742) (lf 548869)) (node (lf 88858040197222780681601030) (lf 3359063) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681079912863791333380) (lf 918833285130903604) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8389402717) (lf 8855220867485170778140) (lf 8389402717) (lf 8389402717))) (node (node (lf 1122313) (lf 66528440393833) (lf 6124985643284297842702) (lf 1122313)) (node (lf 61026049777679) (lf 3408249) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455598217) (lf 1135024764781297750) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925351) (lf 1080958476085624876) (lf 1925351) (lf 1925351))) (node (node (lf 96217938911367) (lf 9408965512754617893054) (lf 7969822193439333613606) (lf 96217938911367)) (node (lf 9002857885867424645268) (lf 11677319203) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1071978771065159878) (lf 1144050653250650128) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 62129453998121) (lf 1130481580922486792) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 253979) (lf 3490079) (lf 253979) (lf 253979)) (node (lf 1548467) (lf 819741998096760862) (lf 1548467) (lf 1548467)) (node (lf 119311441748167) (lf 136351119769646) (lf 119311441748167) (lf 119311441748167)) (node (lf 9298240007367613317292) (lf 1130522263792844822) (lf 9298240007367613317292) (lf 9298240007367613317292)))) (node (node (node (lf 1204363) (lf 16980582645) (lf 1130534363923857512) (lf 1204363)) (node (lf 57727112241189) (lf 3408225) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736542807803314182) (lf 1116992774085738550) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6510338135) (lf 7379508364282998194206) (lf 6510338135) (lf 6510338135))) (node (node (lf 13422895238) (lf 136905775554745) (lf 7231871352502177021966) (lf 13422895238)) (node (lf 16107552940) (lf 3441023) (lf 16107552940) (lf 16107552940)) (node (lf 15772262603) (lf 1135039060579942512) (lf 15772262603) (lf 15772262603)) (node (lf 7315693637) (lf 7896107279136445759534) (lf 7315693637) (lf 7315693637))) (node (node (lf 5570207763) (lf 138555110064352) (lf 9003056044246666379320) (lf 5570207763)) (node (lf 135802102669491) (lf 13422362691) (lf 135802102669491) (lf 135802102669491)) (node (lf 62128917192721) (lf 139648446742556) (lf 62128917192721) (lf 62128917192721)) (node (lf 1080992019110461640) (lf 1044920334828765192) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 121506572181645) (lf 3375405) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389140541) (lf 1144001175226966046) (lf 8389140541) (lf 8389140541)) (node (lf 9076798002144061571222) (lf 117659958689846) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507192058031) (lf 1044925283906158628) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 9463472261) (lf 66528440148023) (lf 7674584199774221926408) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 3309929) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 40136939708425) (lf 918844280247222307) (lf 40136939708425) (lf 40136939708425)) (node (lf 1843297) (lf 1080963973643681832) (lf 1843297) (lf 1843297))) (node (node (lf 24740957921293) (lf 136904835801273) (lf 9076689875064563744782) (lf 24740957921293)) (node (lf 8929043885775664726162) (lf 98960543219728) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100344827939109294114897932) (lf 13690830864) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1892455) (lf 9298276004821570879540) (lf 1892455) (lf 1892455))) (node (node (lf 99516339626131) (lf 3178761) (lf 8560262142076933308496) (lf 99516339626131)) (node (lf 9076626847213796245654) (lf 16107044931) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728659) (lf 11677319208) (lf 1728659) (lf 1728659)) (node (lf 68726792478797) (lf 1130533258238197772) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1835166) (lf 3309881) (lf 1835166) (lf 1835166)) (node (lf 4362592303) (lf 131954482479144) (lf 4362592303) (lf 4362592303)) (node (lf 123709622509769) (lf 123158724870216) (lf 123709622509769) (lf 123709622509769)) (node (lf 62129722695761) (lf 1130534359494672422) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 2617368583) (lf 136905775440087) (lf 8560226073697495678984) (lf 2617368583)) (node (lf 11611234445) (lf 3482023) (lf 11611234445) (lf 11611234445)) (node (lf 57730333745161) (lf 1117004868713644108) (lf 57730333745161) (lf 57730333745161)) (node (lf 843877) (lf 1117004865827602472) (lf 843877) (lf 843877))) (node (node (lf 918828891447050372) (lf 16980549869) (lf 9076861016248450646038) (lf 918828891447050372)) (node (lf 99517816152213) (lf 136352529055760) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707854107422429315212) (lf 918829986595848208) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911047) (lf 9150548940839411433544) (lf 16040911047) (lf 16040911047))) (node (node (lf 10256777044238822162438) (lf 3195157) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12416630964) (lf 89620667170844) (lf 12416630964) (lf 12416630964)) (node (lf 16443285653) (lf 109962706092076) (lf 16443285653) (lf 16443285653)) (node (lf 139104127639725) (lf 1130494775867523092) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 88255274378863047984037892) (lf 3260741) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702584) (lf 1080958476085649452) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 104576584825608356753915930) (lf 131956428636256) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1974509) (lf 972885277557686299) (lf 1974509) (lf 1974509))))) (node (node (node (node (lf 286739) (lf 68727597867061) (lf 1130531063778312272) (lf 286739)) (node (lf 88859811120685952352403462) (lf 3178841) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840344261) (lf 1080962874132160564) (lf 125907840344261) (lf 125907840344261)) (node (lf 8389369885) (lf 9150395794262824747036) (lf 8389369885) (lf 8389369885))) (node (node (lf 22541129293829) (lf 66528440295481) (lf 6789077437138304417806) (lf 22541129293829)) (node (lf 11745452175) (lf 3187075) (lf 11745452175) (lf 11745452175)) (node (lf 128107668971721) (lf 1144031966183538774) (lf 128107668971721) (lf 128107668971721)) (node (lf 1990891) (lf 9371846803936382615596) (lf 1990891) (lf 1990891))) (node (node (lf 783713206178758790) (lf 17114800369) (lf 7674737338654227218470) (lf 783713206178758790)) (node (lf 65424767508519) (lf 12080930868) (lf 65424767508519) (lf 65424767508519)) (node (lf 1071978771065127054) (lf 94568469331996) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 108807456308923179341512744) (lf 1130493675550572552) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1269899) (lf 3309861) (lf 1269899) (lf 1269899)) (node (lf 1564843) (lf 918821190502998046) (lf 1564843) (lf 1564843)) (node (lf 135804250415303) (lf 12080119860) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826572574823) (lf 1130537656955863062) (lf 69826572574823) (lf 69826572574823)))) (node (node (node (lf 7158066364012550996100) (lf 16712114357) (lf 1130534364192292972) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 3514795) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503794375) (lf 109964249595968) (lf 15503794375) (lf 15503794375)) (node (lf 6376054815) (lf 810742494416699432) (lf 6376054815) (lf 6376054815))) (node (node (lf 2885804043) (lf 136905775456473) (lf 8560036925811680657422) (lf 2885804043)) (node (lf 1966252) (lf 1335363) (lf 1966252) (lf 1966252)) (node (lf 1679437) (lf 1144050655733727352) (lf 1679437) (lf 1679437)) (node (lf 6778560549) (lf 9150548926545760272430) (lf 6778560549) (lf 6778560549))) (node (node (lf 14161191059) (lf 3219847) (lf 7674737355146901635140) (lf 14161191059)) (node (lf 101717107859607) (lf 13690830915) (lf 101717107859607) (lf 101717107859607)) (node (lf 14027432137) (lf 98966650126366) (lf 14027432137) (lf 14027432137)) (node (lf 1925227) (lf 1130537656016338952) (lf 1925227) (lf 1925227))) (node (node (lf 10551960965571011592206) (lf 3359023) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094009373) (lf 95668450738216) (lf 4094009373) (lf 4094009373)) (node (lf 1777753) (lf 138550679928886) (lf 1777753) (lf 1777753)) (node (lf 17114718443) (lf 1130537657895387172) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 10000375941) (lf 69826975162455) (lf 7969741112153366380552) (lf 10000375941)) (node (lf 11745452171) (lf 3244397) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745223) (lf 1080973869248479299) (lf 57730333745223) (lf 57730333745223)) (node (lf 1585320401457348688) (lf 109955995140136) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 80999653353768227677749252) (lf 1040507) (lf 9076734911060837531662) (lf 80999653353768227677749252)) (node (lf 64324987412501) (lf 109955995164688) (lf 64324987412501) (lf 64324987412501)) (node (lf 112713566560397) (lf 16643981328) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047274535) (lf 9371846809433940754486) (lf 7047274535) (lf 7047274535))) (node (node (lf 10537312389) (lf 3293449) (lf 9003056061838852423768) (lf 10537312389)) (node (lf 35737953558581) (lf 16643981379) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564352197) (lf 13422362664) (lf 14564352197) (lf 14564352197)) (node (lf 62129722662957) (lf 1130485979371716622) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 319523) (lf 3522875) (lf 319523) (lf 319523)) (node (lf 4228309023) (lf 138551552344104) (lf 4228309023) (lf 4228309023)) (node (lf 16711950553) (lf 139651399532616) (lf 16711950553) (lf 16711950553)) (node (lf 132507192107241) (lf 1130512370469748792) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 4765048839) (lf 140204310421687) (lf 6789041407241773760524) (lf 4765048839)) (node (lf 11611185293) (lf 3195253) (lf 11611185293) (lf 11611185293)) (node (lf 114912455614661) (lf 1135019269370642508) (lf 114912455614661) (lf 114912455614661)) (node (lf 942183) (lf 1144031961552699432) (lf 942183) (lf 942183))) (node (node (lf 1171471) (lf 139104664527037) (lf 7674674287159932289060) (lf 1171471)) (node (lf 134702859493557) (lf 10940022812) (lf 134702859493557) (lf 134702859493557)) (node (lf 14966988999) (lf 1144013269854748688) (lf 14966988999) (lf 14966988999)) (node (lf 15503777959) (lf 9372062992111659581512) (lf 15503777959) (lf 15503777959))) (node (node (lf 118209782145171) (lf 3211543) (lf 118209782145171) (lf 118209782145171)) (node (lf 16644513974) (lf 1080971123422527516) (lf 16644513974) (lf 16644513974)) (node (lf 1098997070428668052) (lf 131952938975276) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 139104396091597) (lf 1130517865612050452) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 125906229502117) (lf 3211591) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926223011896) (lf 819750794189783086) (lf 175926223011896) (lf 175926223011896)) (node (lf 2056413) (lf 136355548954736) (lf 2056413) (lf 2056413)) (node (lf 16175145169) (lf 1130533261996294212) (lf 16175145169) (lf 16175145169))))) (node (node (node (node (lf 1138821) (lf 13724936103172250681396) (lf 1130538760359821392) (lf 1138821)) (node (lf 127005875298439) (lf 3342681) (lf 127005875298439) (lf 127005875298439)) (node (lf 125907571875973) (lf 100066497396790) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101304989) (lf 9298059818845317169180) (lf 15101304989) (lf 15101304989))) (node (node (lf 79791760605864921497911300) (lf 66528305946681) (lf 7969669057857863204878) (lf 79791760605864921497911300)) (node (lf 16040452263) (lf 3416479) (lf 16040452263) (lf 16040452263)) (node (lf 8560262142083443769540) (lf 1117015863829921888) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1990819) (lf 9150548925446248644652) (lf 1990819) (lf 1990819))) (node (node (lf 44531361882121) (lf 16980582625) (lf 7969885253729721565240) (lf 44531361882121)) (node (lf 34638307581975) (lf 12215148598) (lf 34638307581975) (lf 34638307581975)) (node (lf 62127843418185) (lf 10469507100) (lf 62127843418185) (lf 62127843418185)) (node (lf 132506789404873) (lf 882790748243132424) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10478164998020038606868) (lf 3227943) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1400987) (lf 1080953531370700830) (lf 1400987) (lf 1400987)) (node (lf 118211661586583) (lf 123157382692916) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826438291503) (lf 1130511269615927332) (lf 69826438291503) (lf 69826438291503)))) (node (node (node (lf 2483101701) (lf 16443547829) (lf 1108015258960576620) (lf 2483101701)) (node (lf 10920724715757726105608) (lf 3228003) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 15503909063) (lf 123156241842240) (lf 15503909063) (lf 15503909063)) (node (lf 17114603743) (lf 819750793317302312) (lf 17114603743) (lf 17114603743))) (node (node (lf 13624254603) (lf 16712114393) (lf 7305739393590442262542) (lf 13624254603)) (node (lf 7717969971) (lf 548880) (lf 7717969971) (lf 7717969971)) (node (lf 59929625501773) (lf 10603446288) (lf 59929625501773) (lf 59929625501773)) (node (lf 15638241445) (lf 1144013269854847028) (lf 15638241445) (lf 15638241445))) (node (node (lf 1220629) (lf 3318163) (lf 8560226106682844512324) (lf 1220629)) (node (lf 135801968418983) (lf 14362001475) (lf 135801968418983) (lf 135801968418983)) (node (lf 16174948553) (lf 112160789856286) (lf 16174948553) (lf 16174948553)) (node (lf 16040960235) (lf 1130494775330652172) (lf 16040960235) (lf 16040960235))) (node (node (lf 12819095703) (lf 3391797) (lf 12819095703) (lf 12819095703)) (node (lf 12685058205) (lf 109962102112296) (lf 12685058205) (lf 12685058205)) (node (lf 66526963769417) (lf 14362001472) (lf 66526963769417) (lf 66526963769417)) (node (lf 140203773452463) (lf 891803996086911014) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 13221666949) (lf 113039213253971786519593014) (lf 7674728314962298044424) (lf 13221666949)) (node (lf 59926403964965) (lf 3211631) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874309) (lf 963882481382768716) (lf 57729796874309) (lf 57729796874309)) (node (lf 15101321425) (lf 1008916274136809512) (lf 15101321425) (lf 15101321425))) (node (node (lf 112710479093899) (lf 2056435) (lf 9076861015148939018260) (lf 112710479093899)) (node (lf 64324987297813) (lf 117658683621392) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510062301325) (lf 1116979577059786768) (lf 121510062301325) (lf 121510062301325)) (node (lf 7986798663) (lf 1144037459110920256) (lf 7986798663) (lf 7986798663))) (node (node (lf 1237015) (lf 3162383) (lf 9076861061328427384936) (lf 1237015)) (node (lf 66524816023607) (lf 16912449603) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832836805) (lf 16107044904) (lf 14832836805) (lf 14832836805)) (node (lf 68726792429645) (lf 1130511268139532302) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1368227) (lf 3440961) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 783720897659125804) (lf 8523341855) (lf 8523341855)) (node (lf 778333) (lf 136353133035596) (lf 778333) (lf 778333)) (node (lf 132507192074449) (lf 1130533261190987832) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 13355786375) (lf 135805189939383) (lf 6789149493632830849036) (lf 13355786375)) (node (lf 15906218125) (lf 3342709) (lf 15906218125) (lf 15906218125)) (node (lf 119311039013063) (lf 1008923975214694486) (lf 119311039013063) (lf 119311039013063)) (node (lf 942147) (lf 1144052852273938472) (lf 942147) (lf 942147))) (node (node (lf 25840603750411) (lf 69826975227967) (lf 7969930278730879074340) (lf 25840603750411)) (node (lf 103915996881045) (lf 10603749406) (lf 103915996881045) (lf 103915996881045)) (node (lf 16040730767) (lf 1144014369366392848) (lf 16040730767) (lf 16040730767)) (node (lf 66527500755017) (lf 9150666036628746534988) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 118209782145159) (lf 3375389) (lf 118209782145159) (lf 118209782145159)) (node (lf 499739) (lf 1144003926019784732) (lf 499739) (lf 499739)) (node (lf 48934106587159) (lf 98967723868206) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104127590573) (lf 1130534358286712852) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1026919682631049378) (lf 3342663) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 680003) (lf 963865983540813870) (lf 680003) (lf 680003)) (node (lf 2056415) (lf 139654620758136) (lf 2056415) (lf 2056415)) (node (lf 7986896947) (lf 936857584546742342) (lf 7986896947) (lf 7986896947)))))) (node (node (node (node (node (lf 90117) (lf 16577880275) (lf 1130533262130511942) (lf 90117)) (node (lf 30239724216359) (lf 3490125) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 819754092724666420) (lf 1613893) (lf 1613893)) (node (lf 9224371956932425629850) (lf 783712101364776988) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 13355901063) (lf 9372063017957162926262) (lf 8707908114877520871436) (lf 13355901063)) (node (lf 25841409253391) (lf 3277175) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595147913) (lf 1117010363385823267) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990885) (lf 7527082324569524437036) (lf 1990885) (lf 1990885))) (node (node (lf 96217938911371) (lf 17114783983) (lf 9076734923155465437220) (lf 96217938911371)) (node (lf 9002857885867424759956) (lf 11544059948) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14966907023) (lf 1135019264605519888) (lf 14966907023) (lf 14966907023)) (node (lf 57731139051561) (lf 137997836312584) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 963870386419851398) (lf 3359007) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 417835) (lf 783713201077731358) (lf 417835) (lf 417835)) (node (lf 65426780905495) (lf 117659421818926) (lf 65426780905495) (lf 65426780905495)) (node (lf 8855504637150434525356) (lf 1130504671606538262) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 1204359) (lf 16980549875) (lf 1130537661385048152) (lf 1204359)) (node (lf 8486322024707295297670) (lf 3539291) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 1008913531129298998) (lf 1630279) (lf 1630279)) (node (lf 14832738461) (lf 1116979577059868702) (lf 14832738461) (lf 14832738461))) (node (node (lf 109960357789828) (lf 13872496542763149099064) (lf 9076473702282449567758) (lf 109960357789828)) (node (lf 8781505959233624260750) (lf 3359103) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8560262142083443753096) (lf 1144037463741677664) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047258181) (lf 9371765740242601426990) (lf 7047258181) (lf 7047258181))) (node (node (lf 1204243) (lf 139654890193120) (lf 8560262128882793775160) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 548928) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62128917192777) (lf 131951865233436) (lf 62128917192777) (lf 62128917192777)) (node (lf 136905372803273) (lf 1130517864806744072) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12684861581) (lf 3195179) (lf 12684861581) (lf 12684861581)) (node (lf 4362575925) (lf 1134996726899245086) (lf 4362575925) (lf 4362575925)) (node (lf 135804116066455) (lf 12214337590) (lf 135804116066455) (lf 135804116066455)) (node (lf 16175194347) (lf 936838890701586468) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 2483200005) (lf 66528440377399) (lf 8559919828922833928200) (lf 2483200005)) (node (lf 1400875) (lf 3211625) (lf 1400875) (lf 1400875)) (node (lf 44535120453701) (lf 136347495456832) (lf 44535120453701) (lf 44535120453701)) (node (lf 2089183) (lf 900818886352863272) (lf 2089183) (lf 2089183))) (node (node (lf 42333143932939) (lf 16712016089) (lf 8560181040999756775438) (lf 42333143932939)) (node (lf 12282388627) (lf 94568939094032) (lf 12282388627) (lf 12282388627)) (node (lf 100344237589254090412032012) (lf 12214255632) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443547813) (lf 9150503893848021368884) (lf 16443547813) (lf 16443547813))) (node (node (lf 1243022086335799314) (lf 3482023) (lf 8781587036667273412678) (lf 1243022086335799314)) (node (lf 7010591510958326464662) (lf 15033983072) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1080987069898653896) (lf 138549069316126) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1941613) (lf 972862741059141644) (lf 1941613) (lf 1941613))) (node (node (lf 1294492) (lf 3178809) (lf 1294492) (lf 1294492)) (node (lf 1135011022027194524) (lf 112163272884264) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 15101272279) (lf 17046683712) (lf 15101272279) (lf 15101272279)) (node (lf 62129856946281) (lf 1044926383417786406) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 2617319431) (lf 140204444672231) (lf 8560181037701221892104) (lf 2617319431)) (node (lf 11068532865973856059404) (lf 3375473) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57730333810761) (lf 1080976068271767587) (lf 57730333810761) (lf 57730333810761)) (node (lf 15101272273) (lf 963882476215304232) (lf 15101272273) (lf 15101272273))) (node (node (lf 112711552966797) (lf 14020088513050675216444) (lf 7969822184643240591382) (lf 112711552966797)) (node (lf 101716973740197) (lf 131954482479120) (lf 101716973740197) (lf 101716973740197)) (node (lf 8117504253868195217548) (lf 123151745089552) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638257863) (lf 9298077857433082495048) (lf 15638257863) (lf 15638257863))) (node (node (lf 47832447049751) (lf 3457297) (lf 47832447049751) (lf 47832447049751)) (node (lf 66524816023593) (lf 17047249022) (lf 66524816023593) (lf 66524816023593)) (node (lf 16443449493) (lf 98967589650476) (lf 16443449493) (lf 16443449493)) (node (lf 132507057873101) (lf 1130531059349127182) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 55528894341157) (lf 3178821) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325167) (lf 963864884029186092) (lf 17114325167) (lf 17114325167)) (node (lf 778323) (lf 136353804124246) (lf 778323) (lf 778323)) (node (lf 132507057856721) (lf 1130512371275055172) (lf 132507057856721) (lf 132507057856721))))) (node (node (node (node (lf 155655) (lf 68727597867123) (lf 972891879123910736) (lf 155655)) (node (lf 88859811120685952419553314) (lf 3408215) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 11953940559313576148996) (lf 963869287243235380) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6510321693) (lf 9297942725255005323292) (lf 6510321693) (lf 6510321693))) (node (node (lf 22541129293831) (lf 66528440393817) (lf 7674512145478718750734) (lf 22541129293831)) (node (lf 11142112669538808283150) (lf 3424633) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128107668906181) (lf 1135024766928781398) (lf 128107668906181) (lf 128107668906181)) (node (lf 1990887) (lf 1144008871808335916) (lf 1990887) (lf 1990887))) (node (node (lf 10671480967) (lf 17114833145) (lf 8560118003799113007142) (lf 10671480967)) (node (lf 1499191) (lf 11678277678) (lf 1499191) (lf 1499191)) (node (lf 999913480043151502) (lf 1144052852273938448) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 66527500509225) (lf 1130484879457419272) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1286299) (lf 3178789) (lf 1286299) (lf 1286299)) (node (lf 1548459) (lf 89620801388574) (lf 1548459) (lf 1548459)) (node (lf 119311441748119) (lf 138550143057966) (lf 119311441748119) (lf 119311441748119)) (node (lf 1957999) (lf 1130531059885998102) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1335435) (lf 139104933028021) (lf 1099005862830047336) (lf 1335435)) (node (lf 31338833174537) (lf 3440993) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217821732469624815622) (lf 1135007172595253302) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523620447) (lf 9150485867354883948574) (lf 8523620447) (lf 8523620447))) (node (node (lf 13422895236) (lf 16712130793) (lf 7305658328797149446158) (lf 13422895236)) (node (lf 16107552940) (lf 3473791) (lf 16107552940) (lf 16107552940)) (node (lf 13758980235) (lf 1144046255204073539) (lf 13758980235) (lf 13758980235)) (node (lf 7315693605) (lf 9150485876150976970798) (lf 7315693605) (lf 7315693605))) (node (node (lf 3422740499) (lf 3162371) (lf 9076843020541638803512) (lf 3422740499)) (node (lf 105015777091751) (lf 13423370312) (lf 105015777091751) (lf 105015777091751)) (node (lf 12396716473473078755400) (lf 10603528222) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1117020816129425608) (lf 1130531058946473992) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 8117414155484147122316) (lf 3391789) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074925) (lf 1144021518340046878) (lf 4094074925) (lf 4094074925)) (node (lf 9076770979996205891734) (lf 123157516910646) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114734831) (lf 1130531060825522212) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 10000343173) (lf 69826975260759) (lf 8560027915313891016712) (lf 10000343173)) (node (lf 11745468587) (lf 3342697) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852103) (lf 918844280247222339) (lf 48933703852103) (lf 48933703852103)) (node (lf 12986944728738600517712) (lf 1116992771199516712) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42333143965709) (lf 9187586568371679461560) (lf 7969930266636251168782) (lf 42333143965709)) (node (lf 1482805) (lf 100066497314832) (lf 1482805) (lf 1482805)) (node (lf 114912724082885) (lf 14362001424) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449944167) (lf 900819985864589366) (lf 7449944167) (lf 7449944167))) (node (node (lf 10537312403) (lf 3211529) (lf 9002983999846767853648) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 16107724912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16309215443) (lf 12080021544) (lf 16309215443) (lf 16309215443)) (node (lf 68726792478765) (lf 1130537656284774412) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1835164) (lf 3359035) (lf 1835164) (lf 1835164)) (node (lf 4362592287) (lf 136350381572136) (lf 4362592287) (lf 4362592287)) (node (lf 136904298930391) (lf 131954818023496) (lf 136904298930391) (lf 136904298930391)) (node (lf 1657386792662171728) (lf 1130537658029604902) (lf 1657386792662171728) (lf 1657386792662171728)))) (node (node (node (lf 4764852231) (lf 136905775440055) (lf 8560262102494514708488) (lf 4764852231)) (node (lf 15906218155) (lf 3539313) (lf 15906218155) (lf 15906218155)) (node (lf 99135754527527676485877828) (lf 1117004865827602499) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 942181) (lf 1135019264605519912) (lf 942181) (lf 942181))) (node (node (lf 918828892453707914) (lf 16980549821) (lf 6789149506826970382372) (lf 918828892453707914)) (node (lf 134702322573461) (lf 138549404860432) (lf 134702322573461) (lf 134702322573461)) (node (lf 8707854109071898083468) (lf 1080959575597105168) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911015) (lf 9150666034429723279432) (lf 16040911015) (lf 16040911015))) (node (node (lf 10256777044239291965446) (lf 3277077) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 136351858475188) (lf 900827138327379996) (lf 136351858475188) (lf 136351858475188)) (node (lf 1098999269854691524) (lf 112161729380396) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 130307900154029) (lf 1130504671472320532) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 88255274414891845003001860) (lf 3293509) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441187619047702584) (lf 1116987276527599660) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1827037) (lf 136354475212896) (lf 1827037) (lf 1827037)) (node (lf 16175177937) (lf 972885282054144068) (lf 16175177937) (lf 16175177937))))) (node (node (node (node (lf 548883) (lf 66528306044981) (lf 1130533262801600592) (lf 548883)) (node (lf 100617059360903) (lf 3211609) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713432342661) (lf 1080971125033140276) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843421) (lf 9297969746852769595420) (lf 1843421) (lf 1843421))) (node (node (lf 40134926016521) (lf 66528440164409) (lf 7231799294908138962958) (lf 40134926016521)) (node (lf 16040452267) (lf 3219847) (lf 16040452267) (lf 16040452267)) (node (lf 119311039013001) (lf 1080987066810892384) (lf 119311039013001) (lf 119311039013001)) (node (lf 1925315) (lf 8265060173910305767468) (lf 1925315) (lf 1925315))) (node (node (lf 9346855575561) (lf 17114800353) (lf 9002947947960004640806) (lf 9346855575561)) (node (lf 65424767508503) (lf 12080144436) (lf 65424767508503) (lf 65424767508503)) (node (lf 1071978770662473870) (lf 95667980976156) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 108807751456828358694338600) (lf 747682759421771784) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1286173) (lf 3326245) (lf 1286173) (lf 1286173)) (node (lf 2056383) (lf 963859941058854942) (lf 2056383) (lf 2056383)) (node (lf 119311441649815) (lf 109963242962996) (lf 119311441649815) (lf 119311441649815)) (node (lf 62129856897071) (lf 747687708499165220) (lf 62129856897071) (lf 62129856897071)))) (node (node (node (lf 1089541) (lf 16980549861) (lf 1130537662727225452) (lf 1089541)) (node (lf 57728185999397) (lf 3539297) (lf 57728185999397) (lf 57728185999397)) (node (lf 13490512007) (lf 112161125400640) (lf 13490512007) (lf 13490512007)) (node (lf 8523603999) (lf 900814488306286632) (lf 8523603999) (lf 8523603999))) (node (node (lf 5033287691) (lf 136905775456441) (lf 8781397854696597929998) (lf 5033287691)) (node (lf 1466419) (lf 112161125400643) (lf 1466419) (lf 1466419)) (node (lf 44535388921869) (lf 1144050653250650179) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906709733) (lf 9371909855430677545006) (lf 15906709733) (lf 15906709733))) (node (node (lf 12013723795) (lf 3260675) (lf 7969885260326791331908) (lf 12013723795)) (node (lf 135802102669479) (lf 13691805772) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101206733) (lf 100066161770526) (lf 15101206733) (lf 15101206733)) (node (lf 7449976939) (lf 1130538755527983112) (lf 7449976939) (lf 7449976939))) (node (node (lf 10551960982613777399830) (lf 3457327) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107757) (lf 98966985670696) (lf 8389107757) (lf 8389107757)) (node (lf 53332287348809) (lf 139650191573046) (lf 53332287348809) (lf 53332287348809)) (node (lf 140203773485231) (lf 1130538757407031332) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 11074117765) (lf 69826975162423) (lf 8560036922513145774088) (lf 11074117765)) (node (lf 15772016811) (lf 3260781) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964745) (lf 1080973874818842696) (lf 48933166964745) (lf 48933166964745)) (node (lf 1585320401457315920) (lf 136347495432232) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 81000834017446539126980612) (lf 1007731) (lf 9076861011850404134926) (lf 81000834017446539126980612)) (node (lf 31339638464533) (lf 109964249595920) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510062301381) (lf 16912449552) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986864231) (lf 9298239977124063477814) (lf 7986864231) (lf 7986864231))) (node (node (lf 12147990677) (lf 3326217) (lf 9076843038133824847960) (lf 12147990677)) (node (lf 31339772813353) (lf 16644595832) (lf 31339772813353) (lf 31339772813353)) (node (lf 16443449555) (lf 13690830888) (lf 16443449555) (lf 16443449555)) (node (lf 68727060930637) (lf 1130493675953225742) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 352291) (lf 3350935) (lf 352291) (lf 352291)) (node (lf 8523341879) (lf 139648916504616) (lf 8523341879) (lf 8523341879)) (node (lf 16711885001) (lf 117661435084876) (lf 16711885001) (lf 16711885001)) (node (lf 16175194349) (lf 1130517868027969592) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 9597689991) (lf 140204310323415) (lf 8707529812508821061644) (lf 9597689991)) (node (lf 15906218149) (lf 3228021) (lf 15906218149) (lf 15906218149)) (node (lf 119310502125765) (lf 1144026466477916236) (lf 119310502125765) (lf 119310502125765)) (node (lf 843843) (lf 1117024657037197352) (lf 843843) (lf 843843))) (node (node (lf 17043571204107) (lf 9335178535360133824700) (lf 8560118002699601379364) (lf 17043571204107)) (node (lf 101716973625493) (lf 10469531676) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040730823) (lf 100059853537296) (lf 16040730823) (lf 16040730823)) (node (lf 9076870068535266164902) (lf 8855401037858544992332) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 100615985488007) (lf 3277079) (lf 100615985488007) (lf 100615985488007)) (node (lf 16644513972) (lf 1116978477548462108) (lf 16644513972) (lf 16644513972)) (node (lf 1098999269451923604) (lf 136350985551916) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 139104396091565) (lf 1130522263658627092) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 125905692565637) (lf 3227975) (lf 125905692565637) (lf 125905692565637)) (node (lf 565315) (lf 95668450885678) (lf 565315) (lf 565315)) (node (lf 1810587) (lf 138554572243056) (lf 1810587) (lf 1810587)) (node (lf 1974481) (lf 1130534361507938372) (lf 1974481) (lf 1974481))))) (node (node (node (node (lf 1204357) (lf 13724918087124272316468) (lf 1044953871208480856) (lf 1204357)) (node (lf 819750800901554310) (lf 3359067) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15369609413) (lf 918834390481076278) (lf 15369609413) (lf 15369609413)) (node (lf 1810637) (lf 8265060165114212745244) (lf 1810637) (lf 1810637))) (node (node (lf 9740205152082650513412) (lf 66527500640313) (lf 8559964868217642598414) (lf 9740205152082650513412)) (node (lf 12819226767) (lf 3441021) (lf 12819226767) (lf 12819226767)) (node (lf 7969930299079227113608) (lf 1135030262339436640) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8929278100447367282850) (lf 9371909854331165917228) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1224988445433233416) (lf 16980517089) (lf 9076689898154307928120) (lf 1224988445433233416)) (node (lf 65425170161703) (lf 12214362166) (lf 65425170161703) (lf 65425170161703)) (node (lf 44535388905489) (lf 109961632350236) (lf 44535388905489) (lf 44535388905489)) (node (lf 136904835915977) (lf 1130511267736879112) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10478164998020038606860) (lf 3260711) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056363) (lf 1080950779504255006) (lf 2056363) (lf 2056363)) (node (lf 135804116164759) (lf 131953475846196) (lf 135804116164759) (lf 135804116164759)) (node (lf 13503584177088541573222) (lf 891802896575283236) (lf 13503584177088541573222) (lf 13503584177088541573222)))) (node (node (node (lf 4630585349) (lf 9298276040563618513076) (lf 1130538762238869612) (lf 4630585349)) (node (lf 10920940896786378440740) (lf 3260771) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 14430036103) (lf 123158389325888) (lf 14430036103) (lf 14430036103)) (node (lf 15101321375) (lf 900815587817930792) (lf 15101321375) (lf 15101321375))) (node (node (lf 7453250302387237781643) (lf 16712114361) (lf 7674674275065304383502) (lf 7453250302387237781643)) (node (lf 92487031301390908245950482) (lf 1597456) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132727140365) (lf 327696) (lf 51132727140365) (lf 51132727140365)) (node (lf 16443613413) (lf 7527172400960118521908) (lf 16443613413) (lf 16443613413))) (node (node (lf 29139004465171) (lf 3326211) (lf 8560262135479863541828) (lf 29139004465171)) (node (lf 135801968418967) (lf 14362894422) (lf 135801968418967) (lf 135801968418967)) (node (lf 16175079633) (lf 117658348077086) (lf 16175079633) (lf 16175079633)) (node (lf 15906726091) (lf 1130504670935449612) (lf 15906726091) (lf 15906726091))) (node (node (lf 14966579351) (lf 3424565) (lf 14966579351) (lf 14966579351)) (node (lf 16980091061) (lf 109955995164712) (lf 16980091061) (lf 16980091061)) (node (lf 1549291054346977352) (lf 15033172032) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16040911023) (lf 1130512369261789222) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 13221798021) (lf 113038991888536552793096246) (lf 7969876220142187741192) (lf 13221798021)) (node (lf 59926403915789) (lf 3244399) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120437257) (lf 963882483530252364) (lf 44535120437257) (lf 44535120437257)) (node (lf 1843423) (lf 1080973869248479272) (lf 1843423) (lf 1843423))) (node (node (lf 112711552835723) (lf 2056427) (lf 7674584207470803320854) (lf 112711552835723)) (node (lf 93091568025198314593337380) (lf 117653516083216) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130306960629957) (lf 1134993975837704208) (lf 130306960629957) (lf 130306960629957)) (node (lf 7986798631) (lf 1144050653250650176) (lf 7986798631) (lf 7986798631))) (node (node (lf 30238650327059) (lf 3244303) (lf 9076897090125446414440) (lf 30238650327059)) (node (lf 66524279136297) (lf 16913031292) (lf 66524279136297) (lf 66524279136297)) (node (lf 16443482329) (lf 16643981352) (lf 16443482329) (lf 16443482329)) (node (lf 68726792429613) (lf 891797947900542990) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1400995) (lf 3473729) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 810742501865848876) (lf 12819292335) (lf 12819292335)) (node (lf 761939) (lf 138552156323916) (lf 761939) (lf 761939)) (node (lf 16175194345) (lf 1130534360702631992) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 10134610055) (lf 9372063017957968363734) (lf 8707610877302113878028) (lf 10134610055)) (node (lf 103915460010125) (lf 3162487) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035271) (lf 1008923970718318659) (lf 128107132035271) (lf 128107132035271)) (node (lf 942115) (lf 7379481350381815316524) (lf 942115) (lf 942115))) (node (node (lf 9961376916589078724614) (lf 14093884496544902529086) (lf 8560226089090658467876) (lf 9961376916589078724614)) (node (lf 134702859460773) (lf 13087522846) (lf 134702859460773) (lf 134702859460773)) (node (lf 16040681671) (lf 131948912050192) (lf 16040681671) (lf 16040681671)) (node (lf 57731273269289) (lf 9298276018015710412876) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 819742003734659206) (lf 3391773) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1007677) (lf 1144000075715338268) (lf 1007677) (lf 1007677)) (node (lf 52232775720983) (lf 100067235512366) (lf 52232775720983) (lf 52232775720983)) (node (lf 130307497500845) (lf 1130537656821645332) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1026915284114751620) (lf 3457353) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1614019) (lf 1080959575597277230) (lf 1614019) (lf 1614019)) (node (lf 1728715) (lf 139654889193596) (lf 1728715) (lf 1728715)) (node (lf 111830139851395719213236274) (lf 1130517868967493702) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))))) (node (node (node (node (node (lf 155653) (lf 16577880243) (lf 1130534361642156102) (lf 155653)) (node (lf 30239724199943) (lf 3539277) (lf 30239724199943) (lf 30239724199943)) (node (lf 11953940561512800755778) (lf 98966985769012) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1810525) (lf 7527055294175667142684) (lf 1810525) (lf 1810525))) (node (node (lf 13356032135) (lf 9372058511608756486326) (lf 9076861010750892507148) (lf 13356032135)) (node (lf 61026049810471) (lf 3309943) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311039013061) (lf 1117010366271782998) (lf 119311039013061) (lf 119311039013061)) (node (lf 1876163) (lf 8855247897879028072492) (lf 1876163) (lf 1876163))) (node (node (lf 10671480971) (lf 17114783967) (lf 9076861023945032040484) (lf 10671480971)) (node (lf 9002839869819446395028) (lf 11543273516) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16040648847) (lf 1135030259721961488) (lf 16040648847) (lf 16040648847)) (node (lf 66528037642313) (lf 138004682096667) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7896026205551422750854) (lf 3408159) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 94905178124558540946620442) (lf 810737553727979550) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 103367511432038939215151174) (lf 123156980039726) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9298240007368015970476) (lf 1130511268676403222) (lf 9298240007368015970476) (lf 9298240007368015970476)))) (node (node (node (lf 1335431) (lf 139104664576181) (lf 1130538760896692312) (lf 1335431)) (node (lf 31338833174565) (lf 3318163) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736550504451858498) (lf 1080963977066709046) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16980353181) (lf 7379472335485979164702) (lf 16980353181) (lf 16980353181))) (node (node (lf 109960357789828) (lf 16712130805) (lf 7674584203072756809742) (lf 109960357789828)) (node (lf 16174669997) (lf 3383707) (lf 16174669997) (lf 16174669997)) (node (lf 1663051) (lf 1117024657037197379) (lf 1663051) (lf 1663051)) (node (lf 7047258149) (lf 918829986595995694) (lf 7047258149) (lf 7047258149))) (node (node (lf 1543675923) (lf 139654890127584) (lf 9002983986652628320312) (lf 1543675923)) (node (lf 101717107957927) (lf 1597504) (lf 101717107957927) (lf 101717107957927)) (node (lf 53331750363153) (lf 136349911810076) (lf 53331750363153) (lf 53331750363153)) (node (lf 9150666052579048063176) (lf 972862740790706184) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14832345229) (lf 3244331) (lf 14832345229) (lf 14832345229)) (node (lf 4362575917) (lf 1134993975838007326) (lf 4362575917) (lf 4362575917)) (node (lf 9076798002144061571270) (lf 109963377180726) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507192090799) (lf 1130517866685792292) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 4630683653) (lf 69827109511255) (lf 6125057697579801018376) (lf 4630683653)) (node (lf 3154485291) (lf 3228009) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964805) (lf 138549404860480) (lf 48933166964805) (lf 48933166964805)) (node (lf 1826975) (lf 900819985864507432) (lf 1826975) (lf 1826975))) (node (node (lf 15944059559941) (lf 16712016057) (lf 8707754993589701623822) (lf 15944059559941)) (node (lf 16308953267) (lf 95668450738192) (lf 16308953267) (lf 16308953267)) (node (lf 100344827885064449117683724) (lf 524304) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15369543845) (lf 9298077846437966217268) (lf 15369543845) (lf 15369543845))) (node (node (lf 1243022085866012676) (lf 3514795) (lf 8560262136579375169606) (lf 1243022085866012676)) (node (lf 9076653869361651925158) (lf 16107044899) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761491) (lf 139648580960286) (lf 1761491) (lf 1761491)) (node (lf 68727060930667) (lf 1130522263121756172) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 15033680028) (lf 3211577) (lf 15033680028) (lf 15033680028)) (node (lf 1564735) (lf 117658683621416) (lf 1564735) (lf 1564735)) (node (lf 14564384969) (lf 112163608428616) (lf 14564384969) (lf 14564384969)) (node (lf 62129856946257) (lf 1130531060959739942) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 4764803079) (lf 140204444672215) (lf 8707754990291166740488) (lf 4764803079)) (node (lf 11068532865973856010252) (lf 3408241) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 48933703852041) (lf 1080976068271767619) (lf 48933703852041) (lf 48933703852041)) (node (lf 1843417) (lf 1008918473160097832) (lf 1843417) (lf 1843417))) (node (node (lf 774704907278172292) (lf 14020088513050138345532) (lf 9076626829067826954262) (lf 774704907278172292)) (node (lf 101716973740181) (lf 136350381572112) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707800064226900869260) (lf 1135001672419213328) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638257831) (lf 9371864833728054919240) (lf 15638257831) (lf 15638257831))) (node (node (lf 10256632915856606773254) (lf 3490065) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11511308765289750364200) (lf 85766403588124) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 16443482309) (lf 100067101294636) (lf 16443482309) (lf 16443482309)) (node (lf 132507057873069) (lf 1130533258372415502) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 88253503491431971867082756) (lf 3195205) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325151) (lf 1008900885470511148) (lf 17114325151) (lf 17114325151)) (node (lf 778315) (lf 138552827412566) (lf 778315) (lf 778315)) (node (lf 16175177961) (lf 936856485035114564) (lf 16175177961) (lf 16175177961))))) (node (node (node (node (lf 286727) (lf 66528306159669) (lf 1130522267685158992) (lf 286727)) (node (lf 88859811084653856798556166) (lf 3424599) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953940561512599404548) (lf 963869282075697204) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8389369933) (lf 9371729701549977747484) (lf 8389369933) (lf 8389369933))) (node (node (lf 40133315338247) (lf 66528440393785) (lf 6051207674188580175886) (lf 40133315338247)) (node (lf 11142328850567594852366) (lf 3449251) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119310502109321) (lf 1144031964036055126) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892547) (lf 7527172396562072010796) (lf 1892547) (lf 1892547))) (node (node (lf 11745222791) (lf 17114833137) (lf 8707691956389057855526) (lf 11745222791)) (node (lf 31339772796967) (lf 11677491246) (lf 31339772796967) (lf 31339772796967)) (node (lf 1071971074081079438) (lf 86871887822876) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 108807751488355205487820872) (lf 1130485978969063432) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1302683) (lf 3195173) (lf 1302683) (lf 1302683)) (node (lf 2056381) (lf 900827138461597726) (lf 2056381) (lf 2056381)) (node (lf 122610110881991) (lf 139649654702126) (lf 122610110881991) (lf 122610110881991)) (node (lf 69826572574827) (lf 1130533258909286422) (lf 69826572574827) (lf 69826572574827)))) (node (node (node (lf 1597579) (lf 16712114405) (lf 1130537662458789992) (lf 1597579)) (node (lf 57728185999399) (lf 3473761) (lf 57728185999399) (lf 57728185999399)) (node (lf 12027736550504384708614) (lf 1144014371850010678) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6510338079) (lf 9150548917749667250206) (lf 6510338079) (lf 6510338079))) (node (node (lf 1138699) (lf 16712130777) (lf 7674593210272011567118) (lf 1138699)) (node (lf 16107552940) (lf 3506559) (lf 16107552940) (lf 16107552940)) (node (lf 1925323) (lf 1144046259834699888) (lf 1925323) (lf 1925323)) (node (lf 7852564549) (lf 8855355985369596788782) (lf 7852564549) (lf 7852564549))) (node (node (lf 10134659219) (lf 3187075) (lf 9076861034940148318264) (lf 10134659219)) (node (lf 105015777091735) (lf 13690830883) (lf 105015777091735) (lf 105015777091735)) (node (lf 12396644407632368042000) (lf 94568603549726) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1117024664621465800) (lf 1130533257969762312) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1302559) (lf 3457325) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 94560953106467) (lf 4094074909) (lf 4094074909)) (node (lf 9076798002144061472918) (lf 131953610063926) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140203907735727) (lf 1130533259848810532) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 11074084997) (lf 69826975260727) (lf 6789149491433807593480) (lf 11074084997)) (node (lf 11611234443) (lf 3178861) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874311) (lf 918844288233209928) (lf 57729796874311) (lf 57729796874311)) (node (lf 12986944728738600517712) (lf 1135007169977434152) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42334217707533) (lf 2056315) (lf 8560226076996030562318) (lf 42334217707533)) (node (lf 31339638579237) (lf 10939269136) (lf 31339638579237) (lf 31339638579237)) (node (lf 130306155323595) (lf 15033171984) (lf 130306155323595) (lf 130306155323595)) (node (lf 7986815079) (lf 7896107283534492270646) (lf 7986815079) (lf 7986815079))) (node (node (lf 12147925139) (lf 3227913) (lf 9003056057440805912656) (lf 12147925139)) (node (lf 9076653868811560468630) (lf 16643981347) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430134419) (lf 12214255656) (lf 14430134419) (lf 14430134419)) (node (lf 68727060930661) (lf 1130538755796418572) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1335331) (lf 3391803) (lf 1335331) (lf 1335331)) (node (lf 8523358271) (lf 136352529055784) (lf 8523358271) (lf 8523358271)) (node (lf 136903762043081) (lf 136352864600136) (lf 136903762043081) (lf 136903762043081)) (node (lf 1657386792662138960) (lf 1130538757541249062) (lf 1657386792662138960) (lf 1657386792662138960)))) (node (node (node (lf 2617434119) (lf 136905775308983) (lf 8707836055084459556872) (lf 2617434119)) (node (lf 95119232770189) (lf 3391859) (lf 95119232770189) (lf 95119232770189)) (node (lf 99135754491495030974873608) (lf 1117004870861127756) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 827459) (lf 1144026463994478632) (lf 827459) (lf 827459))) (node (node (lf 7527046286980775231620) (lf 16980484285) (lf 7674593222366639472676) (lf 7527046286980775231620)) (node (lf 103916265447589) (lf 139648916504592) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027415751) (lf 98960341893136) (lf 14027415751) (lf 14027415751)) (node (lf 16577781959) (lf 9298239987019668127816) (lf 16577781959) (lf 16577781959))) (node (node (lf 100615985488019) (lf 3326229) (lf 100615985488019) (lf 100615985488019)) (node (lf 136351858475188) (lf 1080953531236483100) (lf 136351858475188) (lf 136351858475188)) (node (lf 990910679371776148) (lf 117659287601196) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 132507057823949) (lf 1130511268542185492) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 88255274414894044026257412) (lf 3342661) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 175926223028284) (lf 1135001675037114412) (lf 175926223028284) (lf 175926223028284)) (node (lf 1810643) (lf 138553498501216) (lf 1810643) (lf 1810643)) (node (lf 16175145169) (lf 1130522266879852612) (lf 16175145169) (lf 16175145169))))) (node (node (node (node (lf 77978150488493595035746308) (lf 68727329300533) (lf 1130534362313244752) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 3277145) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369576645) (lf 1116991671687995444) (lf 15369576645) (lf 15369576645)) (node (lf 15101305037) (lf 7896026204447548293148) (lf 15101305037) (lf 15101305037))) (node (node (lf 9740061023700435124228) (lf 66528306077785) (lf 7305586271203111387150) (lf 9740061023700435124228)) (node (lf 12819226791) (lf 3375485) (lf 12819226791) (lf 12819226791)) (node (lf 128107132035209) (lf 1080987063388209219) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925283) (lf 9150503889449974857772) (lf 1925283) (lf 1925283))) (node (node (lf 44531361898509) (lf 17114734817) (lf 9076861025044543668262) (lf 44531361898509)) (node (lf 30239992635415) (lf 13087703092) (lf 30239992635415) (lf 30239992635415)) (node (lf 1712209) (lf 98966515908636) (lf 1712209) (lf 1712209)) (node (lf 108807751488355205487591464) (lf 1130494775062216712) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 33537050976269) (lf 3162407) (lf 33537050976269) (lf 33537050976269)) (node (lf 1466539) (lf 963857187447791646) (lf 1466539) (lf 1466539)) (node (lf 135804250415255) (lf 112162266251316) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826572574767) (lf 1130494776941264932) (lf 69826572574767) (lf 69826572574767)))) (node (node (node (lf 872488965) (lf 139104664461493) (lf 1108015258624950299) (lf 872488965)) (node (lf 57727112224777) (lf 3162467) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023060679) (lf 117658683621440) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101321431) (lf 918828887084204072) (lf 15101321431) (lf 15101321431))) (node (node (lf 9597722763) (lf 136905775325369) (lf 9002758783581515202574) (lf 9597722763)) (node (lf 3691421747) (lf 286736) (lf 3691421747) (lf 3691421747)) (node (lf 59928820162629) (lf 1144052854756982908) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443580645) (lf 9371954891426951331886) (lf 16443580645) (lf 16443580645))) (node (node (lf 14161207443) (lf 3285391) (lf 8560181070686570725444) (lf 14161207443)) (node (lf 135802102669463) (lf 14362001443) (lf 135802102669463) (lf 135802102669463)) (node (lf 16174948557) (lf 10603724830) (lf 16174948557) (lf 16174948557)) (node (lf 7315742763) (lf 1130484879725854732) (lf 7315742763) (lf 7315742763))) (node (node (lf 10551960982613777399822) (lf 3277107) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107741) (lf 100066497314856) (lf 8389107741) (lf 8389107741)) (node (lf 66526963769431) (lf 13422362688) (lf 66526963769431) (lf 66526963769431)) (node (lf 16040943791) (lf 1130504672680280102) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 13221601413) (lf 69826975031351) (lf 8560117987306438590472) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 3309933) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 1135017070347386952) (lf 57729259986953) (lf 57729259986953)) (node (lf 1585320401323098192) (lf 918844280247222312) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 81000834017453136196747268) (lf 2072827) (lf 7674584206371291693076) (lf 81000834017453136196747268)) (node (lf 64325255864357) (lf 112161125400592) (lf 64325255864357) (lf 64325255864357)) (node (lf 130306155323589) (lf 17046683664) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927751) (lf 918844280247222336) (lf 7449927751) (lf 7449927751))) (node (node (lf 12147925125) (lf 3195149) (lf 9076861052532334362712) (lf 12147925125)) (node (lf 66524279136309) (lf 16912449571) (lf 66524279136309) (lf 66524279136309)) (node (lf 16443400389) (lf 14362001448) (lf 16443400389) (lf 16443400389)) (node (lf 68727060930605) (lf 747682759824424974) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 417827) (lf 3375425) (lf 417827) (lf 417827)) (node (lf 4228243487) (lf 139646432993320) (lf 4228243487) (lf 4228243487)) (node (lf 136904298930377) (lf 123158993305676) (lf 136904298930377) (lf 136904298930377)) (node (lf 16175194349) (lf 1130522266074546232) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 10134560903) (lf 140204310323383) (lf 7674584201973245181964) (lf 10134560903)) (node (lf 12684992653) (lf 3277173) (lf 12684992653) (lf 12684992653)) (node (lf 128106595147973) (lf 1144026463994478659) (lf 128106595147973) (lf 128106595147973)) (node (lf 843811) (lf 1135043453861691432) (lf 843811) (lf 843811))) (node (node (lf 17043571204103) (lf 2089087) (lf 7674728330355460833316) (lf 17043571204103)) (node (lf 134702591025317) (lf 13087506460) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027382927) (lf 1116992771199516688) (lf 14027382927) (lf 14027382927)) (node (lf 1908841) (lf 9150548943038434689100) (lf 1908841) (lf 1908841))) (node (node (lf 118208171532423) (lf 3293463) (lf 118208171532423) (lf 118208171532423)) (node (lf 516157) (lf 1134992876326379548) (lf 516157) (lf 516157)) (node (lf 1098999269854576788) (lf 138550008840236) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 132507057627309) (lf 1130531059751780372) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 125906229436549) (lf 3260743) (lf 125906229436549) (lf 125906229436549)) (node (lf 581699) (lf 918829992434565166) (lf 581699) (lf 581699)) (node (lf 1827027) (lf 139654083887216) (lf 1827027) (lf 1827027)) (node (lf 1990771) (lf 1130537660042870852) (lf 1990771) (lf 1990771))))) (node (node (node (node (lf 1335429) (lf 13724936103172250566708) (lf 1130531064315183192) (lf 1335429)) (node (lf 1035927981531652258) (lf 3391835) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13758931077) (lf 918834384642531382) (lf 13758931077) (lf 13758931077)) (node (lf 2072797) (lf 9150548916650155622428) (lf 2072797) (lf 2072797))) (node (node (lf 9740205152083120300038) (lf 13872496543863466164280) (lf 8707538820807587446798) (lf 9740205152083120300038)) (node (lf 16040583343) (lf 3473789) (lf 16040583343) (lf 16040583343)) (node (lf 8560226109437932765320) (lf 1135030264486920288) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1876069) (lf 9298239971626505338924) (lf 1876069) (lf 1876069))) (node (node (lf 1225023080250851340) (lf 16712081633) (lf 7969930289725995352120) (lf 1225023080250851340)) (node (lf 65424633159703) (lf 13087719478) (lf 65424633159703) (lf 65424633159703)) (node (lf 62128917192781) (lf 112160655638556) (lf 62128917192781) (lf 62128917192781)) (node (lf 136905372803301) (lf 891797947497889800) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10537312397) (lf 3309863) (lf 10537312397) (lf 10537312397)) (node (lf 2056347) (lf 1080971123556745246) (lf 2056347) (lf 2056347)) (node (lf 135804653068487) (lf 136351522422836) (lf 135804653068487) (lf 135804653068487)) (node (lf 110621361578709332567834670) (lf 1130512369127571492) (lf 110621361578709332567834670) (lf 110621361578709332567834670)))) (node (node (node (lf 1409392645) (lf 2023543) (lf 1130537662861443182) (lf 1409392645)) (node (lf 89464347826474012186542088) (lf 3309923) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 15503777927) (lf 131952334995520) (lf 15503777927) (lf 15503777927)) (node (lf 1827031) (lf 1116988373152940072) (lf 1827031) (lf 1827031))) (node (node (lf 1155085) (lf 136905641238745) (lf 7305793436785970806798) (lf 1155085)) (node (lf 12282405043) (lf 89620801110032) (lf 12282405043) (lf 12282405043)) (node (lf 59928820162573) (lf 11543085072) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906676933) (lf 8855337974269622157364) (lf 15906676933) (lf 15906676933))) (node (node (lf 29139004465157) (lf 3350935) (lf 9076861041537218084932) (lf 29139004465157)) (node (lf 105015642742935) (lf 15033172003) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709085556937) (lf 123155906297886) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040943819) (lf 1130511268005314572) (lf 16040943819) (lf 16040943819))) (node (node (lf 12819095695) (lf 3473717) (lf 12819095695) (lf 12819095695)) (node (lf 12684992669) (lf 109964249595944) (lf 12684992669) (lf 12684992669)) (node (lf 1549304248486510664) (lf 16107044928) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 17114718383) (lf 936839992360697894) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 1105927) (lf 140204444672243) (lf 8560172030501967134728) (lf 1105927)) (node (lf 11068316684945203691532) (lf 3285391) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57730333745221) (lf 1008918477656555596) (lf 57730333745221) (lf 57730333745221)) (node (lf 15101305041) (lf 1117002666804314152) (lf 15101305041) (lf 15101305041))) (node (node (lf 95118293049477) (lf 2072701) (lf 7305658333195195957270) (lf 95118293049477)) (node (lf 93091568025198314593337364) (lf 117660831105040) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121509793800333) (lf 1144001175226662928) (lf 121509793800333) (lf 121509793800333)) (node (lf 6912794663) (lf 1144052852273938496) (lf 6912794663) (lf 6912794663))) (node (node (lf 47830836371475) (lf 3260687) (lf 9076870070726705397868) (lf 47830836371475)) (node (lf 35737953542185) (lf 17046683683) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832836757) (lf 16912449576) (lf 14832836757) (lf 14832836757)) (node (lf 68726792233005) (lf 1130512367651176462) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1466531) (lf 3506497) (lf 1466531) (lf 1466531)) (node (lf 12819292319) (lf 819749701120606252) (lf 12819292319) (lf 12819292319)) (node (lf 761931) (lf 139651667968076) (lf 761931) (lf 761931)) (node (lf 1974511) (lf 1130537659237564472) (lf 1974511) (lf 1974511)))) (node (node (node (lf 11208351879) (lf 9372063017957968363702) (lf 8707691942095406694412) (lf 11208351879)) (node (lf 130303739076749) (lf 3211639) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614601) (lf 1008923977362178134) (lf 114912455614601) (lf 114912455614601)) (node (lf 106994141370981130044981282) (lf 9297942734051098345516) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9961448974183116652550) (lf 14093884496544902398014) (lf 8707800041680603316260) (lf 9961448974183116652550)) (node (lf 134702322458773) (lf 1335336) (lf 134702322458773) (lf 134702322458773)) (node (lf 13624729743) (lf 136347495432208) (lf 13624729743) (lf 13624729743)) (node (lf 66528037642341) (lf 9372026971011221946454) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 963857191810515078) (lf 3473693) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 516139) (lf 89620801191966) (lf 516139) (lf 516139)) (node (lf 65426915254343) (lf 11677466670) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104127393965) (lf 1130538756333289492) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1026919682161262724) (lf 3375437) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630403) (lf 1116988373153112110) (lf 1630403) (lf 1630403)) (node (lf 2056403) (lf 7895918118056491204636) (lf 2056403) (lf 2056403)) (node (lf 16577896691) (lf 972886381565771846) (lf 16577896691) (lf 16577896691)))))) (node (node (node (node (node (lf 286725) (lf 9224480056519836713138) (lf 1130537660177088582) (lf 286725)) (node (lf 56628540203047) (lf 3244369) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953832472922519257092) (lf 918833290969448500) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 6510321741) (lf 7895990175650529263644) (lf 6510321741) (lf 6510321741))) (node (node (lf 7305658333200028598407) (lf 2039929) (lf 9076870017950147264524) (lf 7305658333200028598407)) (node (lf 34637770711055) (lf 3342711) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107132035269) (lf 1117010363385823299) (lf 128107132035269) (lf 128107132035269)) (node (lf 1876131) (lf 9297969755648862617644) (lf 1876131) (lf 1876131))) (node (node (lf 11745222795) (lf 17114718399) (lf 7674674288259443916838) (lf 11745222795)) (node (lf 9002857884217955877012) (lf 13087637548) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16040845455) (lf 1135039055815114768) (lf 16040845455) (lf 16040845455)) (node (lf 66528037642281) (lf 1130480481410842632) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 237595) (lf 3473695) (lf 237595) (lf 237595)) (node (lf 1564861) (lf 819744752982736926) (lf 1564861) (lf 1564861)) (node (lf 103366625961301253300994070) (lf 131953073193006) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9298226494919463764140) (lf 1130517865746268182) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 1597575) (lf 16443662517) (lf 1130533264412213352) (lf 1597575)) (node (lf 22542605918217) (lf 3375457) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027664485213765386246) (lf 1080963973643788342) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1826911) (lf 7379481342685233922078) (lf 1826911) (lf 1826911))) (node (node (lf 109960357789828) (lf 136905775554793) (lf 6789149494732342476814) (lf 109960357789828)) (node (lf 1425580) (lf 3408255) (lf 1425580) (lf 1425580)) (node (lf 1679563) (lf 1135039055815114819) (lf 1679563) (lf 1679563)) (node (lf 7852630117) (lf 1008901980485582894) (lf 7852630117) (lf 7852630117))) (node (node (lf 3422724115) (lf 139654621692128) (lf 9076770962947600744504) (lf 3422724115)) (node (lf 101717107957911) (lf 13422362659) (lf 101717107957911) (lf 101717107957911)) (node (lf 62127843385361) (lf 138548935098396) (lf 62127843385361) (lf 62127843385361)) (node (lf 1117024664621465828) (lf 1130522262853320712) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 14832607389) (lf 3326251) (lf 14832607389) (lf 14832607389)) (node (lf 4362575901) (lf 1144003926154002462) (lf 4362575901) (lf 4362575901)) (node (lf 8191327264458147414166) (lf 112162400469046) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16175194343) (lf 1130522264732368932) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 4630814725) (lf 69827109511223) (lf 6789140484234552836104) (lf 4630814725)) (node (lf 7181033515) (lf 3260777) (lf 7181033515) (lf 7181033515)) (node (lf 57729259987013) (lf 139648916504640) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114587295) (lf 963870381587218472) (lf 17114587295) (lf 17114587295))) (node (node (lf 42332338626565) (lf 16711884985) (lf 8781541969884674048014) (lf 42332338626565)) (node (lf 16308920467) (lf 98966985670672) (lf 16308920467) (lf 16308920467)) (node (lf 100344827939109294114947084) (lf 13422362640) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9003074085041038983332) (lf 9298239976024551850036) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1243022086335799300) (lf 3547567) (lf 9076861042636729712710) (lf 1243022086335799300)) (node (lf 9076653869361651925142) (lf 16107462768) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990867) (lf 11543085096) (lf 1990867) (lf 1990867)) (node (lf 62129722712141) (lf 1130531059214909452) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 15033680028) (lf 3277113) (lf 15033680028) (lf 15033680028)) (node (lf 4362592311) (lf 117660831105064) (lf 4362592311) (lf 4362592311)) (node (lf 16711885015) (lf 117661166649416) (lf 16711885015) (lf 16711885015)) (node (lf 62129856913489) (lf 1130533259983028262) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1543626759) (lf 140204444672183) (lf 7969930263337716285448) (lf 1543626759)) (node (lf 11611234469) (lf 3457393) (lf 11611234469) (lf 11611234469)) (node (lf 57729796874249) (lf 1080976073842098252) (lf 57729796874249) (lf 57729796874249)) (node (lf 1843409) (lf 1080976068271767592) (lf 1843409) (lf 1843409))) (node (node (lf 918820095354028164) (lf 114852565098911132447113276) (lf 7674737329858134196246) (lf 918820095354028164)) (node (lf 134702591025331) (lf 136347495456784) (lf 134702591025331) (lf 134702591025331)) (node (lf 8707854109071898132620) (lf 95661806960656) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577847527) (lf 8855401035659521736776) (lf 16577847527) (lf 16577847527))) (node (node (lf 10256777031044682629126) (lf 3522833) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 136901614297269) (lf 774708756574732316) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832672917) (lf 11543248940) (lf 14832672917) (lf 14832672917)) (node (lf 139104127639757) (lf 1130493676355878932) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 88255274414894044227608610) (lf 3227973) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1441187619047702584) (lf 1008913530458210348) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 778267) (lf 139652339056726) (lf 778267) (lf 778267)) (node (lf 16175177937) (lf 1130517868833275972) (lf 16175177937) (lf 16175177937))))) (node (node (node (node (lf 548871) (lf 68727329415221) (lf 1044949473161969744) (lf 548871)) (node (lf 88859811120682653817520134) (lf 3490135) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758963909) (lf 1008905283517022260) (lf 13758963909) (lf 13758963909)) (node (lf 6241755165) (lf 7896017197248293535772) (lf 6241755165) (lf 6241755165))) (node (node (lf 40134925950983) (lf 66528440295513) (lf 6124994650483552600078) (lf 40134925950983)) (node (lf 11745452199) (lf 3506553) (lf 11745452199) (lf 11745452199)) (node (lf 128106595131529) (lf 1144031961552699459) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892515) (lf 8855337969871575646252) (lf 1892515) (lf 1892515))) (node (node (lf 11745353871) (lf 17114833121) (lf 8781478932684030279718) (lf 11745353871)) (node (lf 31339772698647) (lf 13087653934) (lf 31339772698647) (lf 31339772698647)) (node (lf 1071978771065159822) (lf 10469310492) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 108807751488355205487820840) (lf 738675560167014408) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1269907) (lf 3260709) (lf 1269907) (lf 1269907)) (node (lf 1564851) (lf 918823944785068062) (lf 1564851) (lf 1564851)) (node (lf 122610110881943) (lf 100067638165556) (lf 122610110881943) (lf 122610110881943)) (node (lf 62129856929839) (lf 1130534358420930582) (lf 62129856929839) (lf 62129856929839)))) (node (node (node (lf 1335443) (lf 136905641205941) (lf 1130538761970434152) (lf 1335443)) (node (lf 57727112241161) (lf 3490145) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430052551) (lf 109962102112320) (lf 14430052551) (lf 14430052551)) (node (lf 8523604055) (lf 9371909846634584522782) (lf 8523604055) (lf 8523604055))) (node (node (lf 1006739467) (lf 16712130745) (lf 7969741115451901263886) (lf 1006739467)) (node (lf 1966254) (lf 3539327) (lf 1966254) (lf 1966254)) (node (lf 1663115) (lf 1135043453861691459) (lf 1663115) (lf 1663115)) (node (lf 7852564517) (lf 9298077843139431333934) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013707411) (lf 3195139) (lf 9076897063737167347768) (lf 12013707411)) (node (lf 135802505339063) (lf 13691543628) (lf 135802505339063) (lf 135802505339063)) (node (lf 12396716465226405969936) (lf 95668115193886) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1117024664621449416) (lf 1130534357481406472) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 10551816850382935736334) (lf 3522861) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389107765) (lf 94568939094056) (lf 8389107765) (lf 8389107765)) (node (lf 9076798001593970114710) (lf 136351656640566) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16175194287) (lf 1130534359360454692) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 13221568645) (lf 65428660084791) (lf 7674593206973476683784) (lf 13221568645)) (node (lf 15772000427) (lf 3195245) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453641) (lf 963880284506996808) (lf 44535120453641) (lf 44535120453641)) (node (lf 1585320401457348696) (lf 1144014369366392872) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 42334217805837) (lf 1024123) (lf 8781587005880947834894) (lf 42334217805837)) (node (lf 64324987412517) (lf 4496818192) (lf 64324987412517) (lf 64324987412517)) (node (lf 130305886871749) (lf 16107044880) (lf 130305886871749) (lf 130305886871749)) (node (lf 7047274567) (lf 9150485880549023481910) (lf 7047274567) (lf 7047274567))) (node (node (lf 99516339626117) (lf 3260681) (lf 9076861048134287851600) (lf 99516339626117)) (node (lf 1515577) (lf 16644333688) (lf 1515577) (lf 1515577)) (node (lf 16309182611) (lf 524328) (lf 16309182611) (lf 16309182611)) (node (lf 62129722662989) (lf 698140415144149006) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 303139) (lf 3473723) (lf 303139) (lf 303139)) (node (lf 4228309039) (lf 138549404860456) (lf 4228309039) (lf 4228309039)) (node (lf 15101272265) (lf 138551887888456) (lf 15101272265) (lf 15101272265)) (node (lf 1657386792527921232) (lf 1130511270958104632) (lf 1657386792527921232) (lf 1657386792527921232)))) (node (node (node (lf 4764917767) (lf 140204310421719) (lf 9076861008551869251592) (lf 4764917767)) (node (lf 12684992677) (lf 3178869) (lf 12684992677) (lf 12684992677)) (node (lf 99135754527527676485861384) (lf 1135019267223158860) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 827427) (lf 1117010363385823272) (lf 827427) (lf 827427))) (node (node (lf 918828892453707908) (lf 16980353213) (lf 8560036937906308562980) (lf 918828892453707908)) (node (lf 103916265447573) (lf 139651063988240) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027415695) (lf 1116991671687872528) (lf 14027415695) (lf 14027415695)) (node (lf 16577781927) (lf 9298276015816687157320) (lf 16577781927) (lf 16577781927))) (node (node (lf 118208171532435) (lf 3162391) (lf 118208171532435) (lf 118208171532435)) (node (lf 136351858475188) (lf 1080949679992627228) (lf 136351858475188) (lf 136351858475188)) (node (lf 1098999269854691476) (lf 123156845821996) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 132507057823917) (lf 1130512368053829652) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99517413499013) (lf 3162439) (lf 99517413499013) (lf 99517413499013)) (node (lf 175926223028280) (lf 1144008874291871788) (lf 175926223028280) (lf 175926223028280)) (node (lf 1810635) (lf 139653010145376) (lf 1810635) (lf 1810635)) (node (lf 1974505) (lf 1130531062973005892) (lf 1974505) (lf 1974505))))) (node (node (node (node (lf 1106053) (lf 13724936103172250681444) (lf 1130537660848177232) (lf 1106053)) (node (lf 127005338427527) (lf 3293529) (lf 127005338427527) (lf 127005338427527)) (node (lf 13490495621) (lf 1144013272338382900) (lf 13490495621) (lf 13490495621)) (node (lf 16980386013) (lf 9150485866255372320796) (lf 16980386013) (lf 16980386013))) (node (node (lf 9740205138888510980100) (lf 66528306077753) (lf 7674521152677973508110) (lf 9740205138888510980100)) (node (lf 11745419407) (lf 3391869) (lf 11745419407) (lf 11745419407)) (node (lf 128107668906121) (lf 1080987068958376032) (lf 128107668906121) (lf 128107668906121)) (node (lf 1990851) (lf 8855401020266358947884) (lf 1990851) (lf 1990851))) (node (node (lf 44531361898505) (lf 16980582641) (lf 7674737348549831868472) (lf 44531361898505)) (node (lf 65424633258007) (lf 12214255651) (lf 65424633258007) (lf 65424633258007)) (node (lf 53331750395977) (lf 100066027552796) (lf 53331750395977) (lf 53331750395977)) (node (lf 108807751488355205353373736) (lf 1130504670667014152) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10478020865789331144716) (lf 3211559) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056371) (lf 1008895937332641822) (lf 2056371) (lf 2056371)) (node (lf 135804116164807) (lf 117659824472116) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826438324271) (lf 1130504672546062372) (lf 69826438324271) (lf 69826438324271)))) (node (node (node (lf 1409359877) (lf 16980549813) (lf 1108015261108060268) (lf 1409359877)) (node (lf 57728185999369) (lf 3195235) (lf 57728185999369) (lf 57728185999369)) (node (lf 118210990497927) (lf 117653516083264) (lf 118210990497927) (lf 118210990497927)) (node (lf 1843423) (lf 1116987273641295912) (lf 1843423) (lf 1843423))) (node (node (lf 11476770955) (lf 16712114409) (lf 9076545759876487626766) (lf 11476770955)) (node (lf 3557187603) (lf 1335312) (lf 3557187603) (lf 3557187603)) (node (lf 44535388872717) (lf 10469212176) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241477) (lf 1135006070465888308) (lf 15638241477) (lf 15638241477))) (node (node (lf 7748434236364146507923) (lf 3293443) (lf 7969930296323065118788) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 14362632278) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101206729) (lf 109961766567966) (lf 15101206729) (lf 15101206729)) (node (lf 7449960491) (lf 1130493675819008012) (lf 7449960491) (lf 7449960491))) (node (node (lf 10671546511) (lf 3375413) (lf 10671546511) (lf 10671546511)) (node (lf 12685058221) (lf 10939269160) (lf 12685058221) (lf 12685058221)) (node (lf 66526426882121) (lf 13690830912) (lf 66526426882121) (lf 66526426882121)) (node (lf 17114718439) (lf 1130511269750145062) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 11074183301) (lf 113039213253971786519593046) (lf 7305793433487435923464) (lf 11074183301)) (node (lf 1417261) (lf 3162479) (lf 1417261) (lf 1417261)) (node (lf 48933703852101) (lf 1144024269602144328) (lf 48933703852101) (lf 48933703852101)) (node (lf 15101321425) (lf 963880277192015912) (lf 15101321425) (lf 15101321425))) (node (node (lf 95118293049483) (lf 2089211) (lf 8560226080294565445652) (lf 95118293049483)) (node (lf 64325255864341) (lf 112155286855696) (lf 64325255864341) (lf 64325255864341)) (node (lf 114912724033677) (lf 86865713807376) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927719) (lf 1117010363385823296) (lf 7449927719) (lf 7449927719))) (node (node (lf 810733704834072708) (lf 3244301) (lf 9076897081329353392216) (lf 810733704834072708)) (node (lf 35737953558569) (lf 16912769148) (lf 35737953558569) (lf 35737953558569)) (node (lf 14161584277) (lf 15033172008) (lf 14161584277) (lf 14161584277)) (node (lf 62129722466349) (lf 1130494775464869902) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1351843) (lf 3408193) (lf 1351843) (lf 1351843)) (node (lf 8523341871) (lf 139651063988264) (lf 8523341871) (lf 8523341871)) (node (lf 1117015867454570696) (lf 131955086458956) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16175194345) (lf 1130531062167699512) (lf 16175194345) (lf 16175194345)))) (node (node (node (lf 11208302727) (lf 140204310192311) (lf 8707601870102859120652) (lf 11208302727)) (node (lf 15906349229) (lf 3309941) (lf 15906349229) (lf 15906349229)) (node (lf 110514274869385) (lf 1144026468625399884) (lf 110514274869385) (lf 110514274869385)) (node (lf 876611) (lf 1144050653250650152) (lf 876611) (lf 876611))) (node (node (lf 25840603766799) (lf 69826975227999) (lf 7674737337554715590692) (lf 25840603766799)) (node (lf 134702591025301) (lf 10940039198) (lf 134702591025301) (lf 134702591025301)) (node (lf 14966988943) (lf 1135007169977434128) (lf 14966988943) (lf 14966988943)) (node (lf 66528037642343) (lf 9298167931624653324364) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 118209782210711) (lf 3326231) (lf 118209782210711) (lf 118209782210711)) (node (lf 499755) (lf 1135014318951071772) (lf 499755) (lf 499755)) (node (lf 1761367) (lf 139649520484396) (lf 1761367) (lf 1761367)) (node (lf 139104127590605) (lf 1130533258775068692) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 810742502000967812) (lf 3293511) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 614467) (lf 918829986596020270) (lf 614467) (lf 614467)) (node (lf 1827019) (lf 138555109113976) (lf 1827019) (lf 1827019)) (node (lf 7986913395) (lf 1130538759554515012) (lf 7986913395) (lf 7986913395))))) (node (node (node (node (lf 1597573) (lf 16712114419) (lf 1130533263338471512) (lf 1597573)) (node (lf 1035923583015338118) (lf 3440987) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15369543813) (lf 963870386754863158) (lf 15369543813) (lf 15369543813)) (node (lf 1810589) (lf 9371909845535072895004) (lf 1810589) (lf 1810589))) (node (node (lf 9740205152083120300036) (lf 13872496543863466033208) (lf 8781325797102559870990) (lf 9740205152083120300036)) (node (lf 16040452239) (lf 3506557) (lf 16040452239) (lf 16040452239)) (node (lf 8560262138234951729288) (lf 1144037461594194016) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315726437) (lf 7379508373079091216430) (lf 7315726437) (lf 7315726437))) (node (node (lf 1225023080250851336) (lf 1144052860462170336) (lf 8560226100085774745656) (lf 1225023080250851336)) (node (lf 93694038668630720082395158) (lf 524323) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53331750395921) (lf 117658213859356) (lf 53331750395921) (lf 53331750395921)) (node (lf 132506789388489) (lf 1130512367248523272) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12684861589) (lf 3326247) (lf 12684861589) (lf 12684861589)) (node (lf 9224227824150015983770) (lf 1116982328389730334) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 122609976533143) (lf 138550545711156) (lf 122609976533143) (lf 122609976533143)) (node (lf 13503521126143666995246) (lf 936838887815544859) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 2483134469) (lf 69827109511283) (lf 1130538762373087342) (lf 2483134469)) (node (lf 10920940896786378440712) (lf 3342691) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8486466154191170060422) (lf 131948912074816) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17114587351) (lf 1144009971319816232) (lf 17114587351) (lf 17114587351))) (node (node (lf 15944059559947) (lf 136905641238713) (lf 7674728318260832927758) (lf 15944059559947)) (node (lf 12148170899) (lf 86865915133968) (lf 12148170899) (lf 12148170899)) (node (lf 59928551661581) (lf 11677319184) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676901) (lf 9150485879449511854132) (lf 15906676901) (lf 15906676901))) (node (node (lf 10182836931262867980292) (lf 3416479) (lf 7969930297422576746566) (lf 10182836931262867980292)) (node (lf 135802505322663) (lf 15033720928) (lf 135802505322663) (lf 135802505322663)) (node (lf 132505178579145) (lf 131951999451166) (lf 132505178579145) (lf 132505178579145)) (node (lf 16040943787) (lf 1130512367516958732) (lf 16040943787) (lf 16040943787))) (node (node (lf 8191210140077751713934) (lf 3359031) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091053) (lf 112155286634531) (lf 16980091053) (lf 16980091053)) (node (lf 12691900407449987498056) (lf 16643981376) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 9372026984762366017710) (lf 1130517866820010022) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 1006706695) (lf 136905775538391) (lf 7674737322161552801800) (lf 1006706695)) (node (lf 11068532865973856059428) (lf 3309935) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 48933166948361) (lf 1008918473160097859) (lf 48933166948361) (lf 48933166948361)) (node (lf 1843421) (lf 1135017065582231592) (lf 1843421) (lf 1843421))) (node (node (lf 112710479093893) (lf 14020088513050675347548) (lf 7674593214670058078230) (lf 112710479093893)) (node (lf 93091568007182266614972436) (lf 123156241842192) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 130305886822541) (lf 109955994943504) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040927463) (lf 8855355999663247949896) (lf 16040927463) (lf 16040927463))) (node (node (lf 47832446984211) (lf 3375377) (lf 9076897092324469669996) (lf 47832446984211)) (node (lf 66524816023605) (lf 17046986878) (lf 66524816023605) (lf 66524816023605)) (node (lf 16443449541) (lf 17046683688) (lf 16443449541) (lf 16443449541)) (node (lf 110016824881924623630630988) (lf 936833944174329870) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1351717) (lf 3522881) (lf 1351717) (lf 1351717)) (node (lf 17114325175) (lf 94568939257900) (lf 17114325175) (lf 17114325175)) (node (lf 1007709) (lf 123159664394326) (lf 1007709) (lf 1007709)) (node (lf 16175194321) (lf 1130538758749208632) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 13355835527) (lf 9372063017957968232630) (lf 8560181039900245147660) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 3228023) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906183) (lf 1080981565829988419) (lf 128107668906183) (lf 128107668906183)) (node (lf 1892581) (lf 9371729710346070769708) (lf 1892581) (lf 1892581))) (node (node (lf 9961448981879765196806) (lf 14093884496544365527102) (lf 8781587017975575740452) (lf 9961448981879765196806)) (node (lf 6936804533563976614036) (lf 548904) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16040681615) (lf 138546787123216) (lf 16040681615) (lf 16040681615)) (node (lf 62129454227529) (lf 9298276023513268551766) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 963870386419851410) (lf 3490077) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 516123) (lf 774708756708950046) (lf 516123) (lf 516123)) (node (lf 48934106488855) (lf 109962840309806) (lf 48934106488855) (lf 48934106488855)) (node (lf 9298240007368016167116) (lf 1130493676490096662) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 8412526040113556504708) (lf 3391821) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 1135002774548742190) (lf 1663171) (lf 1663171)) (node (lf 2056395) (lf 900805692213231644) (lf 2056395) (lf 2056395)) (node (lf 16443662547) (lf 1130522267014070342) (lf 16443662547) (lf 16443662547)))))))
set_option maxRecDepth 524288 in
private def p43277 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcdc19e83410662484c08c808b011a017c14b8299051e3d7c7b090bb21a2433c1cf8d510da60034239847f217e43344488993236e4294066826f1a8d003608c921300be0a5c7b09207066e0cf47af828f073e02340458d510532433c1a090d1066242ec0ec80bd2196224c6ad800d08ea1c8c15883bd0396343c8f680cb1aa5003602f90cb2176022486684a311960bec852800d0ad2422a17dc6c100b609bc17d81fe938b26344e252179522290249ac935142a16f28fcc00b000247e41b2521583960ef415852138de2076402e821f0de201741fe89c7087e14e429b853109e213cc0458295240e0d0419b84f71aa6032c0668d0f1a8e062c1de91fb11aa2492908c1d9044148260968180938f10bc045808d1aa1242633381c889ef235c48444ef94ba271a0d0c30b02320184031806500be01740d084ef212a437414b90b889df0c2c030806300be017427790df212e475a277c30b00c2018c02f9207211d0686185811900c6019402f805d09ee06848609111052e47ba0d0c06300ca13dc0d0805f061602f402e84eea1930fec0eb805b006142f62a2860283430c2c02e81d9043613dc0d0808b011a019402f8297217a0a5414c90c9090a3542864c05f00ca0c2c045805d2192076402e863d0a2617ec8f385a4a193060c0dd8f5d03b20c2c1108d550dde432448488551abd0036169800ca3f3051490189c4801b003400086cb11361a948fc44f783420c2c08c808b011a02f4031805f00ba482427b84f5215342a42388d50a41f186c30152098616481e02e8fb8a4072a4c4b44a579522295a49cc93914ed47e638981eb218726345214f558d8a016c21041a186160184031806500ba3d540d090c302320184031805f00ba475c84790dea3e728944f541a19eaa0c2c031806500be01748f781a1217242aa0d0c05d06163d548f7811900c6017c8eb81a1215947be0db817b005204428f5c7f1055d431e49890c593ca102a861d0dd2173076410d508f89ea423a4c6ca93131942262bb85bc9eab0c2c08c806100c6019402f805d1eaa425c8f984f51f72423a7aac30b0232018c032805f1eaa47e408c80bd00c6017c02e84f71f7307648e344f79f7a13dc8564f558616022c04680bd00c6019402f805d034213bc0ec8299052e3d548638f5b0cc6072c0e486450a260ffc2f784a7095a12bc6a8849121863ee40d5812d030200c42e69209029e0db485c4fb987820ef429c84910f0a430c86284bf0f86375a277cfb909de42aa7aac297240d068618580bd00ba13b427881a10cc6164c0e581810316187c09a812d23dd068627884f509da0c2c031805f00ba47ac7ab8f552406422409681810b32180c32e81a10395480e045808d00c6017c90190b108f635428f5c30b23d54836165836ca4170d446a5520980ca017c04585950b9a43244488d5aa40f018c032805f215647ae201808b011a022402e91eb1aa1481632485bea4070234007800b00021a8c20589e9126a25ac0a081932403199c0e544f7836e140c27e81c90386060c8f186190b3247ba277c1b709de13dc0e481c302f6478c30c813523dd474e2c98479087d264e36586a3001a00048e98713019a292c0f4893d927a264a8ffc93d12d947f601880bb832202ea8fdc295051e0e7a8fcd0c1052e44428fbc6a30e2647d68d9840aa37316f48dc840aa3e7425414b90dca3e3297450a51ef8c060e340d55097a12e0a5c86f51eb83b247aa8f6c615094e14cc27151eb84421b94378849ea3bf00a40c24983a3be260a8f4c8d704461bac3778908a3cf1bbc11051e5826605ea8f1c12d02f5478669a81c11a31477e5528a26a3bb05440a58030a3b7186c2b651d9a38219428ebc1d90de2088a8eac6150a7a138a4abca8112ad474e36591b6a3a325ac0a251cf93d2473652e896a94a32a0452851cb8c2a138a8e4ca9313c9471e3788220a38b294454089e69413289c5528a08a38725ec51449ab953226aa8e0d1771451283e5188a0ea37f250450651bd93d628944c851bb8b7a46e64f28a93142545ae33e916b13c546de00780010d4610248dac713236727945498a42a36320441d788e2a35f1ce43c049bb95461f2a397c9bb151a2a6a396c72d0cfe1cba8d6c3f1153d2a8e5518aa514c5299e0aa841d0ae9250e4a18a66a32b0ec48ca51aba2da2a528d0c3ad234146a61a683950545469e0ed81dd073d469635a872ea34723541df877d11e5461e4679186a343233c308881111c546261e39188a33f275c4bdca9912f546768c583e892cb277408e8945928a25924dcca991371466e1ff84010c05299653287cea33304e4404856ea32f1d5413151958c221d544725193857a464270cc3a9074e38628c8c24b076e0e7a8c7c1870c2206628c6c8cf06be20441f488e1231745dc4eb5189856a0c8a8c3c61111c546165488994a3072abc51ac3e9128f251c4ef492d925a28d433e518191fe2aac4d9ca69136545fe1468a6313632a944d8517d825a00c28bdc5450add45e63e588e514cb29948bbca99152d45d60c483cb07da06d48b9c9d522e32a944c1516f955a26265188988a2db2a94551516b952228d28b4c3ed22cf2a8c55289d4a2cb0f244bfc3a7030e0fb406489dd03360fc64a2897e87df0fc41ba83eea2c7061c30583a7033119560c4862d079606ca329c6550bb2194a8b0c4ad0a11) (q (ReplayFast.packedGroup 6 0x162e2c7858b0c054b469658712a59f1c4c966d21d259742fc52052c9866a440a2d0c03721aa00ec87a92a300663e947d0819d0aae159c20780e70172180c2d09298a58f0744368867ca58b0fcc356840aa587254c960c9d313f2487295fc2d702894af61fa84268b5b0fd44fa84268b5716ac2fa85aca57715142d452b98ffa1b0434d52b787e601bc2238583256b4a6c959d29f02d14ac60308169000a026a957c03b01354ab6028819d24614aae18e928aa553274c525870ea54f110423987130d4643d2952c89b112a43c417b9100a54700e401a9074a5430fd42158167253f0e244fa529d8afe371a94dc6d90b0610aa94cc1bb24a54a5e92f8065252b2924949c09b252328944a8434b8dda01e421f434986920e3c1a5528f8d6a22f4395528d80ce02bc00a50ab839e42aa945c1d124e94a26026928780f2029a942c1d1062208b410791b90e294a0e4cc92819502256a93fc593087d49f600d801702f549ee0e8822b24f3083493bd1f7013549d6368806d041d22a63fe88a9110149ce0e88125061e083c0b4899b071329744b94309892e02aa182c30907120c12938c63d085e16928e3c085238d3ade24386b70e493a069378eb707663a02937c3a907460e9474341838092028401080e882ff060c011817ea4cf0d74933526d83ae014c0fb526b879618b42ee526986a60d746d152679b3a0d8c6c85265894e142a3c4c12d02ad1e163c486810f09498e467860d019a42843ae826324c32a744d6ca69135926be4f089aea4bf1b3c389525d94822a444f7921ea4b7091414641ff8d8a07fa92cc5570c05495e05a80e4a4ab1ff4360883aa49f05b4099830706d942063ab8521019a4202925c69900614486890924f24964522929c12d02f9494633f86810f7d493e890911ea49b1af426f8788a49722648a65181851a23448c0524993a6292a923c6bd235d4916548914b93de4872888c6cf0da244420f4c1cf007e096c0f45121a242452c44b911ca243226c44a9120a487054c1815241816a044291fc0b501d1220e46b88d5124521fe43f868b110548f63778222a4770e144f089d0a4732aa44e0ca8d138148de373890310f948d62a7861f029615ba919c87d10f60d042d35231816a039a917c547100d48b64f8922b952629c2914c2e502ad489e0ed824d0061489690e9223a34a02728dbc065236d4886188820ea43f1b7490ec3f50851241e14e89070f7d455e02c856ea25f44bc44b8895224d44be897889b22ad486e1fa8071085529d652e8a74a4330af41cf5215860e0dca891c88d1116448a909c1d90dd61a6a903c20f23ef46144a451d39526252a8dcd185148146de1fa8429013246964f78a91129145e6233844d1e3d3dee7ee82d31ef5450e4679178a1cf1a6c46c88030c05437e1fa81d1132a27bc10788490855437636f8726a1a32a444954a9b8b9e24a254bc3c907d124fe54b893f1452193a545ca9b113e25064a08a8aa19f0ea447050cd87e61022860c3f5084942fe54889eea16f0c4472250b5839e07a2470c8cf11c142ce03a80a291bf233c46f50b1919e0ebc47047ff91b21ffa857c3f30d46116420450ad84d60e7a3ffc7ff0c0542ae16986a5008607aa4e1c6a308ba1c4a077c365132a2a444e140eb81d6006407745dd8bba193a854c61b081e138a17dc3c905f5428e41988230d3542861d9875d11c9427e1d486090c52427632885dd87da13265178a3113b9131626285dd0991426e46a861d105223ca84cc60d0ea645e284bc1d7009a1b0c17a81fc815702ac00b80a8a12b252c498c015126224ba2cdc029017206042cd8602a127194447f9091a2da289a847c00f000246e2846c3e309ed3ee635c87289ea31a940f4408d83b202327a7c3fd23a502361988220801b0034030808d00ca018c86e805f212a0a5c08c90e713271fcc157408d801a0464030806300be017404690df212e23ae0ec86f1043d0236006806100c6017c847808d001a018402f84f509e6427a046c6f103b2017410f86f1001a018402f805d052e3d447a7808d110e3ee47ad909b132642441998325214647ec44788892132428433187f311d624a27adc7f108f61cb24c9c3fd1136224484c90a308f206862c8843e811b0a5c006808b011a018402f8d5108f611c484d90930d9646dc4c980cd097e42346a382732139003608c806300ca017c02e800d0342430488881b7052e07640888029095e42a47ad9142a15301743c585090c7a05f2853c5551ebb159430141a180c6019400681a100be24248554f5b8dd6087a0d0c00d12120684045808d1eb6354429c82ae9eb7017c03283371eba3d6c045808d23f6354429b8539242906860d0808b1a993ef60ec86e5043d24260db8908867b216c3358712801b0464045808d00c6017c02e800d067a3ef48568fbf217e271e0db817d026a13f42818603039218640e1433d801a018c02f805d09ea271c44390a9067a42c485390af0cc611e42eb50a7910e223c44d8895216e429c85a86ed0ffa0cd444050a9910e164c2d190af216e223c44590b1216a1fc423d91a4938f13d402f800d00c613cc859805d138e0cf4858808b011a42a4365808b011a432e007800123ed42fe2178d50a1770b141cf508b8c36139a7afc83111950cf61fe847b0dc610fa006c05d03b21bc4006821e85f70ea41f6400da40e) (ReplayFast.packedGroup 6 0x76410f92df05020a5c87f90a50daa10a44f789f315222a044a4895b012e4d6e00180fca5cf43dc87e92e721e24d6c876935f0dbe1b8487f873322061b740e8806507ea4d7487c930513e227bc5498a91146e252433e80970fee00ec01b9363a20243d42b490d4a6bb0194989935ca6bf4d6c87686dd26be43e49b183708f3723d43e087db21fe1ccc3cd5363861601949ac90db066a440c98289ef1522252404b803b21ea1adc992535980ca0fd42bf935908554d864f8921e84d301440ce80b704d203929afd31326b643b4032935da612025a983c6830fea1c9c33e87db260d4d6e03283f503b21b94046822121b60c2c19991032536160c9acc9ef13ea2a4452e894912e6025c0028168a5cf43dc03283f5011208ac87681d90dca087c96f8297050243fc85287330daa10a44fb89f3144a2a0452f895b0f3e03fc3e081ad0e4e1cb435b92e709354cbe371932f07fa422421f5357916e44029aac3f308154d4e3599348a4430744031809f8db6488204ec09d0002027a9a8c4750e494d3e1998220a69b274c99d534b8aee0c2c0c053498fc21c9a99ac8810682436a213d0fb266a109a9a3d34712962a4c4f2932f1cb94d1e4a58a9313ca4d1c997c475265d4d1e3718887265a43d49a2c6b70e554d0e36d93419156440a99fc5a321b54cf60e886e3041e1b5c87f87d712061c94217887aa67728642de533984a60e7a99bc4ad0e814cd699a90f508ea354299ac03b265a027c8e9d1d313c94cce2c085bca6631b8c1fe886d114e10fc880847521ea00ec962532fa1ea4cb61f9932b8076102a98cc6e307fa11fc21f859321b601842bb931302d2004c092931d21a9109e87d90f7084e4c6487d53298aee21ea98dc55f26354c9e37293258fde1c9a991c1d10dba083a990c6e501194c7e48190fea6334c4c98c91030db246da98ec5612637102c87a531991624c5c36a90ff0cca240c3eb8926a62f4c4c8db53158dca4842989c03b006e4354988c56121e9481e903809ca61f00dc8db530d87ea074436e820f08560c2c2bb8880a44743dc87c80652206488c982530b93ee4ba41064427a1ee109c8768065013a4c264a989d313f2487a983c73321fd109e87b806521f202744a989d313f24c1488186e503b2109c86d834104414c161fa86d90afa10aa213d0f700ca43e404e895313a627e41fa857f084d4b7e14c8fbca5b70a6410f524585960d92888d24500ba4b7c824807900ea01dc03990f721b643b488890a525b64c0e22080aaa60315142d752db83a20fd496d822d21e202ac24690f90afe10ac4fb89f5144a29744ce8a4912e64c04386888706e20dcc18592a50422435407b812502c94c060e887c1055e0a04108830b063a0dc497ec8af22054b6e96d90f925e3123405552db83a20fd42bf842b13ee28944ce8a49041a1c4c3888289110e1f0496d52dfa1fa01747d28fa125be08dc117809321e243b4042807d21ee4294089907525fa4c0444392f106e14c0636792cd0e194bf63e087c3055e0a6487f52dfa48a4b7c220845508d243dc87c8085010643b486d855f2202158486a92eb25fa221c44491030b224bfe33285d6a5fb43c497dd0f9118e277a954d2a9133d277e87c8dbf07de19944ef8deb13c228cc32952eb861e225c16b80ef25154b7e92290fd00ba4b7c042808300fe43b486d90a50da2044c83a92fb21aa00dc04d895312a2274c5128a4b133a1c4c388888725d54bee00b80211f4a3e840ce80e709a213740e581c30c76496297cc6d1061e226c94591b925a54b7e92292df21ee1b3c02e92f7a586026a97ac9ef1522252404d52df81121bd401b90d50ac249762508d50a48b43f492290f52092118401d805d24ba4b7c042808321da436c979c22f0da2221c04d895312a2274c5128a4b133a1c44975c7c10f864b6e96d90fea5bf4974443924525be43c48248fa51f424bac11790ed00fa4294089837120ea4bc6109832b064a0a9c977c27504d20e7a976c33506e14bae37a9245093a43d482484611aa1497687a92452092118401d90fd00ba497404290ed0da208bc94a92d2a4bb491496f90f121ea412423086f521ee127492e822f21da02046e688c721b643dc87c929d115e16aa96fc05d209208dc87a846125bb00ec94bc09b07e6431c4a5525d88c200ec94b5245a1ea4974022804121aa41d403b807921ee111c88883f300ba005c010819d01ce12c49228404a4bb43d403c90f7088e01dc876807521b6444487e805d24ba08b487892df25ba41d2974ca2513394b7e1f984bf0812491692289e2a5bb01e437a80ab09323e947d092df110e0dcc1b882bd25ba0f74973c66503914b7603c80ab093201cc03a801700424b7296fc07721da074487a807921ee111c03a90db22220fcc02e92df22060c7494d92e593ee28944ce8a4904224b8e38692e185021f0415752df80f21bd4055849900e601d400b80211f4a3e8445a837306e20af419792dd8cca072c0e481a5034606fc1cf85f704d21384074525d888e49740e8844707e61c4c38888870f821f0c87f92db132e267c54989d3146e27944fc840908564a6c3a38577220619f437389030fea21ea96dc1d1041e4aac106830b22060a043738903246e4b6634887bea5af09e407484b109be43d401d8408a5ab005c010869f21fa1a8c13c90f509be03a2969c69f0e25))) (q (ReplayFast.packedGroup 6 0x1adc24d479ba1da08ac8788fa51f420dcc1b882bd0f364d4c19692ef268d4d4e881830b07ea436c1a6858325360f744fa81c314ba06744b990d5265304940b4479b845643c41b8830b06e60af436e83f503a23e947d086e126ce0cbc87e92ef054e0ac41408211132e267c54989d3146e27e4530930708561e6c99451bb85960bbc86a812502890a3e8f7809101163e947d081d90dca087c11083db051e4c249ba90f526d243e49ae91bb066e4d4a8ddcfa51f4246ec1929353a6a60e7a8ddd0db22061604878889323764d529aec6e503b2087c14782211f4a3e84912935384ea4d1e3f782b0a6134b7c87f86e503b2087c140808921ee4d4c90386d5270a43f28f7d1ef24f3018c02f939121d947be9849103268e43b493c90752546044c852939921b649dc36d81d1041a47bc1075279a68e43b49ae90f72612440c26e9279214a49dc9cec6db03a20834140828921fe1f6c157539b833a070a93cd35d21ee13749849103268e43b436d81d12736436c0db9241050249e29cbc6e307fa4e5a9cdc4dd27331b6c0e8831d24ee083a9a3d35d21ee4e4c83a934709bb1b8c1fe8fa51f4200cc01d803721ea435435b847508421374268843f0aae4e2a9a3d35d268e43da9cbc47f24fd4e561fe86b700aa11d421084dd00621524301539382264e46852938f852e3ef29c6c065243d4d76032930922064d7401d8037262643d486a90f9260a15f44f7856915224404508888b0b7947be185828123dd4ba697489f6a6bb4c2488180650136254c4e989f926b94e164fb8733144a297c3d0879f11ea1f04393872d0d6e249c9bdc66509354dde032809aa6bb1b6490e44df89be1082984d35d21da4c2487b937707fa1b847d28fa1006600ec95190f50d6e11d421f84210b2e167426e84d10c054dde0319346a6a31adc9a85347a68e026a984d35d21da018c9bb90f92612018c9c290f126f60dc29c2c06327094e2e31e8602a71316540c05387836e49029c2c09b000a16b49c190da8b5b018c187857f02d225cc52e85aca70700dc86a803b21ea16846e68569113244029bbd35d26ee43b29bfc06325e94dee36e83f506160cd499190db133e15fc4e989f908554dde031931325eb4bd490f535d8dc207649ae90f704424dd41a090f521b60fcc01d806126e3026c4a58a9313ca4caa0d0c3fd0dc211fc0d0535d83b21b84032822106160d0486d935d0136001498990f90afe05a44b98a5d13ea481a9aec06512a64c364e989f9240f4b7c856d0ff084f1b5490e426ba1f609ac21390ad240e4ddc87e5207a15a109c3539101117e43c411590ed0dca4dec9ae90f6a15b1a7485686e321bf4dd49038726a15b4c34881842721be43b411590f100c619a487b90ad0fca4dfc11590f1215a1f94396848b21ea1ab454d9100a5834b044cf50ada206018c337866921fa1a9c354910121ea157c87c930513ee28944ce93170fde42b298bc30b06e14c3634e86e12649481e87a86a90fc243f286fc6e526e1109e3378669084e4c5c88190df21da4d7c0318311240d437e98690fd084e437c87b87e10dca1a743948475269343d445b93358d5a440286fd3172206437c87c9223234a027298bc8ab084d217642e869aa61b109c3539356a44701949824427a4461b8c213869d2691489619c833f073d488e87b80650cd2489286fc669262d109e87e86a921ea4dd487e86a921ea19a487b8065084e1b9437090ed2206488c989848b0132252454890df1b99109e03290fd0d5243d435391010abe43e404e895313a627e498291030ffa19b4334895312a2274c51289f9133a10ac98685770afe4cd4876426ba1f609ac2134a7788ea1ca2135ca7704d64dde9bb935ea6df01849b753598db24d629bbc6b3045643b40ec86e5043e1f9414b8729214a017c9ae90f708ea4ddc87a426b94ee1acc13586e326914e064e98a8684d729dc9b3910321ee019436c93530d121b94876822b21e21f94135937fa1f24c144fb8a25133a0dc40e8830b215b08443c1c281055d09ae11590f106e21f94396848b21ea4c4c0e891030db201941fa86b31f4a3e84185826b05020f6c1088997133e2a4c4e989e513f2102494d84b121b61e0c193827721594df65498a370cf923c63bf878311e242b2154ca25150909ae7d28fa105520dcc13b826b057a0e7c1ef8665124d2a6e4748a9aa6cf1acc973c6e1269129de53b92e726cd24e649c89eaa5cf4b9c53b937b8dc6076410f8297214a017c9bb90f526f311d435b9372a6ef00ec04b894b152627949629356a6e71b8c9b5c7ef0e514cde37183fd1f4a22cc878822b21da0764110821f25be21b4430828f087e1c8499b869a94ef4b9c37190fd26d643e49ba90f500764dcc881937721da018c11590f126f21fbc39386b52202222c3fb92c513d6289453b920d10354de688186db03a20fcc87c830b0fde1c9c34086b52202222c3fb92c513d6289451e899d150a19f410888590e660a0447a87bf21fd4dde97386e326e14dce9ba90f500764dcc876806326db4db499653738dc607649b98220a6eb1b8c23a9344a6e3076410f8297214a017c9b853738682436c0309371a64e1adc35a90f522024dbe01d92c526db474c04b536ba5ce4da623f93658fde1cb2973d0f725ce4d943729367a1da08ac9af5365a6ba4d7e46290f0a6bb01941fa822b21da) (q (ReplayFast.packedGroup 6 0x4e044cf53618066013c96290f4a62b4c548764575a1ea43e4878888721aa4d8488188a70ae315c42f68574a6c31b741fa857d06224d7e02285bd1426285c5498a2513ca2a14205866b10b50a3e038828ea6bb00cc027804b21ea435435682d7081624e440d5207a6ae481a16fc2df19954d5e09292c982d216f44bb89d3143126f686a90f122020c1416b8d9285bf21b42d5423d8aee15f49648180825743e4045904921ee0fd486d806f0afe04ac0e886dd085627c454989e5125e25a405080330096012486a9075024a00540a080c3080d04ae87b90f921b615fc03790fb01160d3c1fa90ed03b21b94110830b0666440c2d5929b1aaa378c4fa823d111629744d0910112e629a40b489bd0256049416f90d505ee365a9a4d323013e0c2c9c49102a68b03f494089f2a5cf224c9739102a66f334499ac89911264404881930d8fde1ad43708726a4f317ec2fb85a4a40f43548f7c04b0141477e4f28a9300e24d8253dd2412149167e02480a088ff0124051426b8dca123c9a24101808a0494205816913c62a444b7408ba1f609ac08086e301161a7423f930d117e440435386ad21fa43d423a920689bb4dd487a447f82021374045866f0cd243c423f9075001a044c9c990a521da08ac93d809b05022544512899d23de083c86d830b14be06dc8ef811088ff43c4986888702021b8c1fe808b1f4a3e8423f822b21da076493c938f25be3ef48e38295118643e453d859f21b529ee18591030cd619a42c0885b14f64cc65488a110b7911fe986810109ba1b8c1fe808b0cde19a423f90ed00c6026c4a88a25133a027c107910314be229c21f910108ea1ab487a447fa61a040426e808b0cd619a40ec847f21b64cc404d805f266a4292998d3312206076444386e307fa19ac3348fa51f42254c4e98a871f7a088414a830b066e4bbc42d8577087e1c8c15853359f4a3e8405a850309fa4e549a4533183b20d048e3447f910e137437183fd00c2026c4a989d3150e4cc4881831310b615dc2c0843f08fe43e2998c94b152627940ec9331238d4c36045810121bf1b8c34e90dea3df19bc33485ad861e083a080c5ad118a43c42d690f700ca040411591ef21d90406878930d21f216b444390f700ca022c3358669266a440c982857d020227dc8528a25133a2a149ce885b21da0c2c98a5335915616b2986c5ad21ee022c34e9313117a232488090f10d4e1ab487e90f50916137c83a939321da08ac98644df87f6015426f42a993ee0aa442d53338ac2158c99a90f4a613165419a817e8b5b16b498490ed045643c498cc37106e63e947d0935d07b6464c9a35309a1ee019498445ada1ee3e947d085ad21e24c3401b92a321aa09a6134819d03860dcc1b883dd05de0b941cf530d80ca022c33492f68b5b022c34e930d000a4c4c87c932721da16b486d93832206224c6ad530d80ca026c9bf8953261a43b2147d30525d2027a080c065260a15f444989f713de28945488a851292216c04d830b062600dc86d90d5036e478a045c28f118a0404045828f1f4a3e84878822b21da076437293931f7a4b7c9c7822120ea0a548f790f707fa4c642cfc33723f64bbc0d182b101d61c8c21f859f265f129c2875319820243c411590ed25be43fc147939320ea022c8f790f724f2440c36986e503b2088446190f90616221c86d858126ae1fdc42d8a7d14f62a4c54889e514224cba93ccfbd052a1b940ec82211f4a3e8419c933725de1f9415852078fca1ca28f7c6e503b20884443920713de2a4450888c321f247bc881857d0b7947be443834121b61e6e2bf85bc82030a3c93c935f020243dc26e828f01362544512899d0f36440c04f90ed272647bc83a409f83a2027a8f7c28f020243dc26e809b0f36440c4a48a9112de254c4e98a1912962a4c4f286e31f4a3e840ec82211f7a0c2c1ed931921f247bc86d833725de0ac43918d50a3df221c999479b92a6274c50c894b1526279444391ee82030a3c455910302021e6c876533fa14a044c83a4101851e22ac8818065110e4e4c7de938f20ea0a0490390a513de27cc5488a81129228444ad80650136000c01b93130202435487c81ad033a15f490281c6a3df22c499790f889bb13749514a5f86220c3c99f91028f37018c188879b26450a3e8f7808b01220a3c83a81132726429487681d1045643c452f86e326ea43d41f9837106164d9c88186db273e0a0414f821121fe265c9d08a930e4e27943f28409097e43f29cfc3f3055e1f9487e84bf081247149cf536783a24d9c99690fd13d612fc5128a55133a4e7c140829f04221b5c87f539f855e0a9c3e087db04ae43fc9c6c7330ec1297e147907523de4e4c876822b21e2074404590f70dba0dc4185935d050208443cdc99f13a627e49c6428fa3de0244045828f21da08ac878879b14be4e7a9d0c3f30d6a1acc88090fd0fee4b148b5c73322d54e7e87691030db64dd487a83f303a20dc4185935d050208449ccd0c7132d473e8e7840aa70b06740734a5fa3de1e6c9ba90f507e61b8c14790ed045643c40458fa51f424d9c87e932d13d6289451e899d14be4e14852930705620dc49c8c329065e4bba983c1d10f821f6c87f86d705121ccc98382110f3a0c2c47a887ca70b07449ae8281053e43fc36b931704214d763f782ae8f3747bc147808b0f3643da9a9c7270e5a) (ReplayFast.packedGroup 6 0x1b8c042801104d61cac35a8269116704ac2b84269a1f6022c220842d0dc61cac35a910121e20684095910321aa0c141344011a092004487c842d21f6022c26ec45f09b9144628785ef094e455c2104011a1f610b404290f10dc6022c22083fd087e15dc0d093972206436c189806121be4b7c9ba872d251e43fc87a87e522020fcc87e87f7111a1b4c008442da1f643dc1fa851100ba4c1c443933d209201d403b90db21da1b7498690f1119222cc45f90f9220644042bf831d08594c3687b8511267a412403b90ed0dba074403990a500ea436c02e83f521f60c3c9a086df0dc243fc88182890b064c329a0c511267a412403b90ed00ea436c18790f70dba074403990a500ba0fd4045844121f64d0487c84450afe43d435b87290fb643fc144930ca683144499e904900ee43b403a90db061e43dc36e9307110e01741fa90fb116222f488191010b0610b63fb885b085a2a0a99ed3070a22017487b808b21f6114c22490f921ea232445888bd0ac243c4881910121aa0c142e382d7266e365c87685830102436a99bc2d7111a03ba527ca93149d144687b808b0882144487c8453088a412499ac57521e94c369868210a65b22ac87d5327894e180a288d325260d143628685f70a214c9646190faa6331ab440d40ef84560c44077809e885b29744fa842ca62b03f44acca9112b1296e5408a5aa61b267c4e989f908594c1e045844126ca43ea95fc79f257b267c4e98a60a56706dc0be527780e24d224b6c47f20e915d602780a2865f2a944e5838484d30b5c4468d9c80231ccc42d8a7d150e2a4c4e98a3712ee19f4008816882d725cc52e894e81530c4c2af80a9220225b43fb888d13a62a1c42d40a98ac2157c86a9101024a4afa045d0fb011601740548085010601e403f90ed21b6412485281d124ee09a444388c9116622fc87c910322020c7436d85810fee216c5418a8714ba274c4cd894f12ee08440b4816b000a03dc04b4269a4ee01fc85280792092020c86d808521da1b8c02e936921f24dd487a9365086e0cbc881831d0b024c941f98fa51f421a742ba8101022643541349074865f0fcc19787e521fa1aa499689eb13ca2a4c512899714b228f4983432f9f4a3e8439386830aea22040898329065e41d497782b0a4ef021487680792092020c86d805d21e24acc9a1927721f20c3c11581d1041e26544cd8a9114ba25244b992b10b024d0293bc22b262649da959d0ed21e208ac86d830f25661b6c36b910321fe1f6c95e90f50076026c4a58951152628944f2899d258a440435a87fd26794af63719350a56708ac18781d1041e26545488949013600ec26e42a9863a0aa236cc125008a0512054d0fb011602a446290fb0db2022a754c3b7060d1b6698c80a88abb1ff443d4309a68a109a16fc0370db102a687b83f500ba43c4054807500ee01cc86d90ed214a0c3c0e886dd0aba0c2487c857f085627dc4fa8a2514ba26744b9821102d603dc16f8cc28abb01dc87686dd03a243c403a90db061e01cc85283f500ba0c2487c857f085627dc4fa8a2514ba26744b9821102d603dc99b40a9a1e243dc82480a921f23aa4876822b051e440c455805d21e2412405490f921da005c010855d007600dc95190f521aa06742b480e72202103c44c8dcc9d5343c482490f7015243e402e80170042020403e90db214a4c9c986811320ea4acc754819d0936103c07352b3a1ee15fc87890d5024a4af4881922306264aca95ed0d521e2229c9ac9101060a0b5c95e8d96a61b221c87b90f920924c5488188a7261a4402993d0f7209202a487c808121b615fc03e86e521e24d4c99a87db1bc64af631e85108db34af404b40a9a1e2017405480810db243b293bc8b1220649dc04f46d9a626157611592f481534c4c87883f500ba436c05490ed0aba221c45888bd2206440436c858306264a6c3fb82a88abb01f485290db00ba005c01180211f424c9c9af811320ea06742b0815701ce03942ae856304ea09e418084e1071e17dc0df81c2a6bf4c4c1fa809712964c7654989e526664c72993d0f126264354092805d26b243fc21389f1152625a499392bf22014c9e35a9326a6b31f6c14c82aea57b254c4e989f925794ad62c1831325693aa687b90db21f215fc02e807d214a4d9445591030b56488c18989f51d9a297410989731d5203dc0b540a98456026c8fb80a8a62b0c4c9ac530d8afe0fd42de8a13142a28445498a5d152229c44fa894f12de10ac04e80970cd219c4002881b06a605a22bac6b70d6a43d49b7910081530c3c991408ba1f6022c82480a9047b120c055412b8096028a054c08b209243ec87b83f50aea0c2405480a121f2123c00d8033009243d483a812b264208f487680710dba10ac4f88a9313ca4d84203840b220212c425f869d117e43f43f287270d124b9e474877e8257022c82490fb0aea02a424790f5061223140954575a1ee43c498a90db0152028424b848f0066012c87c90f521aa4d7c87680710dba15d4973857d22064c342b8531587ea01bc05480a1262a125c247804b21f243d486a857f2702221c9ab52e787ea10ac4f889ef15262a444f28a1108164b9c2de535f87ea0764372822106160d0488186d90afa224c9af531586160c3c98a5381a6ae0404973c69d0d524b9c87e537f83b2471a941d28301f94d9e04f87f710b6)))) (q (q (ReplayFast.packedGroup 6 0x271c2eb90a508e60a2487a820d07e61a8c9cc45539f421fd486d88870022493c881888922024a9c40b808307fa41247d28665138e07240e590a50ab6154c32281b926ce180c0d184fb095a469c27b90a31245493e44388170fea436c04186750dda4c2419a88a9241206041b6924f0cca0ee40e552a7902e1fd486d80830cea4124008894b12a625449898a9313a628948768a3713ca292c4ce81d10da2083c185920921aa00dc96f9103254e0044421888922024e7400883f30d46102433e871109621cc43e0874721fa1aec97352df80221bb420688a908e6440487a86a126a94a9e9cf87128feb4a9c33a881707fa00444a5895312a22a4c4e98a25146e292c4ce931321da074436892ab041a4a2c881830b116a1bb4454887f110244043fa86a10e22240c87f82890f1e4294963807f07e64b7c21f531392962a4c4f2881707fa412400880850de210fc23990f507e61a8c9954675a1e219d4989904900c643b403090db00ba017c8528297013a00349c39074a62743c433a92a7a626412233ac81707fa412400889530cea274c02e806300c2017c52590ed21b642943788297087e4b5c88186cd11224a9a33ac81707fa00444a9895113a62894525899d0cea020c9b091030d9a224404f92a721da1bc421f536180221bb42069361254e1b2c36890ff26e243b29b0c01126c24da4185834121fe43b43658a9b83a2083a33ac951144a26744a989d31496205c1fe801121b62a6c2d690ed010a1bc433a843f22061b3495345ad83a21b442d64675902e1bb486d90491536254c4e98a4b12962a4c1fe80111f42021421f8473254e43d433986750d9600ec87f82990a0a14048eb90a5067e06fc456892f1b1235046f1815d01f2005254dc951144a26744a989d314960ff40088887112e224488091030dda4d849b4830b21fe4a2c36590ed010a10fc23990f50d461c443e087c3153643f29cfc6a1273d29ee96a81ad01ee29ea9d0c2990a194e7e88086a3273b157c87a536b86164dac9915397866202049c9c08d2713086c37582970a194e0e1988370a703157c880537185324b5a985c1d1084e0a249854817902e43da9b7c33306e14d7e9af8952a6d7267c9afc9d326bd4da60088887112e44043fe890310f54c4e989809aa6cf41d49519363822602629afc9f908514b5e04081d9068248f240bd04900ca4d7c04d8037102e4352856c29921594b56824801100424b5496b9110a6c30044443889711021ff48805245861649129afd04900ca4d6e4a989d313f24d6600893538d9e48729a8c6d103a2083c4cf89d3067b292c543833ca693004423481d9238e4af4185934921b64d3e4e9895312ee4ac29a4ca8714960044185833322061b34447833c82d70184986816b26514d160ce8156a6871a8444a925ea683270c38990f5267b1a84996c56922014af60ec92bca64b07648e38333220616046aa530d806e026a983c107006116862d0809aa57f15fc2154a8d802202142af90ed25d6440250fc063257e07648764a0d8b0a17a45068a8d143d4b7e23990f4a57f018c03090ed21b64af619891c6a51f1b3c9665249952227bc21450fb8dde4d3a86fc73b0c0529f64a992490e2129c6924895291671ef48464817802211541fa8561266643d401d93708a23474c04d4011a1f60044462930689bb020c9cb442d8a06180a206c3fd0106168c21f4269a6b602520d0c73301171e7c33e8a59152628da008d0fb085a1b8c1fe808b088243c400890ed03a2137403c843f0aee297c0d088870a221a7435b86b50d6643d488090fd07e609a488187f711661b6c42d8a7d152628dc4f28a710cfa10343a48816916700cc0524511885a43ec371808b08824daa135c61b0add09a699681a1834210b487d808b0882137403c826b26ea22ca0d0d0f1002243b421690fb0dc6022c22083fd09ba01e421f8a5f0aee068488186db04d2221c45e91010fee216c53e8a9314e215d409590f521aa0b5c98c4269885a137403c826889bb004487690f1085a022c87d904900c608ac26e90df0106436c187928f22061b6c46190f90b02117c288927326c54a3e87d88ab09b9437e26e9049002243b487890fb085a1b8c1fe808b08823e947d0843f0aee297c31e90df2202144488181a10b2e21b487c845f21ea1adc8ab90d5060a0b5c6c7515780b210842b39326a1bf43ec45b84dd802243b48789049085a43ec26e808300fe436c18790df0d6a44048ab9103069222346d75157811643ec35b90f508be43e435990fd0d0643c486d801121da0c3c852822b00c610b4371859110f623d498f81d10dae0a24399820f257a1e8286fd0f1209210b426e808321b60044876830f00fe4294115806303a243ec371808b08821c943e087db0fca43fc87e86d705121ccc95f820e89bb004487690f1209243ec21686e307fa022c220843f0aee297c13591010a22440c0d084dd21f1144611580630db622349b3426b885a022c22090fb0dc61ad43f78724802310b40458441010a0044135851121be455c2ba8570a2af021409550df916e43ea288c42d21f6021496f8510a12718ac849451184d6412486f90fb011610b404286e308820ff421f8545085a43ec371808b08820ff4042843f21f2117c87a86b70c7a144487d842d010a4e3a86fd0fb116e0042135d325002310b4045844121f6) (q (ReplayFast.packedGroup 6 0x13ec02e806300c2017c87690db214a076437885a3052e440c111830b02ee0cf44e98953013a0034920907489f743c419f82f121f24124008889b011a15dc28184fb0b46440c366924521ea4b7c2cec935148d13ee878833f00220bc487c889b011a412486d84fb2206167421b808521da297c72e886d1c891676046801105e243e4878889b067e412486d84fb220619bc37685970b3a140c7d28fa11eba47e433486cb0da21c5c87f90ed0f820a64111886d10ee1efc39f873d244a180c4778920a3f3004492292df21e93d7619f80112092436c0468577148229245488a2512de26544a885ad256243b4185937e8cdf43c40ec90ed14be2f2c4368bb48a0743c417890f92092004444d808d0aee4354986934d12a50cfe17890f92092004444d808d0aee1bd487b84a107ea1b3c032842b248a27dc4f790f5144a2a4452489490e264b4c04d869d21fa137c951408d85e243e48248011067e140c8fc808d22061b343378f5d01064af490490ed06160744031820f133e274c52593409ebb19bc008808d22061b3428182f121f2412487b8065260a27dc5128a4913864d0c99690f48cdf023488191f9067e0bc487c904921aa48f487b92bd21da018c281801120920bc487c90d5011a440c366924521ea4c344a989d314961c4c96990fd0e2a1f043509101249a41d43378951144a267419f91f9247a43dc95e90ed041e0c2c336894b152624bc04180371f4a3e840c0817f024604d43228015015e429427e8f5ca49b23a4926523d80ca4c148d2930c811b47e419f90491f4a3e8419a808d21aa04b4904817f0042005c02e808300f606e487b90a526b64d9c0ce922925de0392046c33f23f20cd42819049002248f487b86ed010622a4046910121da1a8436880630e2629c4986523d80ca4d6c98651f98022436c19f923d21da140c368904905e243e4030924521ea47e498690d501364a8c96f8a4714ba2854973529da33e0f9a94cc4a1253947e600886d112a625444e98a251496267438992ab0d42440c8fc9100a47b0bc487c833f00221bd499290f7094215fc72b4503867e0bc487c90490022221c4478895220644043fe850321da1b44031923d21b60cd445492370dda43fc87b930b07ea429403d920921aa4d7c986523d8022223c88188952202140c876806323f24c3404d90d5007615a487a51f98022140c87686d112a625444e98a2513f22674945830b11521bb487b85a187ea4afa281c6ef066622a219fc2f121f2412400890f11136497419f80830a0643b4368806323f248f488186ed0b42103291ed04900c6004436882f121f2226c04f9285133e26543e089d31522292c4a492d3013648f487e45a1802243e492290f525be292451289510b41491601d9295138547e6824850321da018c00886d124ba0bc487c90f1113643549868951144a267404f91030dda4912281d25d067e020c1fe82f12092004437a8fa51f421bc421f84a32532017c852850309fa4c2419f925d0de2020c0ec90492532017c852829704460c2c1fe84fd0a06004437a82f1087e128c87c90f111363e947d091f905ae429c880529980221bd4178925d067e020c1fe86f1087e128c0ec90491f4a3e8497c930d0136435401992a3025a00c494c80b924b14be600892f90dea0bc492e833f01060ff4378843f094643e4878889b12a6274c00891030d9a292c38986a122021c543e092d321fa1a7450c8fa51f424c4a926c27924994c4e47485650aaa103c2e0877f0c921cec49286430c054be600882f124ba0cfc04183fd0de210fc87c904921e2226c96b9371052e43fc85286cb00be49142d0433f85e243e482490f10022226c86d806109f6440c19f90ed0da216b497c899f132a43f44e98a911496252438a809b0f8248f695187f584f20ac227dc5810fe90cfe00886f505e2497404283fd0de210fc25181d92092436c03090f921e2226c7d28fa109f64c3404d90d525464c4c96f86690d961c5c87f87c1053248f419f833925de0ab2989d04921b6018427d930d21aa026c9518a4714ba285417890f921e2004444d92e78b8219244e4c19d039513ee00886f505e2497404283fd0de210fc25181d921f243c444d8fa51f42254c4a889d3144a292c4e492450cd21b2c38b90ff0f820a6428084fb247a0c2c481836525ce229488082d72613496486a524592a228944e4895313a6292c008871325a61a7435090fd22021ff445288e91102491441d52e7a5b221ea92cc56724b14b7e00892a7a67a1c4a92ec2f100221bd492e4817a60a15f433ad33113dd154e14b93a085e3412400888170aa615dc2c885932206436c1788675249f0c2c18e937f21d90bc600890490aa615dc40b85912206164c86d87f521e23e947d088871112440417890ed25560c744ca899b152229744a4897325610bc60ec80850de2471c10f832523f60bc41b947f591220c4c33ad34f067b1b3419e4553902e412433a8a1f0cea205c82480110fea436c9538553249e440c36692df261a435296fc08300224824185833121da0744107899f13a6292c9998712a49f154c40b87f521b6020c33a904900221bb419a88a9011a482488090ed21aa1a8436880370e2646cc96f4553902e1fd486d80830cea41240088fa51f42221c92791030d9a2224880938321da07442b190d50aa600dc37490ff0cca) (ReplayFast.packedGroup 6 0x67c87b4503a5de060a27dc1d90682479a0cfd0d502ce43d40468075008a004435183f5033e431c4f8419f83b242b4213821f0dd643fa0b3c08d0abe12344de4091a1e2435487b808d024a059c881809121da01dc0b54091802208b4048416b83b21bbc2a9821e82cf0fd495a40ffa59a1c42076d2cb0e21024600883f50b5a4bac4cb91011526157c4f290f50d460114205408d80224124046823721e202440328a1f21ed02460089049011a08bc876823721e2024495e8085015203b407f85450c7a16a207fc0ff21aa02348248011046e43c411790ed01220214054910301da43e444792bd21b6160423481d90de2471c1858fa11f4a088c1fe86f5087e128c02c82ef033e055c09192c881ff02348248011046e43c411790ed01220214054910301da43e444792bd21b6160423481d9238e0c2c9ab40ed80224124046822f21da024404286f1046e43c47d08fa5044603b417788c706e503b60089049011a08bc87681d901220214378821f052e429414c8281046e43c48e3832506164af486d83fd1f42435409280ed08821184049843f21ea15dc2c6858902d2143c09b8973095e2974018895d00aa03f4057907481db4124008808d046e43c411790ed01224af486d8125006e076404286f1043e0a5c8528fa11f4a088c14c91c706160ff40b38a93125e03fc87a8473087e2ca4593858d251a00542879075015a129c02a8275034603b20b3c125006e252c4b8809702ca044c0d681c3034641d207fc0110d460fcc824803721890246048801121ee1b3c1fa904908aa03fc2bb842b13e62a044ad89ef152225244f88a9313ca023411790ed046e43c40b3808100fa05ac2d590a5012e13ec001833f850203f20b3c0112092023411790ed03b208dc87880a90b560cc49c9409180224124046822f21da076411b90f1067e059c86a801121ee1b3c1fa904908aa03fc2bb842b13de2a444a489f115262794048816b012e00ec9884091802243dc36783f52092115407f8577085627d452e897313e62a044ad808d045e43b40ec85030006001404881690616086c140829701fa4292281d0490022059c86a90f70d9e0fd422a80ff0aee10ac98e89f082d70044824808d045e05ac8764167a0920044046822f21da076411b90f102ce0cfe9cb90da82d7005c03e92d5267d03fe008904921ee1154046822f21da076411b90f102d60cc4040821b215a27cc540895b00224124046822f21da02040ec823721e20cc410d8297214a0a541408fa51f4205fc0c081ad0052006c09980ff23f6044c83a92ef034603920b5c011209243dc22a86f521b60cfc86d816721aa15840b544fb83b20ccc377821c82d7412400890db21ee115437a849d1b8e05ac2c19102867f4a6487c42f18c8a0b7e253850884470764110821f064a47ea0b3c011209243dc046822f21da076411b90f102ce01f4111910306661bbc9d0821c84470044824808d045e43b403e90a5002e11541fa929b0b0627c416f8a930226279496a907482d70044824808d045e43b411b90f1116a4dba0b3d049024a004487b845507ea023411790ed03b208dc87880a922064a6c2c189f514ba25cc0b4830b27120882054c1d921f502368248011011a1104230845508d243d487b90f907f602a402e806300c243b486d86f124fd02a68248011011a118487a846921f2158405490490022023423490f908aa43dc22081670b26231c97f4167a092435401b80a90022023423090f507f611a487c845521ee3e8486d812502ce15dc2c685910b12440c927816912e629744cd894f2516025487681d9010a1bc48e3821f064a0a5c14c8137214a143c08984af20ea01540184167a09202340548167069e0044824846925f5059e008846121ea11a487c845521ee110438086f902ce440c444938082cf0fec00886ed087e01fc04290a521da059c4ca8a911292025488881130d7a137c83a416783a2221c107820d06160a2498f887e81534124008808d08c243d423490f90ac2023422090490022118487a845521ee11a487c90f107f643540548593010610fc37686f1220643b499b9380815343c482490d5006e0234008846121ea115487b846921f2436c0b385770b22440c36680a882cf023422080112092115487b90f121aa118487a846921f2436c54683fb087e1bb4378910306920c4c6a6408da092088c87680630022088c87686d124ba02342bb82f121f241240b5833f21aa059c86d85a30106440c9a8830b23c613ec87a92df148e292452e8a25142a25440db90a526ce067490281ca89f700441f986a3007647d44e14167867e435482482f121f2023492e822321da05ac00886d1248a43d4953833f21aa004482482f121f2023492e822321da05ac368924521ea01640e88577148629045248a93152228944f2896f132a2544106809b013a0a040048005254629ec0b3433fa0920bc487c808d24ba088c876816b261a254c4e98577267505ae2bb8011110e223c44a91032202168c3fe90db02d64354952856921ea1a8c01d92f321fa1aec474883a84474974111808d0aee0bc487c9349209105ae3fe8011006e4c340b581251296254c1858a9313a648dc4f28969149643fc365833d21ea0cfc87e869f0f861c4219fc8e924aa0b2c0a2433d87e61a8c2054223811a15dc17890f920920044878889b067e))) (q (ReplayFast.packedGroup 6 0x24ac00a80ad12de27ac512899d00f21b44508821102ca0a040d68110942301b4048808d133e11dc87a8011088225a44f48a5d12d61b6416589ef86160da24efc7c30e190d2e22e833c820302441a5808d00f2004409580a721aa013c87a83f30d46117408049bd811a01b4478499f815602324cac08d21b643b4036801112a211044ca90f908ba43d4027899e86970ff41a5808c933f43b4046806d250e02424cad0db21da01b44a8844101220234420834921da43c41878011011a01b40488841220622446d7822d00f222e4095910125d643524a8c95121f2436c04883fd011a0044878889b132a43b40e886d1045a0c3c93a899f13a6286452589c321ea11dc2de834b8aee16041a59102933700443e087c321fa09dc1584995811a024403c899521ea013c23b80a6932b076404886f1011a01e410f8297214a471c4a890f921e2266c05080110d460fcc185895121f2436c44d808d0096265486a867b02024d742c09101114a440a4cdd0a521b6004444d808d169a02844cac3f3011a0044019804b0092435483a8125067a4a3486889e292e702bc07e4969808a0cf24adc19d02ae00a40724951811a23c604888ef890202aa420c48107fa16441a545ad8e721dfa26fc1ad03910cb603b80a0864f1b3c196921724bd088635e84de82d70f6c8c94091811a004437a8091044205ac87c8895220215a424c80aa82d7024487b8011064e05aa054c077015105ae048808d0442221c025801121ee1b3c0b590ed03a216b487883710616028403990a526b227dc512899d04220a0414482af0fba43fa398c9d3133d16b600888970b5905ae04680910442004403b816b21e202a488188890b5b158c880416b811a01dc1108011112205ac881440b845a16b2110c01121ee088487c845101221b3c1fa840b011a1be6025850380ea0282205d0db0afe102a214c3e10391102e33a842a865b07441fa899513de083c9a5842a8443024487b822100220c9e223931084434ccc00886cf04422d3419390ed065a43c41b8830b25ca4d62204c325073d0886046804b064e43b419690f10442436c2e990b2865b4ccc04680110d9e08b43898a41152226542d690db00ea04b493b4327811a01dc8f7419f808203342044091802243dc86a8091033e0c9c443888f22060dc400884510d9e0fd4185833521b615fc994929f08550c9e193801121ee067c22885b10122435436783f50dea373424c832d21b615fc21589f514ba25cc98b9328865b023403a808d0653013c0504327a1ee067c04892fd0df2004210dc4a709cd067e0469303012243e40cf90ed21aa004487b83f50436221c19390db065a440444491032202023486a837106e60ca4183840b25e243d2205c0110d4201148e791ba86df06b490e929f02c90cb6008855f21ea011435186cf07ea48744f88a9313ca4c6a193c887011a43e486a83f5002201d42c790f50d46011419391011112440c20583350b2a27a41b7818114ba0b2c09191d0864f435404690f90b1e43d402280110d9e0fd4193842b13e22a4c046858f21ea004435183f521890c9e2bb808d21f2163c87a804500221b3c1fa88ef066a0cb419391031082140c54989f10851140e00886a3011a3e947d08a3713ca4b1c20487310962140c83a84bf21fa1aec3f488f091df023442bc07511dd0aa68dc87108437024487c819f21da43dc10d90db21f208841a789de8443004436783f5116a230488191010fee160c154929a843743dc86a808d00221b3c1fa822122021a842c790f5008a086a2c7c04f091a42ca110c0110abe43d435190f70d9e435402283f50437102c92489e2833f024400890f7011a01dc0549103043643e4228857d111e067a10dc08d00ee43dc008821b0882111c99a421b811a024403b80a92206435400890f70436221c44491010abe43d411090db024a4c5c95b4221910e4e0a10dc08d00ee02a488181d900221b3c1fa858f21b604942c1929b13e227dc4fa8a93144a297451b8a49150a25cc0b4830b0436088437590ff10ae43fc88188c112b60a3c6f1458f811a01dc054910303b2004436783f50662086c11086eb21fe25442bb858f085642344f889f71526289451b8a49150a256c42bd1010d421fdc38688570f1a19f44638b4c92b7004436783f51182157c5a68daf1bf243d442686a30cfa1e343864951811a23be0c0801b01410a3e31f908c812343dc04890f921e2435400886cf11de43b4116828f21b615fc939428fa1f2004436790d508a243c444d88ef21da08b449a90f5051e440c4a88a9114222904389934325a61a7488090fd21121ff41fd80110d9e0fd49b5808d00ea0044367817f030206dc01790a5261643fc37387390d35254600886cf229523be00890f108a2435436783f5011a076403b88ef22061bbc4a890db0afe10ac4fa8a5d12e64ca4185822092a343c44779103011a01dc27d4935808a270c8d9833c91df004444d86f988a2205a0cfc6752609024604890d521e2023400890f7088e43d42af9101009e11040cf90ed045a4bac85990da833f023400890f7088e43d4220804f02cf01dc0534091a1e2004487b809121b6059c87a86a3033e43b400886cf0cde440c11686f924be1c4444387c10cca072449381b71206429498590fe8df34a3c008466f845a224404f8553a3721c4a0cfc09121b6) (q (ReplayFast.packedGroup 6 0x1c32847d16711fd42260c981caa0eb01b420550498b6a332a076d21d0f8e03b27dcc14d026d3e9635088970e2528f60208a3c9f4719141ee81be9f431ebc2864f9f91864d927cdc0452589292e1878a4a817302e407348a7857e04da2aec6e1114e15727aec2c3026d3d562b685fb09c53d4625384e29e9f01dc5124b4d92da279a38bc7170cd21c52593c1d1061e102c1168141132e19b44984aa58d7a086a508c89114212a6632381be952712ac05d4a919f363e743014a8d87b646a2543c4b721992a0e35987d10e512a0645e857294f7147472d4a6da366297a534ca5f0d46011452191c926a9299e2da8dc694bf1a8c3884a5d8dd210fa525c841147f4ba44594a3d896e42ba51dc03d096e101a517ca2f108128e635e8420946f17d42fd850a94630c2c4424a2f93f21cc41064a258532288e375821e9443221c2eb4a1f8c6e499200ad1cd0029287652d879e94371bc421f4a198dc610fa2cdc0210b35285e1fd9156942b1bbc9194a1380de4a82508c6d12509281e031927a9407233c84c495b80a2256a0cfc3f3033d19be368866e94031b5498540ef80c603ba4ffc3b324c527ee0ec91e893ef0ecc8cb408d87f602324f5c07301412796228934293c3018c99b49d387f64ae24e8c3f52535273e0979228939b222489149078fba241a4e5c1cf1ea1271e46790a0937f186c5334199830e06620d7c189035d06d60c481b491cf233c47341e7839e079a0f6c1cf03d907960e781e483d7073c0f5419b830e066a0cbc187032d10161f98404880f0fcc20349bd86a246220d9c189036506c60c481b084230744108420983a20822215c3f5085508360e8820c8417074410548fb91a223ea480c8d1120123f646888fc936f233c8ca49b5919e46c2471c8cf11c5239646788e491ff234447f496988ba25a24c0c9e11301259e4f08966926b28c449a49a7946228ba4d2ca31140523ce4e988f291df274c477495393a6254a478ca2511e1268e5128a16934328944fb4975944a25d24cfca691401266e53489fa932b29a44d0496394d2258a3fdca990ff524ce54c8932925f2a644974977953227fa49bcaa5126d25c655289be8577297415d496f94ba2a0a124ca81049125b65408a0692572a4c4954955952625523fdca6d0ff519f651f867c92d728f433e4951947619f249dca390cf917a651185e8926f286c2f44935944217a2499ca1d0bd10e164e78384925f27341c242bb936a0aea124c9a5049124ae4d1824891e7269c124401592660052478c937002923be49d8014884f01ac21348b380e24c8a454c453244507fe0eb81fe90af236491741e98d5607a2420c071243d201e11990aa8ffb020c7a747418dca3ee209bc18f026d1b6646c880684ab076c12a421f83b2087a10ec1d9043906ae0c581aa83fb075c0fe41f983ae07e20fdc1d703f519ee46d8740887f0ff421f42c983ba0b220fbc1d703ed06fe0c681be8b832354479457b876a461a210c3fb084113ee04084fa8af3190c459440d8dda10322adc08126410c6603e938e816702148eb40ad87f63d52048c6212345023626b8420802302340568075014200444cf80b30122023437a804f0b8a1262048c0b321ee024403590a5011a02b403a81b706320282212c6cf07ea4b442124319803605f218ac45d1269083e4938829124902ce4cf808d015a01d41fe83150096120487c820f016643b40ec812d00621bc421784af24a61914082850f03b20234056807525b50c56046848121f2083c05990ed0de2004423b90f5088243544b489e51526284c2de8577062a02b400886cd0d96440c87f92d706821ef42b887fd11090c56008896913d6289452486f103b2083c351808d015a01d47d08fa50e1a471c10f8337053247ec4cd90fe841f02b4008889b111e225487891032202168c3768335115102ce04680b30096023428180ac82831b440e88553041d02ce2178441011a11dc87a80110da2074405990d512d227ac512899d062a0844034814121490c562208011011a11dc87a86a30da243544b489eb144a29249714141811a02b403a8fa11f4a271a059c42f0616023442b80ad811a02b486d80b300de019c87b90a50de2040603b81d9052e087a059c0b3011a02b403b895108824cd4059808d015a01dc4a8844102560fcc00880b321e20234048810121f22104881889121b60c4c36680ad0de201dc1fe8951088210fc2c4863d0aee4354092804502d225c44bb8a9313a624bc543885b0cf61fdc8808141214a4a344b641419f423e9427e855b0c050406056808d00ee02cc4a884410022117499a40f98bde143a059c08d016643e4478808d016643e486d806f11de43da059c01121b602cc056808d00de43dc05491030b02223c055844108ee43d4351908e816702b404681d900ee02448e3830b0152440c86d85810022223c0808441240d02b604690db21da265405690d5009601b404880b180f20282056c06d012202344cf847721ea0fcc22089bd21f20d3c00886d103a23e8c7cf812512d201144f589e313ca27a45128a91152629744ce892b12de284c4b580150db2050405690a5016602c418a821101f2059218ac3ad062a0c641c289d1139627845528a23136e0b6c44a85bd0b8215ec2bc860b0bd102b60368091011a267c23b90f507e6049402281d1002211044b489e31522) (ReplayFast.packedGroup 6 0x453c8fd90d3247a45641178237046a4454896910500fa0a5c85c821f064a0cac33f81fd03f60bb4922c267073d48f6052906f207640dc18c9115044e08ac882912d0d7207f40fd826f04ce0b8c1cf829b23d547ee01a8113245d27d636a8065006a04643cdd1a5243907b68ae80a520de40ec81b91fb220a08d411382310072456488a912d0632156c37290d321d248f412b8275044602148a38495084e27c44fa898d23e248bc08b914f0fe20abc109879b0e4e0dac34e82cb03d91e6e24a888711921e6c8aa4495814a41bc220844f08921252917c05f245d48f6052906f23f6441411a934722b148de3f882b0a3f70294837923d225a47ec88a822f246d48f6052906f046e48de8ac923384e246a28fdd03b206e09ee13d827103f649b433f868105c6088c8fd8021043a0954195839ea45f109c8d2d1a5012d09ee176827aa4530c3c6a65223896e395290fd0cd23661c42903c04505a607aa8f4c06d061e2a6a8e8c6c303f9473e15e83db068d46a635c81faa31315149c551578c36086a881c0470d624d541698b2793da24f40f5427b84f607da24ad14f227a124e35b808c88fb01cc23f42ef8d6242d48de9354847b1b9435c9211043e07f40b581fa82031b140fe40a5a60608f488a8f4f22ba01dc08090d308fa451c035842713e227cc8e49281164e421405780a5229e045407e82811f7a456451e9103227902960529155092602aa052c23d222a01dc052913d05de43645939085007a04048698f4f22ba11f48a3842713e247241a5935522b21a743728495169b1fc439440a5809e12240524b278202434c11e91151e9e457423e9147084e27c48e4807705de436402480a5164e1254249848922b245544b4913c964f08f488a81011e9e11f428644838d8a07ea23ec23d222a01dc8c4848308fa02aa241c23d222a3d3c8ae82ef21b20404869914f022a02ac23b8481090644f48aa915912d212dc3e38b4c847b4c0c17790d9164e456411e807523a244f402280ab092a120c8a79147108227c48e49355080e1a7435884b7220a42140268a1384e207ea11ecb2722b243a4509823d228d284e17790d92352455409293030202434c03486dd0b4215fc4fa8a13071247c40d6932906160c3c89681c906e219248e74b27a352455498181010da22c9c1168229225a441484b804d22be22548ab91470a0643a433ac5a10afe19d28abc079014a11dc23e9156964f1b448d4915526060404869806905de43649039105009a47a4896889b062a44f436281fb04e24214057803d0a0643a40928b26a3d3040486982ef21b24c0c8d49207220a1b448aa8069212e457c44a86a10e2629048c291e90419481e368806900861a9490389cb04ae487c5209185041a0a04153521f8e22485e3e082b0a40f1b444c5898d230a290c10692e10e2146a698182ef21b202ac2468481092e44f48a39159008a1a8c8d4520584ae09c48828229139547e69aa913ca3af18f499742efa3ae451c03c82ef22aa47d6240812aa3af012c196911523ae02aa8f3c5612279475e1779155091a44f424b91590926453c08090d300d61b3c220921d13e2472451e908513f21cc402591ef00ea43a4205912d23ae08a4882827105e607da8ebc06b0d9e48744fc8731041a280414091e685df012c177850321d1465631e85a485df012c080832d222a0bbc8a38079014611dc241847d22ae4562177c04b065a445408090d300ce05642bf86dd232a02ac22085a113ea27e48f8873123ea0c2c8eb83690392072c17782f321da06741c883e104fe0a9a8fac10121a608448f4c2810512479e15787dd22b9475e32480ab08820c2c1b891cf910e16fa8cac5b102b2108c2d5857f222a44b41a4830f1b51040603991cf00e602840809115015611048ca8033009a4414358822923ae45628d4d1df26a904068d4912d01561104039831902020a5c8ac86c90de242e48cb914706624214874806f243a27c48e482af147a14e48a751a9a32a46a488291b180e6452a8d4c233044a456418c9114a32b01cc8d49195227a013c24680a4a32b46a44f580ab0882120424b8493228e45648a786cf2329263e8e6898ea35301cc8d890d92352456418c911523a244f402289eb009a441435880ab0882475e241935523be451a8e8c04f091e02928d4d15500e646a48e7c329227946a68d890d9232e421401e91a908ba1a8c4b489eb14d227b402687c1127a441485a91c784ae0ac28ddc073065146c603991eea3531b2436881012229468e26b8542a32f01cc2cf51958092421453687c722ba0a7c8525157a29e44f48ab90d30142012484284e5022a464e25b8ce0a313167c8425187808e4d528abc229220a452e02680a094471b44117820c89d7018c117930c89cb13942f784ea85430a845115123806205b40884a6d94da28f2860c3dd068d428685090c08b4301bc2d0511183823502881c04f065944063278933145143fe377821e92df216c4b78a46858b0b1442b50fd84a61a6a87dc5f50bf6143a87cc4a7095e4e1287bc137006143d6521870ca1e31b3c35192ce8d131a243bf50ed8c8a06fa39fc73f016e0952863d0c71485436e8d9870ca1ab37c42da8de0a1a31b7c35987d10e4d431e8e48404a18b12d48574b4d969a14ba856c4a709c142ae1ef839ea14b1f7415750a1a3e227d284cc69f0f92))))) (q (q (q (ReplayFast.packedGroup 6 0x648ae80a520de2ee475b914f0232337c7adc475228e292e36a8a4a9d6f1fc42438728977327bc00190850032029483786c90dc6451c525914f090e3542525c035023246da4f7c6b908820e244e7cf9f22a92716254867a931f0af41a3474189ca04648c942ef814a41bc01a809b012a116c2248113229e09a61959146800702948378003006600e4919910480070bbc89680030fe2124400c915d014a41bc3a091150dae263c4a4809b08820dac8a386e309ea1ca486986b905124414134820c931f457436b8003092200648c290bf041a0a2486984f5228e0dac90e474185de44b400187f1092200648ae80a520de1b9418c90d3131e026c4a4894f217e13bc213914708f63d6c9bf87410e52221c18591050d6a0d9416a915e931f1b94220836b0e5a1d043949147110e441434e86b526fe457c18582d503d625764e2836489230294837806300be445418c90d285df000c3f8801906de455424a849100660154029913d220a0bbc12b92368923000c3f8836f22aa125400c915d014a41bc24890d9006e354423d914700ca136636a92f6892b0294837895d0613117c1844493931e0512248c003207640dc3f8819d23d60ac40e189cf07c24bba134c0a520de00e44cb899d131a4a4404d844106d6451c134915508be44f402a849286d7029483784950892015489e4269814a41bc01c903b206e198c2a184f109da136426b8603227a16243588a19216a481c010801704ae43640ce80e48007453c00c915d014a41bc1b58269222a1b9418c90d300be045c248809d129625248e490bf12b2109c8a380851f7a0a0407e800313de457c962913d08ea337a4f7c7ef0d6a22dc3934491814a41bc220845b089e119489e914722aa4dd4042849084d300648ae80a520de018c36b89ef21a6045c144820d13322674940929104d127be8ae86d7014a41bc031912d003202d44f78bb91496451c03f8475227a00ec04d8a0712920a048c2811123d206dc8744a4ba2ba1b5c052906f00c6006490e8a4b13f243a439881b700f608341408110977302d4052906f00c644b45dc8eb7036e47dc03d8111228e0a0451751f7816a0294837903b206e01fc50c863d09fa4e5489e803b02220a045034eb7840244b4874834914770c3c72249ef814a41bc220844f08ca451c8aa923d00fe12462e38a1886d7453c248915d014a41bc81d9037268e09c413a910500720dac88a86e50632088c8699147022e48ba1b5c0a520de453c248934704e2441401c82570032457403186d70136029483780630072252c4a4898d230a42d40f28a9b0d5e0b2c185915f117e0daa3cdc0a520de00cc01c81fb2209088e042822289230294837845b12ba0c2635b913c847b1b5c031811703db0a2404c808fa3ee083200cd15d014a41bc81d9037011e005c01981ed22b2006411e908500aa014c89e9105044e08c43589115225a1b9418c822321a609d402f9237229e045c9b64019802e006c00c80a520de124489e845b06121fc48a74491814a41bc35b90c912ba4414118912c8613110439680a520de112422f914722aa1b8c4648729225a1ae4118910484df117c8aa423d83da45640198017014a41bc11e9115044e1b5c882805b00ae44f486c8309228e09bc11e91150612451c36b80a520de018c3cd436f91921244396426f814a41bc113910500b644f435c822b225a018c019801b207640dc08c8113229e434c3f891eb05620a0414d824b03de09bc1cf836f0d160b24185855ba582084226ec9a124390dbe052906f00c61c9c45f915f258a278c8c289ef04210c26052906f06120464089914f065713d48694309814a41bc0318309012d0c9626e91548613252c4a491c912b20c2486984f51476453a184c0a520de018c057828901f908f6052906f06323ef4869828100be02bc0898097262a25220f6c033002e0064052906f045e1b2c11b8235222a44b4882805b00ae014c89e90d9210a11840f6914700ca08f4874833121720a0414b90d3015e044c184423d814a41bc032812523f6434c14b90b902220c2c1b741ed8d46029483784610656434c02f811326d9023e8ae80a520de40ec81b81ed210a0c940479105047a4564117823708aa44548969255228d08f6047910508820294837903b206e1ae44ae912d0456445411e8741010a156a4aec441014a41bc1c4915511921cb491e855b8fe2451c227914e87131104052906f08a611948a3914f0dc62d32047c0a520de023c0498441210a40ec81b8235044e08c48ac9115225a076437283190ab6434c87480af1d6e451c1fe808526fe088c10f8a1906160e2c14085770c7a03f44ae923d071223240b485a9024617ec8fe523d814a41bc9ba8f5b227a116c8a74eb7814a41bc227844908a6453c89e91550fe2232475b4325814a41bc01a903b206e0c948a3923d21a6017c0898097129625244aa8959249e45641178237046a4454896910524ab0214378822304de0bb40fb524f814a41bc08980af00be493c8828227222a021419f8fbca49f1b8c052906f006a1ae40fd825701a612c4926913d096e453c23d8b4ca49b11d4210523d814a41bc01a832b22b248f48a783190232445411380630456441404b912d0d72252c0fe91c905ea457c462937524934b1489e432b80fe0294837822f222a0a5c4754325814a41bc81d903713ea) (q (ReplayFast.packedGroup 6 0x9ec001915922ba2a1c75b87c7229e2c9c24990d31eb7109c8a34eb7867e4a44524827b22ba000c8ac86cb0032297c3888715227a1a74350889b00b61632593c33f129242fc001915922ba15663e38559229d2a1e07e90e9067e4a44524827b0006456400c915d014a41bc0329147257a44b444d87170f8e124c8a7433f84f600cc8428019014a41bc19f8a7d801a027219fc0fd21d209ec052906f0066421401a801901320464089914f1212434a07ec27b014a41bc0199085006a0064030809b014a41bc030827b006642148ae800322b21b2c00c894b25224724524833f229e1f1c0988a3d0e2a1a8489e915f01fa44b444d894d8abe455207ec0fd220a000c8ac894b239200cc842833f229e28f489e805b014a41bc8ae801904f6018409886a122be1a74276479b80b613b2249c789227a11c424947899296472413d80a520de00cc842803500060cf48ac4493800645648ae9291149209ec36580190d8a02b402d84d30996124c389889b112a1636896915f09db0bd40fe44938006456481d90370d42457c2aa84ec85df09ec8ae800322b21b2c00c871114be1a84177913c867f25244ac90bf230a0294837806104f600cc842801922ba16348698427015e044c0cf9147222a124c378833f043d16364a48589a17e156613d915d0006456436584f509e348748a340fd814a41bc030827b006642148ae800322b21b2c00c86a50262453c07e91472586006413d80a520de00cc8428061006a026a098c0350d9604643e38a7d013103f6052906f00664214098800322b21a94052906f00c209ec0199085006a457436580190132252c4a49291131a256452489cb0e22095c3e084f521a602bc07e832b85020ab213dc27b065643a2276c4f10c0509ee019908500064564052906f08ce453c22a914708d2455413d915d0ffa1bc427a911521a6018c14480af250627ba195c033210a000c8ac80a520de119c8a78455228e09ec01a801900c20254052906f00064564230913d08d2455422a914708ce453c81d90371292461424985890ab213b41954493800645648ae80a520de021403f84928b130294837800322b211548a38467229e11048ae8a1b09ea124e88a89ef21a50cae2c685890c0509ee052906f0263044c19540338006456400c80a520de00cc220846708aa11a4230914f228e455489e84d701fe02b434e867f0d8244142b087fd22be00e486c90e905b2049424981ea806702948378033228e09ec030806321d2445495e912d014a41bc13d805f21a602d4031911503b20184874805d0006456409891050d4a00cc8a383fd22ba1b2c00c82970166448c27a805500a2453c89e90d90f8e297c861920684f7000c8ac8131220a1a943cd915d0d960064052906f0136252c948898d1492272c3888257242d04fe028819d0f120b2c593935482631e6c00c80a520de04c4869805f013604c413d90d28263014c019914707fa075c03f80b50062048c09890d90f360064052906f207640dc27a84fd04e248fc92b81930c46138421681ff026a0b2c8748061013604fc8e6894e89bb1a840d4c56922bd04c6052906f00a600cc8a383fd03ae2a1c869807f016a00c409690e900c21e6c00c84dd013225344b681310066451c001915922ba40ec81b84f5085a453c0d487c70a5e12c491844dd80a6137427a914e950f0294837805f0f36006404d827b814a41bc02f8053000645648ae894925224614524827b222a27be1448a228f37029483780390076441489e86c504e21e6a26ec0a520de045c54390d281ff11c40464033814a41bc032915d00064564365801913de00cc02a8053227a441435180ff22ba000c8ac80a520de019436584dd000645643e080191322471c4e549ef814a41bc032915d003227bc869842713f226844a98a491d6e026a13dd15d000645643658019207640dc13881fb04f61a74361912d0e26225c8af4eb7884614340019159003202948378039007600dc882913d21b21b140468485177315a48aa89e522bd27be052906f13de00e401b910521b22a1e0ce827124ad03b636580ec93df000c8ac80a520de01948ae86cb00324bda4e7c6b7090e023602a808c8dab0294837846508b6479c8aa442d89fa10b2288c19d24ad136635c849185e607f21c4c2d5071111ee35a88b70e490c26052809520dd0bbe2af915e83db1ac4866419f8dae00d408981ec800700640019085014a41bc0cf914f08f60c248aa846505de1adc8ae89f526e6451a1c4c6af03d50c2623d8f9e85df453c84280a520de44f4272845b2445067e23d89cf014a41bc0cf83090711067e052906f0006421401a84910032067c89e86b71d6e1b2437192f7228d067e052906f0006421401a84910032144426c91050d6211ec3f880a520de000c84280350922006496282ef22be252c35a898d0e5242d4371819f0daa451a23dc4d9220a27bc23d914e93df1104052906f0006421401a84910032457408c8099129647243a08f5b22791d063588a8688f7110423d44d9814a41bc0019085006a00644f784d90d921b8c8a38491014a4bdc83744d98d721d048a787f10e521d048a789ef08f702948378003210a00d4248801922ba11ec26c91468dab457436a80a520de000c8428035003246da3a0cbb9227a02948378003210a006428a8740977327bc35c8003210a) (ReplayFast.packedGroup 6 0x252485f80d3210a006402c827b222a000c81d90370d6e273c8a786d51082451c92684d10a024962094d2911492006413d9115014a41bc36884690e2622540d440d3803209ec88a90d3014a41bc0699159045e1b442b4915f0d4204a48aa8469112a0cfc53887128253158400c40fb84f6445436880a520de08bc00c889b09ba1c4a069d0d3014a41bc0898035003209ec88a805f0ac2455406991470dba114c07d91a509a503ee00c86b700061b7c05e80590842159c07d84e70fb21ca207dc6b700320164253842081a71adc00c8059249a129c00c86b700b2159c9268003017a13cc27340d180a607ea00cd0d9014a41bc195912d04f64454115803721a6017c00c86690cda067c8a78117012a252c4a4898d230a083454d828105060a1c18680d3055a095c06881e52209034e3ee800281a3029483790d9006e09ec88a832b225a08ac869805f022e02544a791f11292256485f894b12aa074481a903904ae09c484280af01a6034449884b1096e12cc25d8195025244f491d80ad0bd2110442080fb228e18c431684730b7645520cfc0190cd24364052906f065644b413d9115006e0c940cf8783140d079616981e4833f0c9400c869d000611040cf91590dbe1ca20cfc0a520de1a8c3508469227a25348af4019a1b20294837832b225a09ec88a822b006e434c02f8209229e0c940cf91590032025404d811308d211848429155227a198c249401984f644540cf91590da208248a790d9064a0294837832b225a08ac01b90d300be000c3c590352072252c4a4929112aa26348c28a49100e288c2058a9b220a0a04141828721d20c34156825704e24214057811301a206541c289430032451c22a87cb0e21006600186e90ffa00648aa889b0e25067e104914f21b20c94052906f065644b413d9115045600dc869819f1292461415782810695067e052906f00be000c184809b022642141b5819e869709ec88a80a520de08ac869805f0006083436e819e864b1f7c0014209a1b20294837832b225a09ec88a822b006e434c02f8003022e02549488a4904121f043ed91590da2119c388420986964564052906f21b200dc13d9115065644b411590d300be045c04a8949230a0abc140820d04120c3c87484790dba1194192914688f30cac896827b222a0294837822b21b200dc869805f022e02544a4894b0696456400186df217e4724420914726aa44f41b7c6b714ed0d2e052906f21b200dc13d9115065644b411590d300be045c04a8949230a1e0c511432ba1b20dbc8ac827b222a0cac8aa80a520de11a42758037129647241a5913d0b120dbc8ac827b222a434c052906f00be0cac8aa846909d600dc4a591c9069644f49488a490da208bc3898887112a457c36084790f36441223cc6d11292461454d830b1296263419ed20d03d50cae1b79159014a41bc01b827b222a434c02f8003067a044c08b9085229e198c3ef8493227a1184351849508f2451c42089f113f2263439892050656288a24ac0030a8613cc258914723be4332249c48523450cf61b7915904f6445436880a520de08bc01b90d300be132c04c894b12924a448e49203230a292454d830b0926049419e913d092a162634e86a50d4244143cd915e892b1c4c443920d014a41bc01b81448927434c1b79159014a41bc01b805f04f6445411784cb01321b4498791470006252c8e490e90106164c52e8473092511d633181c886df09ec88a80a520de16348828227006e434c02f800308ea025404d8117229e1f6c24a836f22a911d600187db08ea110424a858888eb000c3ed8949217e252c8e4827b222a11d4420914688eb0294837803708ea1a7435b91f888eb000c36f90dd0e5222fc23a924922bd163600185598d721f6c2ac458b80ae13622c4c72d119245522acc8c521b909be052906f0076158c137935489e3200416444d3814a41bc02f8475088213c2265c0a520de115400c914685fb015c36182fd03f9109e052809d20dd006600180a5003241ba177c9d707d509ee0018299214909a68a7819f89e6451a07ed105006700e404d401988ce13cc8a74003814a41bc8ae80190066421413d80fd21d2067c88a800321a60cfc2138949225a42fc95e8f5a8007132c8ae80190006456413d82ef220a134c35286cb0e221f1c8a780a520de017c032826889a709ec0199085003202948378a49252229f4052906f003200cc842827b14924a4419f90d314824574001915905de441435281310b12453a0cfc0a520de457400c806304f600cc842819f21a6132e052906f22ba006400191590066421413d82ef220a1a94098914f01fa242487444278006456417791050d4a03f4874827b006642148ae86cb00320294837805f067e04c44a49291229e42fc52484270e26451c44d86f10ffa4552155c29705550cfe01a805f26c50bbe13d80a520de00cc84280350006456419f894b23920bbc249c33d22790bbe8ae800322b20bbc3e3914f09264554330833f2522292407e90e904f61b2c00c903b206e121405684d30996157c2c5915f0d42288438942ef8926455419f929114920bba249c33f2522292413d915d0006456436580190f1244f4362805b09261c4438a86a111361632249c0a520de457400c8493222a018c13d8033210a067c869833f1292000c8ac90bf0ab1124e19f8949217e))) (q (ReplayFast.packedGroup 6 0x4a96290811ca547066c950c98115422392431c8630a1d4a7e32481c8a53714d410d52998196066a431d24100fe142242ec86310b92a660a4922689b70f9454c44cf899e136c3015297810a11cc2c88a1aa52700ec35192969447018c51149df8d3e277a946c61b094e4622458c6e111621caa945c07524114a164748661123d4a0e36688890e253ff616c81ea81db01c40764ff9881e128a154c2a90419154e2a9820c9fd714c49324fe19fd63ff47fc84571fc13fae9418feb08963f92941c4450886402a93fc347016549ee039850a945f01c45174a0180e2280293bc0470d6242d2903d20725262642517c6dd145d481e3589206a4eb1a8c86649038e72240c3e987bea4e711c493151d9a3b22392931c4d501594976029925c9f8723a44904fa980ae271a7c9c05b138d3c4e53a881a9e1f3c4c7878f28927324e498c4f139e263f0c1138fa89e2708bc11a8f929e1f3c4c1148f0ea4bb1afc13e81faa4ab01344e3522f80e648ba4e3c273138d13b6449881683231b0c27640eb8c02062c2f9819101d6039402a84e0a49f089c04c524d89da07f4179856ea49718cc0da52498d3e08bc388523d8452004291cc611076a239291bd17307d523ae04288ea8263119c3528235026148ce4d689daa463062c0c681c2a45f01e42854a4b889e292a00ac0150289488e0c5818d0389485e43285a4a3d31af4027848923d148161fe8508881718cc20551fd85a6364a088c191031a04428fdc367060547e68fc845308923faa8fccfe108be3ff28fbc6cd111e1c4a8f5c18f03221a5c92544858d7a12148f4c4d50841479e03291cd8462026a8e3c22b013524f649e867ca37b0c44720419f83d22644948819ea34b13d400851a38b220d1a8c9c3fd0a25457e1e583ea83f30bd40fc515d819e066a3b1c7630eda1a6a8acc40107fa169a8aac6bd0d7615aa8a7c609233a23928a3c64110da05dc2d44fa18a7210bc0878fa0a27b0f1c18f912d87d627064e089d88e7b236c39e860282ab05544188570a22b05bc0ba8030a20b15142e2856ca1d30fec1ff84e0904b209441a869aa1b318ac19290910c9d434e3058eb6864b0f4c19250858c163adc8e1864ea0df182c75b91c30ca140ee329811d12cf259c51950398126048281bc1ab0ad2139281ac0df035517de2fd85f70b51260e0da82659306193a130c26506ee09827ded16d22e20f644fc81b50f1603c42894f5b8a6a4cba75bc3b10192066a5dcc3e5124d2c9e89c90690892450238ac8cf0e2925361d2894c950f21942bc4a7d80fe10fa38ac71511c929de8b388fc843b1bbc10e4a718c1226d2510c24513fd285e03e90b8941f103450d834493f30f6431988fe939f1d5c77142e1875607841b082e0939312bc05d49c78d7e07ea25dc139097526ee34592d8934b18344724987900a07924aec6bf03f10b6e1c182da92b31e5447d4955881a14324a7c74312990c963158324929b091413149318eba183447349098c1a271a45fc43d0a192106478896a900321c443a87658ede1d9434d44ff8c5e13fa3ecc3cd11f9102640884088f37192c4d38a8e8f130d741f447838f2a23fa397c2bd06051c5649a8a9e8dab4674471466d907a05641a446698c660caa2ddd18b11c9163618484c08b130c8c91c88fc88130ad41d7840911c5159e375821c8ab345b447f4507858614062a4813689ff211447e44eb8d7e07f226ec7070f9d136653288de89a71d0c47244cb8a8a169a25dc809060512ce1018320892b04e418244798f2a11e2249c847064511e64dd88fe884f16d4329440b87b223f48b781b488131cbc16e4385954e45dc4da436b8bca131a1a5d1ab11c50cfe42a88fc86570f4c192c84711f90c66261899f12f90c365078aac8613269454f42a18d8607e2143ca9d133e131a141c56b04f7016451c426f80ae07da134c6b903f108264b1898683530f6c20482a2830b1ae402681fa81a70e2416a895c814b011c1c491bd258900de35b8a16803301ec8be40038032000c052906f207640dc28384ff01a600ec01b913d24b24362069c003003214148a380a520de13e48a7844f0352006418c9115030a034c00180a520de141497a9146830b000c00c80a5030a41ba0d4c0190006029483781a9030b01940c241a98032000c0d4818483cb04bc16441a9a2b21b3c052906f08aa06a401d913d006e436490e9159134229240698561177106a6052906f22b2115436792c301a6029404d906e833f29f404d41958da2018c5118a9b056a0f3c14689b3070906162829146825306dc0c240d38032000c052906f01f6445411380d3220903ee03e82a081a7000c052906f045608bc896855922b10066052906f04f6445400c80d3044e03ec02b910481a7006409480a520de434c02f80d3227a00ec0ca809912964724962915f04de034c89e80190d620bf48824195a1a602948378117229e199c052906f21a6044c84289c9003104a6069913d00060294837845b089209a2069c01900b203ec069856122a903f619789a904c503ee00c827b222a02948378227045608bc882912d09b24562069c0d3210a006486980a520de03ec8ac89cf229e045c36a812881f703ec06990850032029483790d300be11a40948117229e067426b80eb04e203f2094c42701f702948379291149206548ac84690252162407d912c832b) (q (ReplayFast.packedGroup 6 0x24443d5932b0c8e14e49028395057e1fa43f7876f0862143408581050062432406e827e8edf0afc16083950a724814440842f22c2143434d810b020a1dbc06e8030a70b103c88252458c3e466a3b7c3b70ede07c413f48018102087a38fc7ab03920f7c46b818d0c8e4cac43a88710a72481438f81cb0a7248140c683b9234e35bc9b684a70c461d8c99a471f87be0af446b83b7234e0e7c400824f05ee1c7c0f89244a6af18448b251c5a38a1d822cdc149029e00c20fad35f1b3237bc46b83e30f5a07d4321859b0af117ce0c58643094e188c2f985088b37072429c818d26ae3e8408792cb1eb6143c28681cb0bde10cc1dc8153030206ac00d859a83eb4d7c6f780eb03ea36629c1d19f07d907d629c87ad03ea07229c0c61b26694dce8b983ec83eb190c9028579057a0f8c08792cb0a1e0d040b9816d039612bc15183b90c02076c018814f03ea0bfa9b8c83905ed4dbe20784e4a6db4c246ea52438772490a9b5d17303694da61b18d56a6674ccc1f6536790721a6a9b1c15303954b5e082803093f74b5c4fd807d09b54d7e9af82aea5e31dec978535fa6be37ba9b0c39507160e6487e535fa6b60ac29aec39507160c028c9c1030061325e1ff919297cf0b0436c493992723e6a5f2cbe517ce1a6a649cc93192e1a6a9adc7bd03924d661f1932b26af092c08792cb26a313ec151427d876e054c30f81ab04fa0c12147c865051d4d3e256867aa6430afc018531184960edc0c5862301c6464413f82e903554c2e1db9191234e0b0434d40eb81d636ea976c61b081e4be42b552a18766184495092f281d737bc98887e901d5380631181aa928b4974183480390120c1a17bc87526410b8e4a289dc81d737bc6cc931105ee03ac15342918bf61422075c7ab0a72190c90288d707c6200c7ad84a701d6043c28484310fde0a4498582e30772071a401c9110f5638041b846018772062c15e92ec85c7469c171839e8b3703a491f859b037d17ce46b908d0c061bb44018597110103ae2f9860101d6139a976c3e311ae21d443890fc9c030af41f1834f11ae38040c583b9073e0a440e48647037e4bb484650fda34e43f41cf534d85660e54190820105450b8e17382e305824bc434d534b80a646a2750c3c91d413a4e9798e1ba33e0fba700c3a907de275c4bd8e011c364bcc7494e01a2ee25ec48492991c0120063d5864307be200427b42f79b761fa417b4ea1878e3a829a4c153060d4d1e160839ea6870fec1fe849885ef24443d582f703914d063068c5ca67f03dc0da5245882a20e43634a998d0619fc44042f78a72190c90283a9069e06341f284f70fde0fbc4eb917725da43b408588d7248a0edc8d3837103960af49c8887110ea0e7c127869b15321b1c40482f711c618140d54a99849e0edc4e9841915320c1a972d2e5060d4cf61cf91a7049e1a6a902c3ff240948f60098144a29b466c91350c983de4324050849ca227444c91e914ca48b0edc1719244a67700a40c0533790061a6a172c3b7031606ac1729190a6234c444945335881e1382999c9d722ee4c9497bc61b25ed4cc62e284caa65b0b8c1cf532b8c8e0f9427b532982a606aa988d311055d4c966f489a51ba94c8e3dc869aa64321c434d531f8a8e15aa970c75d25c14c7612789c4a63714c4272531990ce15e298bc3c723394c5631881b4a62714c48545311915e15e2987c78b0f954c2e3d989c4a6130ea448489ff15420df497fc94707d94bf61ee839e9427014c50952fb82c618c40d94a658ea6148453289a4a5f317ec27052f783964bd61db815301c606aa4d2c75313494bae2e9815325d54bce3088eb6a5e3104436352eb881e15c2974c9b70c2246b475b52e78d36218410a8344a5cb0e5413f52e384fe092c157486190c221ac34d52e1819a098a969c7a30f4e1a6a860c2bd21814b4631e850e8f5310bc2d547a58f4a1ea434d50378c4640da960c3d708f1424e4689092a527111c949528591724a12076c44d01d93f0e3f48fc2a4931b44924514f8752453a8e3c063238d479e22991e6833f00fc0cf42238de2088a536c45914d943c622390f0a3f720c48fd478387ae1e0a941c61f25812a962538aa493bf1b2c4ef4ffd8d424a0a357c6af1ff927d622789f4a1f3014487c52b380f64aca4f7c06313dd1d0601f874094cf16e453347fb91a61fea15dc1d5057523ce0e988f28493074c124492b83a624aa8aec3b122b94ac631992d2867f0f4c19f52a78c6e4b428c6c3b52561274630a92a683db011c0f649038dce240a0fcc6c303f10dbe371836e92630ecc498406f80de2742897c3a9231942c68ce90b0a24b44bc4448891111e4492965c6452595120e02d84829437021450d41ff80b607fa96fc3d922e245b431992d3036620f40ac85a8a5b7181c28e865085b70b6c12e515d8c1e457296cc151035547ee15e815323f54b564a382faa5a70f6447e44bb876a18444bd9177033212ec2bd433f8c5e0cfa968c4a70a66143a967c3a507cd4b36319917122da06cc18988fca533183c94c52cb87c2043c0df52c98a12180c963c6ed0b2e10fa961c62b0c9d4b060a988310add2a9655284e2950f2a1c4944f458c52182c3274f439e8a3d0c30152bf82ee3e8a95cc35707dd08260da8209023d0056057803d00294ade32792b5a12223f2958c61103354a9e253853309cd) (ReplayFast.packedGroup 6 0x47ee1dc91faa21b0f7488654019062490a9eac8310c3e4f529ffd3fd01a20bfa9fec2ff0d860c0a9fdc83d0b5d4fe61ee8344a7ef12bc28953f581060602280d2d7057e140297ec2bd25f94f560a9927ca78303343ae8260a75718843b885c084cf099c13151578a6a455a9c3c3cd07d9081e103820510814d461e7916d12e24e1c197527d8b8e45ea930c05524ad45364338346a12b462c2bd4203857a080a829c4b503d941361eb87950519411630d84e099471c143e74931876624c493092e098fb19147ad4c3b8dda21f2611c0b31add026e84a809a91cf26044734835a09a4114119905285cf17f42f8856c85cb1b7c9ea42178b3e012493e40b3842e02cc46a83b72446072c0e4862527ea092c1f0839f05ca0b9c13c85c0837706ec0b9816d22991ee621785a685d729445224217816623541db92230396072431293f7234e4fd412582a5219246441608217124e191c8cd82eb0b821de43b482730f721a6c182932b0dde053c9d542eb91aa1894323919b2322432412583b7234e20d417587b903564cac06e897d26a2136a10bc0b327ee072c9fa922311aa464416090c902d6092c1db91a70c4a072441585c10ef21da41398279060a053c61d8c23042d30ee05993f703964fd446a922302d607241db91a7049643248c882c1121620ac31285c10ef21da413c8273060a053c61d93c1016623541db91a7049643248c882c1105617043bc876904f230ec1f789d522da31f4651821698fb0cfc10b919b0c8231f261dcc3b042f1a6c4be89c90f7600c410b82a2a7eb02cc1db81cb0c4a4fd29fbc0b3039618941db81c907c24fd61578773106e17029b4d3691b7525661e78958a09f140c82780a0a7e70c8c0ac92caa7e31bac3df53ef8dca1c9a9f6c0d701754fae1da9298a7d31e2c4fc53e7876a463a9f2c4310a194f8e2a5885f10422f9a9a7c765269e1a6a9f0c7bd05454f7e99588af12514e861ec8633274227e29eec10f05454f6e223905ea7b30af41a153c3876a4f0a9e3c0bd278d4a8e1da86112545239e55088e6a6634b5c87649059102241499853d7894e144a9eac6e109ed4f4e21793d18c7a1422148c63d05214f3e1cf85ff017501f6377807d043d058e31883d9067e058c9d0516f87aa45ba9e6c3d709fd4f2e174839ea79307bc18253c787e246329e2c3b703de053c17f5333857a219c1a240b3816636ea994c83d12014c9600d8180a62301dc908527d8042039a09fc047027d45be3ca933f22de27e2059c0b31bd91ee61f187b881d74bfc55040b3875203ac1e680b3266503ae992834f059603ac93e83a90166072c1f789d713b645dc9885325a4fa072c0c593291542251c1f7932526d14ca60599328a64b4f045a1816b276e235c64f5311928637a46ab8def264a372446b83e326221c2429387430f9d4dc63178782a653072c1d4932525eb188c97a527d81660aba887d27d0a0502ce15280b31bd94436436820382ee0d1a059c1cb076e02cc8fd93c50405414630f9328a09f01cc8764203a78e4da41f79369059603ac6ab80b30406072a750c63d07be21dc9dd420393b6265415e818b076e2d0c59f8def1b9237ac46b83df01261c2c1cf8241049e1eac32181df02a613dc9b8830681670ea475093c107ce27544ed917122da265482880b306e2080c6ab49938c1a12f447242039b0a36ac99f8203067e34f46ef899301563724049823f118e44343f9904ea21315149414a1781c6188c10d40b3a0a23a841d493c107ce27548b680b29327190439185cd0a7210bc2508499009e028403a810b0acf28dc2d340b39b0a36ac6ab833f0406377c9e2910901563724049904d0ace02cc50b89930a19442644384410e46173488691092215443610e80b3217202042d55109a2121fa43ee85bf221a443c4d18a4913bd4f1647a8922a0a34f149e38370a09f413c2319050a78f24446f753c5a7820b2c07581c9015636146d58d571bde372410189fb012641329dbc2bd272205ac46c93b6a787463c2bd88038272200a9e0cdab06ae355a9dfc3a911c54ef643b84f6a7771eac27b5369a6d237aa9dcc5e711f925664238958a70f4e1c47d53b7857a05ac1ed88db25cd1ee63dc87b3261525364a683a513564e62919d23304b94ed6218849a917f1eec0189193117d4ece2e088252763094c9a750398a3640e2148c2910b4d4ebe25687b10cf54eb69c19298a7570f8c323919b0d3625f43dc82a293f70f94323856713f64caa9d4c2470f1e0a329d3c83706094e963218f5aa7470e9c94c4147885e14320a1c50d26fe0a8a002c147000a050a9d0d16f03654e7e32287af272d4e762f685fb09d14e664eb83eca72f043c7ad539583ba4c829c5c3cd27154d663de9358a727236c127839ea7230edc0f8882f06014e3e31e8f5aa67f18cc99f42e385c6047a9c5ca9515424b3451a53898eaa091412f4e0181c6380296bc10b25ad07d64b889b104060d5c0fa508b817a422a964cf5b094e042c964538787060a141905319a63224a29afc3d503694c1e8bb88e4a327043498350c9831e0afc8c8428b8c220ed4145819892fb04248c9476f829e40d238fc0f707aa4c52145d1ad0af5099e4d6897c83eb12cc1c1828a81d707240fa8def1b3203ac9af871f03960a9c1f2818d0ede235c1dc839f04ce054c17f476f87ca063446b83b9234e)))) (q (q (ReplayFast.packedGroup 6 0x4cf2877d13f2292115483350eb87964daa176c2ed265942ae46b82bd2155412e314864ea08f35346ad83591a9d20d682590eb208e08a411a8834a1d7412c11b822d1069411e823822f21d5412e82590ef044a08c441a50efa216089c82a504ba1e643bc115904aa96b149428b8ce0a5cb0edc02a805925c952ce1e480ea87170e541c583068b2f165c2164017802e52c632481ca802f192400b81c8a95f18249df54ad815a0bd42b853678a4a3b8a99dc3b903164c868d39321073d38064d386509533462c1f749838eea14d450b40eb875203ac9df4321878e0c82440d237036921c628f8e5489670f3c25945d79ae616d46b643358c5a0f2c4c140178772062c48887ab0c86235c32483e52656469c00b833510e2054c30f8e012336140426d933b1532175c4408421081a15b491ac5fb0a25220629c93e50a1a22049fa88272469175e2eb853927ca143c28688810bf611cc413857294cf299c6f185b31b9914060db850090e3005c1dc88d703160f948d387ab2656190c15e887110ea0e7c9c983b90316054c828861f04da466c9b38306a7ef269c3294335a5b2005e1dc88d703160f948d387ab2656190c153943f021e4b2c64b801726764fdc41680e920a1005e3d582a725964cac00b82bd066a50ba9fbc7ab2656190c64b93f699cb0e941d48ce485c70b8c1f753f789b6508425785130a1e14e420645a38c52161200bd2cb021e1eac995801b002e06042d187f30a194cee2d193f7222920b6010933a903f207c4164ca38a32328aa55c50f0c06151ca1354a9a2ba467ca045183879a460c27f54a3831a528c0df51aba35626928d7c6b3235d529e1d49174a94b1b0c41d52078076481aa51c805073d528630f856c900b0cec40249bd878e26f299bd19b266e180a27cc50509f21262a4fc1dd005e00940be834c900b04cc164c8050591527630e856aa9370ef470052d98c3e0ef406e92d8a93302048f2420981ee082299fc3d7267d525e32092ba92bb0b4449741ff8542257493681ff04de5122a4ac4a724b213a2a49c755225d52460c5928ca8b305dc96553b984f20ab29a8d16d11a24ee49a845e787522392195d16d28b2179c195548f90be152c2d2548d8c3e4622873c6ed21cd522e12283ab125d514e30689b4a71318f4a2992d084bf26ac49782cf04bd0b363aa83b322ee0b342f088e4859b09141d988cf135624bc166938893830ad41e3940d13820c82a44c3bf073d521e27c821a826b04d430149bd86a226f2a42c6bf0efd1e4e3c986f70f99520e3b4877905ed51b6432946ca903219c27b547f8c36180c2688572a8fb190c34d82f70f6e13da8d6c3b5235951ee1a8940c81f317ac07c5435879a50d2a3cc54f0db144f615a913ca6d34da447f5477a1861c3a89ec351227951d646c82c7073d3fe62e98ff8a8e70e8ca34546b874e0fb2a2cc2b528d54eb61d393aca31f463c2bd813928b151c61d789a4a6d30ed49b4546f85d61d829b4caa7155e28d69b48a34a8db171c95d546b91a2211c9a8541ba8362752a34c3cd28cf0d7c1f5546593aa45b427f5461a2e245b492589f901e251824b2c96507dd281e22986dd140d518e267856aa80b129c14c93d7280a143aa30c78b0545517e3a188090b81517610a8a8ca77b0f7c9de4813901a204c33e545b8dc61a6a983c2fb22ea275c2ec9306a8b3202493e5369876a4da2a2bc5b10ae151562a48547059150b635c81fca83745c4925536f8a7e4dbaa0cd4370bf642a2896c981154246824ded12d137950361e383eaa35b4fac8d689a4a5f70f4497d53b38cfe20ea080c05b02014da64bd9177231e0b5c2bd53258d6a20ea991c0bd09c942561d48c23a12a0f9a473c01b00460282416c82d0d3522fe30883b511ce463240ec40107f615aa40cc05300a20bfa335c81d0cd620623d9c7b32645050ea27932501d102ce05982b11846072c31283bb2832072c0c58c2311aa18940e48645233650343d7810f122e4da448680b307760f848d388e92766050c95f8dbb07de27548b68def079a506a0a1c37102860e54128942d0356053c0a487f3117d050e3d7810f07c21fcc0a154538a2610bc2a154518606015c180544f8042005c074544d8c660f640d9544b877620dc30e85c0a59b0f6496641678092059a925c3d92495512630d84e90bf615caa15d42b009a0bfaa23d19f259d0c262628309121117ce3de85f2a88b1ebc7ad5443a6560cd426d54418bea06fa611cc231bd950fe323810f2596129c3de8579287b143c9eb85310819308e0e480b318460ac29b6c25101b22a4a611d40d273e308c9b68dbaa87302f4a1c449590121252975c83125d550ee21785678c7a159aa1cc139035550de20791daa86b460c47f543384a22722a18c4ad231150be1dc9051285b054c9ff542b85fe4ff40fd54298d7e1e0299cc8db2671509e3da87bb0d3550961cb928ca84715142e2861b081e15aaa10c17302da00c218bc3d30c664ac418b81b2a68f23649a3541f80a2014c18250bd8c3642f2a0ec3e50c8e13dc26d85a30a19506e6f584ff1bbd50663f485c0a82f202c496476f8c460ee43b752c9a656191c46b92c8a82b47bc2cf81aaa82715142b9856f0b8a0882a03c2bd280d50461868584a81f1534301540d81660a9aa05d16728130e941f65407906e490aa02c5311435500e0eb81dd0601) (q (ReplayFast.packedGroup 6 0x11a4ab185610abe3dbc4f0900681ff550c36283fb11b617fc1ce85f90be2075c87386e901fe40fc3e1800281ff550c374840301fe40c47e4869f00c619bc23495630ac2157c7bc89e1207903fe36284030f861f1cab49013244203fc4ce8f49252200d48e3901f0ac2157c7bb89e12065471e23491c6aae72224aa2855f1fb94a3e01a8119013128be22a8063251d279646d88d70f7e0a0451744858da21a844f280ed0e223f547e987c3090a3f62ab8c4bf219955be46a88d701de221cab6c7f3124155ae27a8f64aad33efc7db8fbb24e63f1aab3c7dd1f9150a646d88d5285155961388f48aac73ffc7f690210dd2550aab0c8db11aa1f043e18f2d285309cca14555f88c24abaaaec5911109556e22a84611fc5556634f87c30e1d555e80e84551e4d5556aaa8f271ffe11247f65555aaaa3c6c2298fe2aaab111422f8f1eaaa355447f684592019554e7ea84511fa1554622e84631fcd553e447889b1fbd5536aa6844d08b23f8aaa6cffb088e3f9aaa5d54b088e11447f6554b9ffe11747f15549a3d240caaa3cfbf00e23feaaa2c891111e3f52aa1c8db11b2075c1fd86c50d35550635384b5080954fe80191e91ff554f680f91e9201954ee8008fef08923caaa9cc6a30d423fd28ecc51d0ea64762a9bc6a3088e497a0f2c2e903c954d63688712aa671b7c3eb872885531b441545513879a1824a89553187920fb41bb828caa5f1e54849552d879618b484e552b87661d548ec552991561cb2a93c3592819483e253920e80eb01d40955525861622ca254c4a909cd493e01c924eaa4709c4241534b84e24d2a90dc6dd2435548641e8a76aa3f0d5c6a85163a706458a53bc3cd0c5e29dca66551d92f64f9a700c62b1c021f62a8dc6130ad517be2fd85ef0ad54ad631592b4aa33186c2745517943621b49bf50b187461d5485855158c3206aa8bdc6130b8645ea86fd1550efe236c86f541ba8360fbaa89c3a925864adc5148a3322ee251ca88d3bf111a0faaa87ca8b277d54361d487550b765022a76c82b29d9542e1af9500a7ef4fdc4ee55098ca61324a3455078f6e190c28455058ba61c6c24c49c58ece2712a81c3592a03538421354ff8eee20cc2e054fd87b213faa33c3a328cd53ee31485b50c9d51e62e581c48d8f1b1c286421d80fa08729cbc3d7256d4cce1b39332a52719149cb52858fce4a128f3c06525253f0e45d8fc28d5f00e48f3404380861abaa19c10728650b1e1639478a7631ed49d84195845e0652193c071064d0b6e1d582da8e2b0ea438a4fbd8c663ef2891c07b2245476630491d8941f020c50753958772166c9ca8306a9af0e9ca6b5475831e51d2a7cc86d0b49156631585590c9d53de2c994029d470f341e483c71d4553d682d845920d553be1d988e296ef18243058b76a9af4a740cd42838c920a0c0e454d18bf2142aa5dc55f06054d7e07b935ea96b17e42ff850ea89f18f42d352358bea48d2a01c083087d4d3e378869a9f7315bc2b68839192f01542104be79bf216e46e846c7a5a210fa280d4b5198d13ee27d85a485071f7414183b70c8a14043248c971eb6513ca5d88b91186231c45694030fd21fcc28785fb17ce3ee428693e508e61b1c9a754bba89e140432487f329e91b1e41781f10d8d4d3e34d824f269d513e14180170c9253644915109a0b6534483542838fba0a0a7dcd3631f710a0e14194d7118e20c428086451eb653bc32493631f721fcc2874fb98bf617bc7dc857285071f7414194ef0c8a14043248f5b29ea4424a5d8512a213072c418815320a244242b8944f01fe19fc21f54f58c8a143ca5dc5fb2506072a141c5010c8a53bca5d944b106e18743b887e70fa6143c2fd828329e153be3228501002e192429c94ef1062174c9b194f129e71f7428754f18bf617bc2b754ef8a721914491944b106e18743e9850f0a1a17ec9b1856f08e615caa76c3bb0b8138067008aaca56b4ad432845598ab2289a504c64f1412161aa75c62b0fb1087627d8fa3043953a6257850aa9cf18ac1e683a52139539631583cd2139538e32994e189920fba280c7dd0a01537e31285c0a9bb174c25054db879a424aa00c5f90bfe1422280d29f02160414322818d0a0219240de94d71062072c1dc94010c3e41441ca8397283e466c990505187724142a6bc0170c921fa4a2589228a03192428081c895fb2bf466342658a92099297ec461226d3a960c692fc8a03042c0828645002e1924752920529ae14040e554d98ee6512a280c3b7037a042c082818d02a64b649ca850103ae469c18388bb11053a9629a85390fce512c4918831118e072c75292830772054c183840120a215c402a9394a9af043c15354d588021a5c346887d0b49533ea67913b08924512a69d4cf20b653462239060a99f11542309132a99b0ea49c354cb8d7e1e1aa64d41f247d52d62d98cca90e352d44388cdea98f211c42a8ed6a98b0f342ee54c3879a03aaa60d1c111c54b9602d92e4a97f19140e454bd877620942e052b78c564adaa5dc0170c92248aa5cc3111122392aa5bc62109c152b61dc939506060c040eb859aa67b188c2704fb9815a0c1257ec5b919a10afe41a8afc84cb0afc7dc41b18c5a09940d8532d87960fb2752c2f32959339e7528e032532339a681c6090c0e340a885c6b70ad541268248cd09dab147c76a50f3876e) (ReplayFast.packedGroup 6 0x11040568101038a19f4135902c8cfb0b2c17a867c84d70b2c2fe880904d60bcc33ed56f1fad0716091847501763fbc3628441011a3d1c01a95430dd240a493990270e66075c9a78fc503a217e41fe85f111b617fc1ce90e7205e1b2408082cb0ac2157c7ba902d0fee071440d8a6f14f224b48ff923c838b2354443867c824702ec220846708d2048c38181c50e121bec11b822f0e623f9c7f68fcf1f6e1fac45a88c111d64dfc50d8ff11fee3fd41408299061615dc3fb8ff310b61ccc50e8a7e8e630ff421188db0bfe0e742fc85f103ae016c24186c50202550c0568257269e439c16586e9096255a47da8fcd1f9206449c68fcb14a61fdc789470391aa221c33b870311222224ab99575202e19f481147038bf20ff40eb85f111b617fc1ce86c521ce221c46a9025203219f633087f3125119de44388d911ae3fb433795831fed19be443889111123f3caba8ff4838b0ff421188db0bfe0e741c685f90be223541cb81d7038a120c36281012a8602b412b934f21ce0b2c36486e9096219dc3379015204240fc2b0855f060640f43fb881b2456290c38787c10a661c0a337d5430d92075c362934f0846235433e870f2ab21f047c9866f2026407c7ec86610e07231c494467d815a12c4241825714862904527918513de19f4380c7330f861d8233ec67d0dff3e4c809467da4e655aa33bd5691f921ccc3e1946f2ab107167f38fed038a3fd433b8fb726fe286c18584f30aee16447f98ff70d96471c3fb896e8cef1b442798ff3238e29048c289ef2b1907161fe842311b617fc1ce85f9072617c41cb81d70d8623049a790e71ef20d147e78fb7062222e4725412381760ff421188db0bfe0e742fc85f111ae075c34e87030d3e1c049a790e72ad2048c7f38fed2a724a147f8412387260e5c080957905ea20c42af83451faa40941888e4a822702ec23a84411e563c6c2418101015a044c381869f0d421bfc3808f2d1e621dd44188e72822702ec78d95430dd23cbc2fc83fd03ae17c446d85ff073a1b148738f33088202b425881010596120c12b84751e56071433b867902263c8c23187c71e4e157c7988889103629cc52887610245044e0e2867901763c6caa186e91e5e17e41fe81d70be2236c2ff839d0d8a439c799934f1e2a11043648101059611d479588d7022629345298a4f2ac2461453a8a430cfa1c2c116881b1e2e0bd4798467d801e2a6c387884717a907160eb80bb1e361b149a78f1503a2550c3748f2f0bf20ff42f888db0bfe0e748738f330d920404165844100b611d479581c51e4649cc0898f2d14a6294439984ef12761fdc79881911e2e2244116831106c907160e895430d92040416584631e4e157c79888890fee206c537892d0e66048e7c98f2c8227550c3748f2f015a12c4241825708ea3cac9398f2d2ac24e3205dc1d711b2236c1fe80bb0d361ba436485f90be217fc1ce90e7269e044c22c845d08c21a8c1f9844125123c9c7918f151e663cbc27a8f09051201a40e895610fd63cb4399879f14b229849be87310fee0834798822d11823c5a05dc11308b21174230844101764a2479140bb8d861afc35183f307260e5c27a80bb00ba020c04280791e1a3c547938f2d1e623c2436884f31e5e1ccc14481231e6622d41a1955c824707443fb831d0cfa1cc410840bb8d86100c2f885fd28b619fc21f84f309ea1b0c35f86a308060ff42ff85f9072617c40eb80a71e4e3cb47988f091e5e53dc2c887c30d961ccc78681bf1e66019c3fb812309d202ec29d81c8824719fc27a843f29ee0e4c2fc81bf0d860ff40eb81230a7617c42fe81c5033a15ca091c8d511ae198c2a1812328f2247a091c3970bfa067406c90f681773c241f9839b0bfe3c1c05d8041097e02bc0188c6302462102089c47502263cac220928888eb075c35c94288227117c22d84030882404480e9229022611d47c588b5205e4dfc7e2831d07360e4c27984f520520a8c7b182891af511d645a8393072e0d3447592cb08e9044e45a902f118240b43fb86ad07e6100c04187fd0b264af452e86c909ea3f148148f6303a2018c1449209061608444cb899926fa4a04399902724ba3d1c0898972a41317c42fe92090ae548a6044844107360e4c1cb8fd72452558c04187fd0b2640bc52e86f1141e13d48148fc505463d8c1158311051238e2914cfd707260e5c7c591a31f8a0d0c1159228aabb236446b86ed2ab9468e9bf91a314355646030955eab1f13cc81e558d89ea3d62ac5cfd71f9e3dac3e48a68ab1300ec862534f91b623641fe934e8b2b16541a054bb8ac252ea1a0c8d911ae1bbc1a08884ab0f236446b86ef10f522d646c88d7116a560a61dc8d911ae30eaabac8d911aa55d2ac2cf2308c63c9aac1c6ed0b2221eaac0c895138555fe7fa88951fd955f62308fe6aaf713cc7f955798d3e1a84819901724e6401a460c8d911aa0bd446094a4aaef46cca9a557585ea5292094ca011ec601ec0968128aac71104206953aa8b7015c2b94a3f91b2235c43d887d0aee0c2c51f921aa853236c46c83fd28b54aa60298271247d471eaac8ff10fd71faca144f7991b617fc1ce85f90be23fdc7f183fd21cd28463328882864f01ec19349e19f8e000c80f806308d228424cec89125524882337d54308061f04a1480ff1f76400c031869f0f86401437390090cde))) (q (ReplayFast.packedGroup 6 0x101420387c51fe61b7c46489e51f6d10160eb8a1d00de1ae47f3858b08461014273c4bd14263cf224bc4230fae5002203c4071792139c73944078e461c645e6869a880b221c41e88db11b217e446a88d70bfa2f0c356869b0b4a172448f406f943a162c1fa80bb11b6236446a88d703ae101402284070d52157435c806f096a39547358bc3177e39b4866869b13c61b2438d86df0dc21c647348e670f8a1d1481f883f125901be2ae86b9080e1aa420280450272287405d82e726aa278c4f690bf12a64ddc791804d092e42cc4588f8700de40622aec405027217c42fe855d0d8615ca2aec4070d5210140228a1d0b160fd405d88db11b2235446b81d7117a157480884b51cd62f0c5df8e6d219a399c3a2869b13c61f143649185205224b490986e71f8a40bc42688b28abb22f42038a1d0b16157425a87c91ccd157636784070d5210140228a1d0b160fd405d88db11b2235446b81d7142615747a087c3097e480480a8e6b17862efc73689e323921d1434d8a43125a1b9ca9b883f203122f62038405008a287405d87c1117a284c2ae48bd8f82101c3548405008a28742c58423017623640eb9011096a39545e190cd093a279c0268a5103f6095c9c692d32051157635486cf0e22290c8e490c524023d02203c405143a162c05d88db11aa101c80986bf0efe1f043f090110d9e29a2203c40502720b9c2028139143a162c21180bb11b617fc46c85f90be217f40eb85730d86101c5e388bd0aba39542e98e688abb17e42ff84230a12075c2fc88d90bfe236c05d84230d862f1c45e88c10a1603ec2ae85d30ba229ea2aec39311ae0e5c2ae8e6f1cee20f442a83451c9529ee5de8e5925a629ea5e3c5c50b862ef472a8e590d36147472d87a70a1122f646086c30846236c2ff88d90bf20e4c46b83970aba20f445e8bc71ce2211c72383452426142245ec83d11b623641c988d7072e21144248bd71c9e0d1490994008d5b39b44228e628abb1b0c46d88d50aba09ce13987868abb235c813855d0005101e46a88d70d9e29a43e088b91241101650e858b017617c446b85fd117a0bf42b58fa9080a010425b8e55178639b420385d30b8a173c4f191c91cd2398c7329185148621147898f4b0d5a1b3c536852919c13d2e46d88d911aa075c35c869b0dc21c643bf80029e2702ec7a592090d5b235c817958710fe54947e244059f5222f417e85fd0be215ac50e858b084602ec8e386ad1e2612d472a8405093a47245218f4b03063d1a7a5c6cf0f92297a789cf1309220bcc35f956504dd3c4e17e8f4b238e02ec789925d1e763d1c44b86cf219643c2789cfd9204e225c3678f129e9740cc92e8f4a8d5b1a8c356902ca38f015c8e392098d7202ec46d88d911aa235c0eb84b51caa2f0c2e985cf0d36247e38c891e9f5322f417e8a1d0bfa17c42b5858b01763ea480992291e82060c9045229897e39542e985cf1105488635c88db11aa1f843bf5209943a162c21180bb11aa284c13886b9093a397c72a875d1c65060e1388182a4030104ab851ff8efe1f44a0051c78d72284c4e38f48a1e33cec7a58f47112e43c28bcc423280122f650e8f71238e162c05d85f10bfa15cc17386c3117a45e47ba51c7896a12dc7bb925d1e6922f645e88d71caa39a473685c51cc615744228f7ca2f3236c46a86cf14263cd453687c10f921dfc7bb50f78e464d0a789d0cb21e138ee4648fda98c7235446b87f3123d1f7e3ef88c897ab1bbc1158fc49503231c4414a7f91b2235c377833310f929e62f885fd0ae5294e426937c943b1fcc46a88d71333199c4924973868a08ac85b496f9f8a20f41c983971fae0d1411583111c91232646d88d705324fc2248c0570921198644486612045216e7ec82371e591fae3f58f2c90831984398c5fd0be215aa331c22b2441198617e82e68ac3398472d87951c75139e38d869a8177110405d93030cc6139c05695550cc21584398844f08923f9a398cf2308863c6a330d3030882139c05680bb0cc6555478f8fe308b63fec2b0c66111aa235c2b0458b8bfe17c4271925d09c1139e398866300ae1ae40fd827109cd158646187ed123d139e98180bb0ac25554331844109ce230c39645618e62198c02b942d072e162c17e9243260602ec2b092010fc71f8c78f8ffb08ca3ffa398c66308821cc4396934b09cd1f8e3f18f2308963c9a3f1c44f08a64032273c5ff0be2139c24184e30fc613a2398c663260602ec2f885fd0e62040454095548e630e342f883970bfa20c42b788c90605139e2ff85f10eea1fc427346638e624c0c05d84412a763cac8008483020202b4229844f25ea555c808866303951cc605d93030ffa110405687030e62210478f84510cc63c9a420c45508d2198c7ff47fdaab63c7c2238f1a8e6302ec98187fd1e3e111c3988f1a8ffb02ec23084551fc61cc624192f702011c0e8bc8f2308aa3fea37dc26b015919f68008fef088640420e2c46308964002091cfff203a1134a9e41138226048c7ff84432019048e22b84451ff5044e7f18fe708963fb205dc44101764a2408940bb817611d41fe844111b617fc1ce85f90be2075c0918fef0d8a0404056934f21ce3f148178f9304d6409c0e286a70cfa40b2135c5ff0be23e4ca9184e6838b048c23a80bb1fde17e41fe81d70be2236c2ff839d0d8a439c817934f1f8a) (q (ReplayFast.packedGroup 6 0x46ccac0406bab223e32003c58b000e09cc809400780d63f9c0208ffb08ea404435180bb0152405c03782e7000e3f4c0208ffb08ea4044054901700de01ac7f386a30176236c46b86e90b2202bc3e087bf04e20a647a08fbf2aee4802057c06b00823fec23a9011000e3f4c2c880a9202e01bc7f386a3017602bc38b400780823fec23a90110152405c0378fe7017607cc7df937f010a0ccc80c8007144a4052003c6cd0fee1a8c1f9873313be290c8e4937d000e4d520f9c0411ff611d480880a9202e01bc0358fe703f207cc15042e7a02a02bc4ef42a188ea404435180bb054202be52191c9240202ba150d535045e02c479141f988ea404436881d10d460fcc1fe80bb11b617fc46c839d0bf217c40eb90e709221a6c80c8f710dd21fdc7cd916b202902a60208ffb08ea40441fe8fe70176236c2ff88d9073a17e42f881d70d860bf49a790e70d363dc436486e9202a1f0c054818391820b9a054d0191f7e1a8c1c983971fa60d1411683111122267472283151e461204806406b9fce01047fd847520221a8c2c580bb071a23541cb81d700d63d0424b9013097e48048e48a430152405c36182fd09ce07e4150934f1cd638d4a158fbf0eaa492479140a99fce1a8c90091c9148612fc1f9880900de02a47e989df202a1ba41b2859103061cc22c8c237045a3c8c7a78fbe86cb23547358ee306ca08dc2408f22892f236c46a94ca815301bc7f388d5097e02a477d88c706cb202439840a99fce1a8c90091c91486277c80a84bf101217c42fe80a9118e15aa054ce950eaa1f7477c406b80823fec23a90111fce162c05d925d00a649b480981fb05961b0c80b806f00d60bcc7b88f9b127202a44f487f714ea406433588af0ea61d5474a406b80823fec23a901100a607ec36190170cfe49748098fe70d460fcc2c580bb11aa01ac3988d5d0307236446b818320321644456887a83073ff43fb86cd1482060c71a8bad04df1d2449641838e961d745df892c81531a8c7cd8939239219c487a406f9112225c44a90191fa622d48064041943a162c05480411e82108c2ff85f9116101ae7e9823703063c8a020ca1d0b1601bc03580a906ca40442118497202e09cc02090130d4602ec2ff85f9240247245218a7904de0bcc7e9822d112e3efc4ef86ad2029010612b806b143a02a41b290110d4602ec8098041202a1ccc3e182711e8212fc06ad1c5240101060548a1d008202be1388f40808302a450e901304ae01ac1b290110d4601bc21180bb0bfe17e41c98041097e48044f386ad12ae3efc1178f23009a46c47b080af01aa064c28181bf0385125e35180bb0bfe17e436182731426404c7a084bf2402279c52884e704ae1c0480a86ad1f7e08bc116849689cf1b0c0fd81f9009a3f4c11b8f22892f3c8c84b8fd286cb28742119401143a108c3eb88db0dbe17fc2fc88d709dd02a650e842311b617fc2fc88d709ce02a436f87db09dd02a6273806b015212d425b87dd143a162c21185ff0bf2125c4588f488153139c0358a1d0b16213c1b28497204e1aa405d88c91f8a02a495487d31e8d0d964278a1d0b16108c05d88b31dbe127402689eb06c922f646389209167139c42788c9143a162c24b806f084617fc2fc87c91f8e08bc79691b10a1522c60298271247e142a427c7dd09cd1f4e8ef92008d7f28742c58272892f236c46a948480d728742c5842311b623540358fef0d72125c8ff8ff0892f01ac7f78a1d1fce108c46d85ff0bf2235c24b87c10f8a3fcc2aec6df09df1efc14f850a892f125c273c423143a500224bc06b1fde1ae450e8fe70b16236c46c81d70dbe1a6c24b8f3d097a1f6c633449780d64d2c7f74365943a02a621185ff29a101ae50e8fe700de162c05d86cf01523d6403589f3134225b452482731fe21f2484c88870cde3fdc2028f3d14261b0c7fa88971f9e0d9453f8f1b045e3eda202c4bd022a14ba139c8db11aa1afc13943658176495484b8ff12132221c508957e815301bc50e842323623c6c1178fb701f65002037ca1d0b1602ec0378fe701523db417e83651fde1b3ca9c84051e7a49747f887c90e22290485f806b255a3d62035c06b26a5101603783651fde02a47b68057143a3f9c2c58423138e3fc425e87c91cce1f74a00436580de28742c588db11aa1ae42028ff1092e1dfa054ca1d00de162c46d88d501523fc435f877f0fa645e2054ca1d00de3f9c2c580bb11aa02a472f8e550eba12f471982711e7902a603784051fde1a7c36780bb143a3f9c3e487111482461421188d911ae126424e84e70cfe1b0c2ae8ff701523edc51f88b30b9a28c2054cff51fde1a7c3e48711148e13bc09c80a92622562c185889705ae0d922aec06f080a3fbc34f86cf017628747f387c90e2229042c584230bfe17e446a88d70aba45e47db86ad81f6142a273c405143a108c24e806f1fde1a7c36780bb1fce1f243888a410b16235446b84e71fee45e42ae8f4f1f6d157685f918507ea0744459921b109e21544968e790e9239b2273c06f080a3fbc34f8a1d1fce236c46c81d709ce1a6c37786e71f6e03b47f944e7943a01bc7f3858b09ce2f0a202c06f143a162c05d88db11b223540eb86b90aba125c2028ff70dc21a6c5e88bc30ea62f222aec42311b623645de869b080f1b7ca0044058d7228740378fe70176236c46c81d7092e) (ReplayFast.packedGroup 6 0x3cb47a480b11fb203bc8188a4b10b608ac81386e51f8d03be7ec8f2d07260e5c36f86eb0dce409ca6e8fc7068a000c11b94b88163011400395231f263d2408c80350a2a1becaa186c9017606142459027016240c43758fc7045e46da058c0071f260114a9189f51e9101ae3328a80808b14540039543008a11d4203404580d6011400385150df6550c080805b07360e4c46a88d70162173c0c284a112420abc7af914b065a1b9c03982a2816301ac46a88d7124901ae00381012a46145482886fb00d6173c0e5406b800e011428a86fb00b612841968515000e1bec02284a1030a0404a91905100b601ac058891d039502c62fc839311ae0e5c2fe85030686169c43f406b800e0114aa186c507f623640eb92d30de50116003851504d6548c37d804502021b141fd88db0bfe0e742fc85f103ae4d3c873847308ee3c5479381851e0e3cac78b8f5f097a553c1168e68808b14540039543011202c402286fb0e3207da022c0b10112145400381010596550c37d8185008a1f1407784a10dd201aa077c6df0dc21b9481f90211fb63f2444980ee808b02c40038515030a1bec02295430d8a0fec0eb81f908ea1b7c02041f98112236c2ff839d0bf217c4250934f21ce25bc81740458162022428a80072a861bd402281f7886212820c2c0070d8a016c2f885fd2499060e248856e816301342e780070202548c82881ca80d71f243e29028809b1454022c6fb000d010628a9400800f001c28a8041008a23ac0428404808b01340208475008a001c05d806b1fde00ec35484b5219a279c4b680b111aa235c296852f0c921f0449240b1808211d402280070a2a162c08b81191ec64aa47a3406b809a011400385150b1602ec46d88d70f921a7c0358fb70da208bc031924903f229041409185153602c425e8f3d14264aa433f8f5913de3fcc3ee87be81630c2c0208475008a022400385150b1602ec46b8e551cda128c2d8955d0cee3fdc73488550b9a398a035c007009a1f240208045017656248e48a43249201ac11b8fb503063f2c058909905d622247e088b51f9902c63668fcd116a1cc2035c0bb008a013400387c92b1247245219249096a14542c58e6714be1b2cab3404d808211d41fe8045000e14542c580bb11b623640eb804d0d7e3fc4813803b096e3d24029806b20621ba434d86c3206602c47e386d1045e018c95482711eca07dc08b809912964a448e48a491f363e947bb82f31fb102c635f804100d607ec818406b8d7e001c020806b1f8e23ac3c5851506c901ae35f8007009a3fc425b8f49008211d48138045007614542c580bb045e08f49548f64809b001c28a858b0902010423a80070a2a162c0588045007602240208475000e145402684a30b16235c35190af13c627b48e4918512a6290c0c28e6d0d7e1a8c0c28041008a02ec0358fc70da2018ca9a8a9b0616211caae800280d71a8c0c28041008a02ec0eb934f0d8640cc7fe80030b2a01aa0c2c041008a001c28a858b017608dc11782731fb23f1c0c188b5010a2894819800320621b3444487c70e1901360208475008a001c28a858b017617fc72a8273204e08bc7e388eb0de2021451282970d8d010600385150b1601040268273200501360208fe3009a400435180070a2a0114044849d07e6162c05d85ff0bf2235425a95891dc6312472a89e3239208dc1178a431fa23eec0c186ad200e401439986cb282e277a026c04500823f8c01d8089000e14542c580bb11b623640eb86b9030a400c35484b5219a279c528826904ae0b9c80286df009a1a6c3e08c4d21ba230c24d42e78f8a4e32134c0411fc6001c0c29003096a011401d80bb0d5243344f191850d720fcc46d88d903ae09a48d4801f0d361b8437282e720123eec803866305ea3f42026c8db11b201320c2c0070a2a162c9104045808a010423a8f1f030a095c7f186b9000e14542c580bb11b617fc2fc88d703ae09cc50990031e7e1aa425a920113ce294418a87c10f8a1574802431591b623649c69005009b1b7c3ed8c670d35011602080451e3e013405080070a2a17fc2fc927a808b001c28a858b008a0c541398f2c862b0c54420448184e63fc2058c273204d0116022804d016110165128365852e52d2175d541112a47245219098808b01141fe80070176236c46c81d71e563cbc78d869f0dd212d434d86c31e62035417590c721310bae79586d11e2a07ee0428a2481ab222444a88971e663c9c45a8f16808b001c05d87330f8a01147958f1b0d3e1b2c25a80d51e0e29b451e89e313ce4724528896d14861d7c84c81fb1e120bac78a829711d50bae78d83f303a208b44968f171016060c79841fb8f8a101206ac0070f1614542c592a92969011694480450d861204398404581aa01340fd8271009a07ec12b869f000e010405d81d7008a3de479e866f097a277c1758700808b01340fd82570bf20ff40eb85f111b617fc1ce90e70d961a7c03c8007017612d43808a55149e47cc5218a3d218a42647a68045111e19848fa8f3481ab013400387c50e6602ec7f786a9096a0d940fd8a1304ae03547a343658d861cc418ac48125110b9e36486df0dc21b9480290091f761ccc3fb81d112590a867e88393072e1b84372900912e63eea003ca1d000d07e61178063055107ce44a889b1fb9060e17e8182815f22bc61d40a9a58a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1794315814506060bc49f5430395d2244457741458ca2189c1818c6c81df186c07781450b620c56514865284d3074c0ea892e84572aec4bd93eb16650616308858d2471026659580990b9e0612077c3fb0802476c0fd827281332d0c0778b2b04562ccc13486530b6214c404c426984562ccc59583fb145225ec8bb918d247202f43a1931a845709a41158a2905cf25ec8bb918d097e48e2115c0ef1656184432986510b62189c31686290c560c54173832707fa0ffc29c822a85cf0b9c6484327969646b455d43158c5618a431383fd08020c9c29c83150b4a219465691ad15dd0c9e1fe8027003e0fec18cc0a109350c5664091ad15b90c0e1fe84010ca619442d886290c56316c90b8c7685e3032c18c42738c362072134c0ef2112199c1fd8fe71fca0bca077cb2b04d203bc2e78b4281df09a42d8861101de09ac514827281df03bc28a83fb12f645dc17542738b8a09ca077ca2901de09a42d885150c220ff45998b430c9e18b43158afb16c60bc43d58b4b0a522aea139c2730c9d03be28a80ef166509a60c2826885eb0f341f5426984d22d0a077c61501dd0bce32d865f23350bae8c69239017a1d0c2728b3285cf45641fe94d502ee2eaa139c62b0c52189c28a83fd07fe324428487ab190214a456e4271966614745a5426f96a616d459d426b876a25ec8bb8993231909a628a80991666147c55d422b8f5614220c2c3fb0802184c0c2856d03f7202409c828a830b0fec200951a828b0fec200897b22ee4f9c2bd8139101215ca077c3ff07f643a42718743017702f4951409987fe0fec200861b0ad6411427188090e8602f445f409787fa0fec23284532261016e51e845921b5013602f811708ce0262020c061008101163528710808300e48e6403d87661d5430488e4801713542b285550fce23a486f86570a85001e37689d2800b013402081851fa6011480680072a8602ec002901108ea1b84372800a800b013402081851fa6011480680072a8602ec00290150dd21bac373800b9ff6551c2769018800b010402680ef05fa3dc40fd800702020b2c241825700b602eca918f931e82404c01e869f0f86277c5218a49149e480c948938d000a0514065800b024a025c7c385031e4503be026804103f6011480680072a86040416580bb202e1a8407790150456277c37f422b8082013405d80072a8604041658045201a07ec80b86a1071a06141cb83030dea3f4c3648a43148248ac85f881b0fee406437686ef1ff63efcaa38675045a050490d8f87061615dc94584a10df50616022818481df1ba437586e71ff6551c077901883f70114020804d201a001caa1810104563f4c17a9017112a222c0fd422b9126226c0fdd0190dc24042094c0b319c502c643485a4809b199c0268007020220c4631404d800e011402686c5092217c42fe856e809b0114003954302020b2c02d80bb009a1224243847101623c5c7eb8fd51fba3f4444a86a100ca03bc7ef86e70dde3f6c7da822f145e1212058c007009a103c238848709120e3408083970606053492180452a861b2405d80b10dce1bbc094818303f63cc47938f1f1e5e3c543508675045a280478683271e11060e44b818283f708dc46a88d71aa6356c6af8d0f1aba21ac43483b51a9a35543f9833f23563562094c0072a861bbc373838d02020e5c18180450d9202ec816901d1e5640048148fc5113219d41158d5b1f1621ac4348128830707cc81140b1800e01342388487020201147af80b10bf217f42d2902d203a400481788990afa378a058c045000e040402684871ebe103c238848903f202c411b8d5a816317e402285fd0b4a001caa186c902020b2c46a87eb1e623ccc7938f1f0d3e1fdc1fa857d10363bd46418eff04de29ba026c00702020114aa180bb11aa235c93180ab016201340c181fb1ebe55b20fdc0ab017609a43f981fa84d308dc6a841fb800e550c37786e701763c543f58f2f045a1f0c72d41838156013478b8fd903063d7c37386ef0fe63f6c7da87c3045e396a0c1c8d511ae55b2058c00724c602ac02295430d9202ec23a86df0dc21b940588f171fa23f647ea8fdb1fbe3ed41fa8733115207444f88fdd0d4e1fdc9be40b1872e0e4c37086e5068a060c0588d50830717e42fe85a51e2a3ccc78f8f27062215f476640b18dca1b84150822b00ca3f042768fcc809b40b47eb901d1e5622646e68d5117aa3d7a022c00702020e341cb806b29750106003805b0bfe17e428a80b10082123491780a68083001caa180410dda145437394008083060c02686f5000e550c08080bb0bf217f47af8041008a07e47378e5d086a16920fcd5452a9e4092022c0070162145402286fb08ee50020fbc3b5233a48e2022c183009a011400395430dd63e4c7e3822d1fb1010602280072a8607e402086e91f2607da020c041008a001c7c9903083f3001c0228f93203d060e05880070d8a17c42fe90970305010602080b1000e11dc94440418f1601020fbd0030afa000a07fd005207e15f481040ef8fee4c14916881a809b02c40228007009a123c7c990268163001c058804501de3e4c80140ef81de145400386fb08e60612077c0b1008a145400386c507f6236c2ff839d0bf217c40eb86fb1f26400c7968fd908ea4d3c8738473204e278411b80fe8163011428a80072a86108c37d95231f26) (q (ReplayFast.packedGroup 6 0x55441948661ab0a119c234900c865301e4194465d8cba1f74464465d86ca500232cc0051f5e08d47974657aa9a19f232ac70320223cac227900086cb0d9447546279f8a3eec2268fbe8bd73efc2318fc080df01bc80b45ab918a4d92047c08f249d163e2c7834c8ac30a042ff85f911ae15843f885088b2b1b049a74591a392461a2c5c2d51c8515961c98397107a0d1485b45438a66129c31b87bd211a17cc953850910ea21dc086843e8a5f0f2c1d3860b0a5b4e0c0cd44d18a8a170c2b544bd835615b42b780550d82134421044b78f564b22245c2fb22e64cfa244c529213912063c286bd09c511e646a88d7117911260f082608803353c6ad835f1a950ff61ae83ee85e716d495b427386c60fba137c3a30f1109ae1d39526845721143ec401f803e159457a826b0b62122413585b10456054c200422b84de2024115426f84d61a1434b826f107614bc17986270c8218fc592826b0b620ff45b18b1515f60e8c8af827313a908ae592826b0b6211241158b6316b61824a61426b964a15941358af488eb14a4a71426b896e09aca898b5b05e6191494f42718c820722135cb25096e2aec5a983cd04d62c1ca04840713ba269c32985150a52149413889170a8611d2138cca9097a3152135cb53079a18ac2b2826b08f223545878271144e28cc8b689470fb20fb41d18af503160bcc58a863d02d62cec42a8b1c84e3194c29282710a862daa138c515122e122c138447996b6101e1e6862b07f71824240426b879a18ac296826b07f615642ee87950746245c60943fb8c0e0efc315909b0a861d0c3b9877d08ea4b04633426b879a18ac2c58609080e2ddc245826b01c60fec28a8ca90e8611e2296c5650a5a162c20392f516ed162e1e6862b0bba0ea45ad452d8c56245c415809104e2194c513917122da4cfc3c18b710a5a2e722b2c64921111576294865284e745c48b6865504e61f622a1c5d304550bd61d382f48a5f2c945a9835f162914b632282f28a0718ac3c144ed8a52139e1eb952e805b18ac01644d5927e239225fc44d08ce415a00fcb430cca007a25ec5d321ed12de2248b62892f0f4c84943ff879650221fdc3ff07f65462248c3c907d9123e3a987ca891b1ff4a9d448b87fe0fec31180e309c5122630f881c890f0f2ca35448587522692240c3a90bb911ee30583a72a5911de456932a88eb11d4571852518a511d6294852315a511ce22a905888e3267c5164449a962062c46b8643248910d61af8811107a543a211c4c907d5101e304860718e108261ea820884d70ffc1fd877504d510168c5915e86330f3418c440187f61004a50432d878206aa193c2bd07be453218cc3a328ca51a2181c3a90da90bce46a818b0c4a466a175d19f03310b9e1e692b684e7056441e85aa84d7188c07184e8828b147c84e409987be4cca016c51f0ca1009e848864a803f007c0a287f1003e05143eb8098803f0ff4013801f07f600b429b8318812f062c0e1402d8c6e051404b868d0d0a0ff41ff8725122624644558667005a315c6188c5505d6142c0e083a9189e03c45c6862f22e905161fe83fb028a14dc24c4145812e2caa016cc55005a2daa089c6350b4d025e00f8441004e028c220868d0d0a0ff41fd809702262d34a67845308d2117c89a4113812e044c3f6814507fa0fec173844508a24172115c82905e5025e04b822a828b0ff41fd91088227110434683fd07f6044c0a294d308f641aa0a2c3fd02261a342208145088a117423d90628227051408986930d1a1a141fe869704d60c0c22285b3192609cc1798c610efe32743a99064860709cc220822b0226150a179c3fb08025272135c6850d1a110418183fb07fa534c83587250d261004139856b0bd618743bf906d05e609aa181c1450d261a141fe83fb0802111418182730ad618743bf826b20c90c0e342868d08820ff40a2844508ba418c39283fb080215ac2f582f391561692175c3fd08024652135cc5b19021d4c645414588821a1434683fb20b60ff482b84510e524172089c3fb07fa5554089809704d611142298f1902890b9e82b845d20c509ae089809707f60ff4aaa826b1e3a0512135c113012e0fec1fe955523f20512089c3fb07fa5554089822b028b0ffc200814484570ff41fd822b20b64184221906684570ff41fd822b089e116c899422b87fa0fec89b8449227d044e1fe83fb23f23c9204cc637240900b604c802d0cca0ff41fd811305e6199c7f0411387fa0fec3338112828b1974077c6590c05025e04b83fd07f60512053c46127b500b604c8441004e007c053802d01320ff41fd822b01de05160a29057089641620a2c457088a417a077c4410d1a1a141fe83fb01de419c82c905f088e0512077c4410d1a1a141fe826b0886116483080ef20c509ae220868d0d0a0ff41fd905b20ae1134077905c845700b404c84410d1a1a141fe83fb168608ac51480970ca6116c2278467226603bc89a409788be025a115c3fb12f645dc175809908821a3434283fd07f609ac17380972262115489b8145964e03be461872a805b2d0c28a80ef003e064c01680e7013211042a18515045605145998099076a184417392991452194c32885b90c560c0a0a2c515013218441fe897b130228a45508653247211742dc8445028a12fc3f6907e8457145404c8611045628a432986510b72) (ReplayFast.packedGroup 6 0x1a4020894b129247244c690bf007e0e24808902d00d64d3c34d90010d924872035c0051f561b0435d8fef20a6409a034cf2b009a235446b806f00d63fbc22d806880d707649a78fd71f1601840028fab007208c41c983970d8240b41c489912522025450e901108ca045c80e8f63252e0a5c93f404d83b200147d58f2b00723f5c11881cf071a0e5c026840d14364d3c2c9902f0d3a4074449806b08be11947f790110d821af43ef8301205a232c813902905aa0e243fb8c150da61ccc49e406ba05e3f5c80e8893000a3eac1c6839700d63fbc3608301205a232c16a8ebe80d71a740028fab0462440c0528f75205a1aec813819f00d501367eb806f00da0132037c8d511ae00fc32a406d800a3eac7eb838d072e01b42b48301205a0b546c9406d800a3eac7eb838d072e0bfc8fe8f74809b3cac8008065000a3eac1188fef091a1ac49038f75009a01ae09f8f46809b00147d5823111aa235c0268069807e4042026c74123a64a3a022cf4f06c900fe3f98998806717fc2fc85f10bfa3d0c22e8f3c8013287400288d700d60024352869f0aa63f0c7d64009807e19742d5808f001201ac037806d008a018c1858005009a01a45218a411492263485f9291015e00cc7d940af800a235c45780af10fe15dc90d8f9d00720cf2034c6d111aa235c034404d80d619742d5808f001200fc037806d008a1b4446a88d7009a290c034c71100d254d2026c0ed01aa01ac32e85ab011e002401f806f00da011436881d1131a01349be40ed80122ca206ac65d001201ac01f806f00da235c4268e60809b19742d5808f001201ac01f806f00da011446b8e610da2001446688470e26290452491852522288c3cb8247202a3ebc782803903d6272c02683ab03290116185806f000a235446b8f951f7e3f240e786a500721f1c07686cb008a003c0328a43148a3eec4c6896d015e272c7e6825701aa4df43998fc70fd21e1449284b10c9214aa06ac8d70fee210c4268fcb11763bc2037c005045e08d47ca406d807e01ac00485ab0cba023c00288d511ae01b47d78fc90d4a1b4403181411536221c8c2892114821f04022406d807e01ac004800511aa235c365806f00c6035454d806d230a00447d98a410f8e22bc92489210fd23eb2037c06b0d9600fc004865d000a3e547df80390f8e01145249291009a03b40308f810cba3d5c7df803f00120d3c0db806f039103b60028f9500721b2c3e38045148626344e582570d4a07ac1658a49252204c479c895b261a3da206ac6cb000a235c0318a9b230a29047fe806d00223ec43e38fc324923eb2036c6cb1536461452088d511ae1a94022814100d31f044438920807f007c055806b001216ac32e808f069e00144668f231e2a3cbc7888f0303a21b443e386a5045201140768a4314823c7c8e4898d230a295c0348f0900fe00fc05e80b501aa003c000806d03d6272c78683ab04ae103479980fd04160a1408c828124820ab40bb87e9087e3cb434790532246015478d4119919a235c7688ecb11f21e5c1f4937d13aa1fe419740fd8756003c0e8820506360ad407e8a530f3903f639b873301f903560028f1104521b440228a43131a00fc03f8a41230a1a941548a9b05020c2c05792411e664aac0db8f0c807f001478888db0bfe17c446a8f07007e07a44e58f2d04ae1fa4240878080d30a2403482a880d716ac03580ab1e5501ae03585ab11ae0024808865d011e40a40028fab1f8a089c01c823d11aa0d3c037892480d716ac808865d011e40a40028fab1f8a089c0048039047a0d3c035888300df235446b8e511cbe398466f94cd283604644eb8e2112f607048c68dfe80d716ac32e808f20521fa48138733000a3eac35587c120223f141138009007208f436b81cf069e235c45d88af123a40b481787f71b9239445dd8e6119be21c4a0d892d0a3e3884526938d2526095c15340098b5600240359011203a198c0e2400980120b3c055806f0abe035423384591e350356abe8f2280df1c0c06a846700dd035606a8f30801319742d580091f7e189c2f5846708b222d44638f151f6e157c1064009800a235446b86d100120044352822908f224843e0870f148629044c6918501563c8c0318039153607ac185920c8013002423cc8c7059d00262d582cf001222d4055865480130b3c22c8467089a00247fb8f332012157c23c42cf81561982004c8d711aa24843f4845908ce0d3c00285ff0be20024404855f09c23fc47cc82291ca639dc73a8e69079a12e418140098b56197446b88d512421fa4047834f0aa608340048f30841b0e4c1cb847906e2163c32b40098fee1b440e88005119a235446b8f2f1e223c0c79682290e6655645218a41131a4df48c28009001e32cc6218caf139607ac10688f907520fa4167866ba916275a23cc005071a0e5c03c812b2429023e46a88d70fba248423c8887117622bc055808f053e0aba2a9c0050d4a1a847d8408f8bfe17e4285800511b6235c37487bf0502198c047866b1e663c447848f150d9a1a9403482290aa519ae33586a5007208d43388a410cde46145118fbe8ce354d438986cd1f9919be5208a49230a4a44511804d1ead19ae0028f951f623ecc1178a2323723ff2047c0051f5640447e2902f1ec61b6c0348f2b044e045c04746638cc6404480e845708ca3fbc1948f2a8cc7))) (q (ReplayFast.packedGroup 6 0x40244528a1480ef08cc44d80658d4a016e92f85911485011600285ff0bf217c42fe8f971f322a4444d86cf143a004402d80451e21016e11b91e6808b1a8c00281671e9e3cdc7d787c700b500ee019806b009a002400280451f3200147cb889b143615dc0ec934f0d3a01dc78882370076019438b8a43148e29248e491f1252243342df955f013a017c28f91a51ea5019600287c111923ebc36587c301523eb435d8fb0808b01ac0ec934f0066013400488d511ae01dc02280650f82232407e8ff30f8e00fc7f340fd8466226c34e8047014a03f493b8991131a4a4452189c323ee1b2c797903f2b2210347c740fd8f821a7446a825701fa1aec3c2903d09621b2c8da927481fb17fc2f888d501fa13d4270812320621f1c80941238eaa273a07ec5ff0bf2235446b803f0a1d01966e587f30fba0d92022c69d1f9e3c5c0238235008a01943f487f30fba3f647e98fdb096a1b2c90f4065808e011434e88d51dda23247ed86cb0152297c90f8fdd14861aec4c68fd90eba49da022c7c111923f6c36587c301523f6435d8fdc806701ac02680332a960114234845d00ee3c6a022d54b1fda118401cc0771e4d00ce004804d00d603f40198809023200140ec80451f4e08cc032934f0d7a407c03b80051f4e08cc3308f2709e600e481083890d96430caac40658dea3ffc3679557089a048c8068065131a290caac87df204101967ff86f52aae00147d385ff0bf217c42fe81e902ce3d0a022c0fd0066202408c800508d2114423180451f3a3c7c7fd823323d2400c3ef90050d965564521898d03d2059c79f404588d2019409880450cc104c604284f30aea3cba032c1d9269e1af4042846900ca15d479640658d9611a407e8033101204640028397071a0c0435088d500ee1984788823305aa5564521898d03d2079c783825709ae1fcc03240fd9faa554c09f845d00f215d47e7403383b200cc7ea95531fba11749a786c11f9d00ce09880fd03b200cc228846308ba060c0a08195033e4d3ca9f954a833f1b0435d8ff0832b405caa48ff483071174231845103b2060c9a781950d82563c80b4195aaf655420c1c01f11b62364aa59007200a1b0490941418066226c22880050d960504aa590071f3a15a41198f6f2ab2430c4034141826203f403bc8d511ae00fc0224033826203f40ec80051f4e408c11981412aa2552c378934f09e61aec810901f0d961f0c399807714b226340f48167006501de03b879f0502087a0a0c01f000a3e9c11986a503b21bd446d88d90d8215a49a792130d363dcc09190210d921bbc40387c303f251da098c1d908d2115423090231ffe16547f640fd83b23c9c798845108ba3c7c2ca8f1a80d70134004800507360e741c6839701a602ac07e8661026204fc03581831e223c9c798845d1e361b042b4800b011a0bfc7858f2d1e0e09fc0a04183800a0e6c2ff839d071a17e42f883970bfa11a42308fa720463fb436085690016023417f8f73203e09fc7a1814185a6096c718413f9faa11a478b41319e2a11a47e0406b800a0e5c1c688090602034c1c9806b1e223c9c16a8451011e3c7c20683431e1a0c3c720406b800a0e5c1c688090602034c23484551f4e3ffc01c80af071201ac4c5840d230a41d47c44119830607cc7ea40ffa52a1c4a07ec009009a03b66a880d3800a03b40698f9681db0014119822d1f2903564a3947a81a708cc1148fb4815f3f5416a9022812b401c16a8fd0809b02ac026406b872e0e4c1a28fd51f8201ac812406580ca025474187531d0902563ae87551d8101967628e870eae3b1a026c04d0fde0024002838d0be20e5c2fe80651e2e3c447cf872d2a5222dc1808f3105aa023c372910b0e51023e79980051e223c5c1c983971e2a0d14035c2252379019602680090fde3e7c3969529116e01ac28a809500ca1f8c232845b06de3fb2032c72d110e17c42fe80af011e0192057c005072e0e341808fd5204608c42c540658bfa17e42d28005072e0e3418080650462390c72b82d5208215f480340659fbe01947e84095800a1cb444385ff0bf217c42fe8fa71f66119404a8a9100cb019440b40958be217f4047c36f0ad501ae00288d511ae01ac037c03f002101ae3f795291f3e00e403586b706de54cc39486e5011e01bc11882271f69023e46a88d7007e1f8a037c39707261b941a285fd0bf2169446b8e610542395c722885501fe40947ef8fcd0ac2281a036c03f1fa501ae3f7872d116e3e7c3984069916e4c92031c00500c63e5c7d882d71ecd018e7bd82d505b23daa030c0051f660b4c7be404d803e00147d580091fae236c1cd88d90726235c1cb80ab1e5608c401c804d1f8a018c030806f00d240bc1a28311013e2ed47278997131a0e24816806b0d361ba4814806d20221fcc4b787951c7213d4151406d88ca116c80e855f1fdd01ae46a8e4d000a3eac01c869d0d821aec85a8fef204e116c3aa90110fe63922034cfc5000a3eac01c8fd7046223641c988d7072e10343768f8b06860c3c43e8887114a034c8164061801202ac0268fc5000a3f5c7d58f2b04620e4c1cb8565205e01842068f8b068628ea030c0091fae02ac0268fc5000a3eac79582310aca40bc46b88d5007e236c2ff85f911ae50043ee86e709dd013600f80051f563cac01c8fd70462236c46c88d511ae07640268f8b00c2) (q (ReplayFast.packedGroup 6 0x22150c4ff22ce0bd2142c62d26bd096e064826721a5091e1d485bb07d908de31094ff11aa0634322920f0a8e129c2879265046e07a42aa85c0847b0f043128151206908de253850f24ca07a48224233885e513a117c24b01ae041c4e4422d894e50f2113c3a705d60bd2112c97b22ee463a10fc1392a39083623884c0841725ec8bb93e72332238a102c81106be543a0fcc7b70f6200220f9ca3724e1014605a8051003107b670d8eb683d71b7c54141e98e721ba400441e787524cb20e7c1b5002b4f9c00a918c838b18cc0b3419f92f22a540c141958826037c2714183a31a48e405e874313a1059e1ec917122da492c47f80f1003f1e2c9534019803e00620a0c01f295904fe00f93948263007c879412b803e52f2091c01f2641046600f933a81fb007c2cd40ed803e52aa069c01f103d02be00f94828153007ca1040a5803e51f2051c01f284d027e00f87b2813b007c9694095803e4cc2047c01f2325023600f92d680fb007c4be4077803e4c2a03ac01f21f901b600f936080d7007c9db4065803e0bda031c01f0c01018600f885c80bb007c3b2405b803e4b9a026c01f0f49010e00f88608083007c88a403f803e1d8a01dc01f104900c600f91dc8043007c913400b803e428a004c01f0d35001e00f803080071f943fa40018002000c4568a108007010401d8009009a001c00088d511ae00fc37a838d0be2000c3138fbf00fe119c0108f148007284445c8553110e034c00288d511ae1b4400587c10fd21c3c5218a41131a461402180031f6640640f484671e9a11f47994043872e0e4c1a280d3000a4aac02d8f971fba3e0c021807b036e478c7b5405b91ae235400587c10da2154c0028397071a0c0406985f1133a027c02e8021011e3cc416a8f10808b182431592b70c9e0dd4a604041800217fc2fc88d511ae00fca79800a80770024026800701d900e6304862b09a900ce0288510804304ac010847f0355001e004800111aa001c2ff85f911ae00fc00587dd0a11008633281ca801719944924007872e0e4c37894f723450006026800911b601ac0ec8039000207e408c80070149000601c806b009a1bd400480010016232ca8b85ff0bf2008407d87df0a1500862ff85f90a260a5c03e400b803e076400288db073617fc46c839d071a17e4360934f2426144c284800b011a09fc3f982aa800300e4004800511b20e3446a839700021b042b482ff1075000600f8039001200cc0028397071a0c0475f806300b201ac0ec8021000202048be4001806600141cb838d00120c0475f88d71de200042fc83930bfa00ec2d483471dd23b3c42a83531fbd00ee00f80330bf2008401c8009000a0e5c1c683011d7e018c02c813911aa3bbc46b8ef100d6076446c85fd142a561c04288eb00624b2c71592df12f24f9c0a58e168043007c01c8009006600141cb838d06023afc03180590272235477788d71de2000403581d9009a17e41c985fd004200a401d93311c560104a1980452b0e4b7c4bc93e7033a385a022c393006617e446b8ef100120e5c2fe85a9068e3ba40b18ece808343fc1a390b88077008446b8ef10bfe17e403a8a250cb200ec4758eab0a121e543f98eea8077016ca194001809a002401c806b03b200049a786c1023200141cb838d060200ec0198e43143615dc0ec934f0d821af4020859d03b24d3c34e87130e2e1b2c3e0804505aa38ea022c7c1119240f2020c0050aee3eb42de89a31492277c38b8faf0f822322000c03b006601ac0268009000a17fc2fc85f10bfa02940008a910d9e17f42ff80050bf217c45488041214216f2020c0050aee15f42bf8fb306823dfa000c009007200cc002838d072e00042b482ff1c86007c02686a5001201ac052803311b2236c0ec803900021b0434d85690dde00ec02080450afa1092022cfd105a63dba020c0611fbd000600f804d001201ac05280390066076437a88db11b2000435e869b0dde232c72e4001800a0e5c1c6800906020134352806b014a00ec01986f500823f6480190330d9e497c16a8a4314823afc4c690bf119607ac2d080011f1a10ac2bb8340808300141cb838d00120c0402686a500d6029401d80390066010404a80630d9e497c02c8a43148229244c690bf252207a42d080451e763e0c02dc12d2689011616a86af1f223cc404080a2808300141cb838d00120c040198e42807700e4019806b009a0024002838d072e3e9c7ea86a5046601047ff80a524be290c4c688071ee615a401d4041809a00147d380091faa08cc01c803300d607641c68397269e1b0401dc301015e390a01cc03300d607640268009000a00ec7d38fd51fda016c9a780451296290c032840d1f12010401c4065800a3e9c7ea82330d4a07e481286cd0e2501160028fa7008e3f5411986a511aa47244c681ed24ee07ac02280ae80b700147d38fd504661a947ff80a500b5011635d901f218a1d5c3ae809d201900ee019806b009a002401d80450d4a02940328fcf1fc608cc367925f14862904524898d217e4a4440385a10d5e3db47c280751e35019605286a511aa235c03b8fd10d9e019411a8f171e9e3f6c054870d0f8e01b2054c6cf148629048e490bf12d216847b580751f05029646c85f911ae17f44438a1503f102763f98eec80ef08cc05286a511b217e446b85fd00ee401c2c88a4323ee) (ReplayFast.packedGroup 6 0x2db48408b66837b2c849d683cd16bd039e0e186950d1e1a641e283e107ba06f40dc87bf10fa143c2fb8af101964eb4623821f1832531c84340e5831a235434a868f003a076c0ee802b01ca039c1df839f120e06f495342bf83862cbc0c6890f1236235434a868f03b607744e888ed073e0f840de87bf254d0a8660d8c73171e058c62c421f987a2fcc3ca8c4683f707640ed838c83db14a4a9741cf8e86426a0b0c47d07c20aba0abc371057d00be0b08af103da0a845ab802f02ae07640ee81d7039e12540fd821f070e0d1443b8b5e843f075c24a821f17ba30b433189151849087e1d383c7281a087c61141cf839e07de5a783591631073e0ec81dd03ae07ec1c393d9068a21dc33781f682af0a842df402f85420584343801d005e1a640ab8b5703da073c57842a1830607b424083b715e22d5c581891d08f107b60b08af103da19c45ab41ed82c21a1c00e802f0d32055c5788161069e0e9c0f68b5715ee0f2c150915e83db2bc41a78b570c222adc0f68b03076e14442ce8b5e8ce3060c1b3834f030618441d38613106249f4112813913ae089c489940d185919be1e383cd09aa05dc61642a19846275c40482a08b7b20242de45bf82c21a1c00e802f0d32055e41d815722f50a864bd85be83ef18441d383ed043e03aa0e7c3b703f505861508af116ae07dc0b0859d169e073c1af8b11076e2c0c48a8479968e4ba455b41cf96ae0a8457881f702c2167430881cf08560edc58181ed156d073e54c857a82c300bc012817d074e07345588b3715ee0f2c31884790cde457c1a082cb13aa275c0ae816122e225ec0e74479969e0d3c1ac8479163119be30883a70cde2a8421588e28cdf0e9c4a3915f15ed198e54c89b68cc307740eb8ea88543244c0fb4289878e091a0fbcb5716be07dc0c18289069e2bc40eb86112986533410fc80913ae087c18241fb83ba075c18081fb05fd0a260fb818315e21a3c0ec869903ba0a8441e888506ce12041c383b706860a2465a8bef0c2207b45764289805e00940be818309020edc57881d7092a32243178bed03ae2bc40c18495079a12041db838703b200740ed802b0cc2039483c92cf036e2754838916d12021e2c14482a317fd19860648aea892b0f341d3861109290a860fb818315e20a841db8b5703062d7c288c3cd0a210a860fb818305422bc459b866116ae0f341d3861107d627548b6833f17ba25fc5654661996a30b45f78aed078e511c9794511874e07740eb86111846200c11344959846125411342a183b20d9c28841f795e207dc5a786990d1e21ec0ec82a1069e1446288834885432d7c1e6866105423222330cb5f079a0e9c0ee81d70c22198461182271012204409c8c0b060e0edc5f081ed15b119861e682a083ef2bc41d381dd03ae07dc65a8c2d1962198c1e3826b1846275c404881112f6305c9f38139060e0edc5f792f315d907de1d381dd03ae0f3433782f513aa275c8b6897b22ee198427f8c8903ee308c9f3918d23421d0c4048139017a302c18389d1076e31640678be08cdf2d3c1ac8c2b183e211453b4663985a0d646584661990a0cfc614465d969e211c58c4659885a10bc0004657907a49c232aca590f3d189e1a8860187524c5c471440587520d7c20289b48bf34704a7d459d831a16722f8c1c513a916ee1dc85ba8bd7182432745bfa7ce16f609c917a8b7707740eb93488b5703240cb45a78c1203aa2d0c0012519167646b83e5234d166e46b928c8b2b2bdc5af933f1615164e1e485dc8b23459ca34432d8c4a0cb22c7cb9f10222e122bac575180d162e29f93348b1323fc3e286508aeb2044634456d9932303c4088c9a8aa72b945758811158d14460ec8025005e07740be93f903010b5e6158bdd2612306a0c1cab705ae0d3c590856d0752060c288915f13aa275c8bb8511075224742a98b46830715b459082d7069e0fbc4eb897b22ee4fac0c18b2e8adb24645ab456586a20fba16bc2d71622246400e802f16ae2c840ab83af032624742888b4707960fb44ea89d722ee154e4d28b2f038a244c5af42d792322d5c5888919123a2c842a981ad0382144455b8b4705ae2cbc489856116bd154e5908553157a14445cc819305ae2cbc2b08913174d1586a66855f93ae15564bd91770305154e59083af0796154c48983ed13aa45c49258b5e8aa703c448983cb075e0fb44ea8b5f03b245c4a26815922da4ac441e834913f21e2c31b86650cce43ec96f8b1902c62cda295c19303850b5e34a8687003a00ac25887530196039c3bf907d20e60b5c45f451195ee070457844f5835a070a279c001241d13be94684a7000250dc26bc19d215113561e583cd174d12e6414927c896b16942d3883d02b21622246c63f28d912060ee81d710620c0223ec18b11aa0f048d344798d1e076434c81dd06860d241ef887a88e318cc188445597d62f6c4088bec88572d3c588881116ad10965e58bb310222f3a1f4d0eb07dd0e7643b8578871b0f6c15143898f5a13da1b2c63d085e3faa1a0d23703650cf6309840f23aa173c2fd856c8637183c06594d686230f2c9b9935e861f0f2c1d3916885ef094c4e242eb91aa4a3213ec83704fa512a16cc5b30a4a194a16ac6070a3e54b2167c75d048d0aaea3492df13a905062b3850d02b21e2c9d0411f92ce047a014c02900460502154c87310de)))) (q (q (ReplayFast.packedGroup 6 0x2b549cf84a70a6a2af4a3083db05362b2c968816315b1009601780e70fd2245491181dd0d1e235c343869907c601d413a82a50d2a060c0e381a703464a6c0128c3917ca2b7c9848c5c804b00bc07389152446077434788d70d0e1a641f180750306071c0d387e903464a6c3f982a503ae00945668bdf0cda30cc28f8010804b00bc07389152446077434788d70d0e1a641f180750306071c0d387e903464a6c0ed802b004a007408c891104ea0a94072828513ae45dca57827708a90a16073802f122a071c91181dd0d1e235c343869907c601d41d08911054a0fb41f783cb0d560d8c5cf4277a95e24242ba427581ca2d5a0c1c10f03b2076c1f193e0805f039401781830c9224920c1c18301ce07b69ac82b0839b18b4354418381ce0f8c46b802f0c92060c0e3419d875218242948755228500be07380e50d1e1a1c34c81dd005e24949118adf0166235c1f18075033a071c9ac83c2833b00bc072892511ae039c1f18183833a0ac2017c0e5039a24840c18b21005e20c42dd41cd81ce039434a868f0d0e235c1f18913039a0674393802f187a07b4918807683db03940ce802f188a2b345b491ad18662edc62087070cca199c34381d90d3207740eb883b16222044815828b22264bbc09c8527283230ba0e6c0e516ae03940e688d703ba1a3c07383e30d0e1a640c580750742244c0ed802b004a007408c81c116062d1c0728b2115ee1d541ff89d722ee10ac47041cd805e2da45ef8c3d159a4ba462241a587ae18240f640e7855e039c590419d83160ef48d340e781ce235c15380e5034a062c1de86bf0b3a469c1e283df039a09d456a860d01d6091c4048743122213ec181819d0cc109d607282a701ce06941de859d11ae062c8d383df039a245446b818b077a469c1e283a907da27548b8859d0d7e1b04075824710121d0c27d819d0cc209d413b8bf505aa2e0213bc2851222163a13ac9110ad907365758bff179e2e8c61580f706ae0fa431689151935069607382a701ca00bc57881c70b3a0edc13b8275034a2bac5ff83c9275a455c63741a595e218440d28ac50792244418141a595e218445889157122210941ae83ef13ae25ec8bb93a30aea15ea073c2a701ca07346238c0115da32d407382fb13ae25ec8bb81a509022bc43ba918d05a302f48ab41a58d7e31cc30680eb048e20243a184fb033a06943308c17136a32c493e8183191a327c28f909e839b2c840728b5701ca2adca6689d522e2073435c8594839b53344eb917712f627548b683a9054e039c55b88d10f82095c35d8af1030e4eb48c693e70af648e405e813910121a9c3a186611622203c168832f0e6a1d845269157039a317455994eb0d2e1b4c49646bb854e1afc35d46c18c124d0235fc0e30eea13ea35dcab7165e53344ee89a70c1a00b459f46b9838200ba358c7ab27491abe40880ea8d5b18dca5f440da2da45c4319840d03651aae3558baf01ca2f3c560801d03b600940158bb7054e0ac49848bc10d5a2f4c46b811917660d7c4888bca8d5b2f3c0ec81db299a2754a30939f16f91aae0728bcf175e0ecc1e28bb7054e0fb41f183e107b627545e98b7d259a2ed2354c5292a5510965d88425296519b600e81db004a00ac1f18bb702320784602458b876e42aa2a9c15927f50c0e5728aeb158e154c1af83028a27129c2c584b689f7076c0eb83bd04fd107e3048246881b19b495843958a8a170c2d4425381a609420aac155123a0722058c5450b8e18f421c80b084a3187c018927c82ab4b2c0b781751f42516408783e10f5e15142e3863d09f60a8c1ca81db04a2094c0038155081a217c43485130012034c20f85ee82ab15142e3863d0b4a10e406986d900121c7420f88cb02aa0da227dd37f09f51a9631085c088df1c24049846e8d47294453946a18a8e483a184c75d06111a7e3048811151626d234ec3c129bd1a6e1d98a9911c91a5e1e6862b26d11a4e05492ca8d1b0e9c2ee468586be108a33ec6530992502233ac3a30ce912de0c684b683eb0f3c0fa458b8c36162a0cac623032908ae315822a814f116405344b98fa246ba1c4c61d097100a61f183888037006c01444d18c261342193c367064d0e4631094fe80db0e4403643ab8ed64c7212fc3ab04bd081e482887c83a307441034399879e4d420ddc399037519de1c7934c80b70f6c02d467586a227020a1c82d028512de29a84b68ce30f244a6466f874626f2331c3a32279197614b9404814b0f7c05245f787664b822dfc0cd207101ae1b3806a85db0014176406d873601b22c8c5450b8a08ca288c8d529210bf61e080910efa038ca4d82fd25c512563048d5c8847108c327447b83b2527a1a2c8d5291103960728ab682af0f8c1cf4115874e0f2c316847b07da04549b540e581ca23541a283bf02ae488c8d3448198e64eb45bc438d8c564b020b0c3a722c5055e07281cb071a0f740b081d9003a00940eb89170fde02840ab447d8746122223cc283016510a61d28310871b03940e443878c1645921a2c0e503960a9c072842908f9087e2a287b883ef0eb494c40e592362c84072847d12320abc1f083db07c607dc1f789d522da087a15fc5c90f5107ce21781f2843f2d7c57b865d256106f61d1859081cf0f341e48c0081cb070c0c686650cb6199c487891b1232235407282bf01ce469c1df88ed037a) (q (ReplayFast.packedGroup 6 0xaf41cd83dd03164bba05bd05102a60ee4a17826d05fd014e05b83dd057a0c1c029826d090602a4068857304ca1a042fa800704aa04240df409f8056070407480b30c120f7415e83b90316202441c8827013e2a245479177134e53bc327812902364e4c052409f904e20e4404802b038203a4059860900c641448fd8117023653bc54f89a70c9e18a4094809f107a21dc44f8ed68253070407480b30c56018c6e1409fa656027c39f411b80c6359a08bc8271072202482880b70736070407480b300c600ac30f91fb07ba0af40c580dd037604c4132800704320d3441e8875008a227c76d40e9998a018e01581c101d204a41dc82bd02a641442158495075202f48fd83dd0316018c08b872f060e0d3c0ef82ed04da0fbc12192331c6d045e15e88091072209ca6180eb1cee0f2471e93390149018e01581c101d204a41dc82bd02a64144215849507520f740c58117101220e4a5794c301d62a7c6af83c9134e191c6a494fb00c600a45438d54822f02f415e872f060e0d3c0ef82ed04da0fbc12192331a8d03a60159051077207040a9818b02360d8c1f789d713ba45dc4d383dd057a045c6668609295e53ec4048ccb0e5e0c1c32092bf0a8a00141768053016a51fc13680e8822f0f7415e81170165046e01583b9038241440a991fb057a062c6f5811b07de533417d834f1bf236249fe84fb00c6473a08dc3dd057a275c8bb8117a95e2024397830705da014c05b80a908a900ae82883dd00560cc48288153057a0ee49ff834f0a8e070421582930056120405e91fb07ba0fbc4ed89630236045c08e851f0ab6376a08bc0f1022e4afc26a411b823603c47d1455b8ede11522a3c3b9057a054c828842b19a50cc606e8454852702cc682402b87ba06dc27d833120a2156c05480dd057a054c1dc8053060e20e4413856d0a8e10ac0e091fb052600aa2b6d0510ab602a406e82a68ab713ec19881b720a20ee415e815307ba062c06b80b7268e0bb41838839054e151e151804d056113ee82882bd077250bc40c80d7015111ee3b7847a89ab3794a808df689030ee415e815320a210ac6e0447b81b202a222ac265012910aea2588371289034615e80d1060d109630f80310ae510069b38ef68787499c20042f7894e0f041c8823d0316187446a86030d42028c17b85490012023c9b693d7087a001a1c2c18b251a129c322810f2596180c350936d0a92028c0eb93f527ad0d2e11b91c303ed00b6306802c862f02c430f818b085e0c5a18ec0b10c7a187c0c585c70a8a16949388317887600048c484ad095e0072181c3f707f224ca16fc533143d0b5e2ed85d9108a1612154d29d032d0a2e30d828b0af604e454f93c71ea90a8630d88290bde15ac82285470ece002214dc7230a7e128a142c7cd154627e213bc35906aa364213acd9d06a236fa12cc07f1431094e3048385064909461e683a92a2618241f5889311320d2ca754239a87e4e7c49342378c0e00b2114c53324c907ee2c0857d21c107e64ee89a713aa45b41e6862b0c12162420f40258ea600920f4c6370a660b7a038c0710ab5077687090e50afa438a0edc73b0011007600e825283b3007412841d7803a1a4a028c01d00a1069e00e8236834700740f44183803a07e20aac01d0551006600e8018827f007409f412b803a04aa08cc01d266d03f600e80fc81db007407640d3803a034a057c01d015d02a600e80a8814b007405240a3803a028a04fc01d013d027600e809c812b007404a408f803a023a046c01d011901f600e807c80d700740354065803a0192030c01d00c1017600e805c80b7007402d404d803a0132021c01d0085010600e8040807f007401f403b803a00ea018c01d0061002e00e800a801300740044007803a001a073c3a329c90396432932a80eb0f5c8c0402f848a4132015c92328860dc2012c60d048d00760ec81db01ce00bc1528275004a1ebc0d3807517162b345ef8c47003a129c29a802b01e20a6c925840b28c2262441e8979155a4bcc5b48183186a0cfc23d8c188057069c5c581fb25a230640b18c34803b039c01782a500ea2f7c5db8acd04ea039434a868703b200740eb802b0f0e03a4619875d019a41dc83d87ef0452420a03ac02501ce00bc3d781a709aa01d413a83a9054a03941f689d513ae45c44bd815502322e9c5f792f316f2060c646863125f606d461680f103f5060e017853501ce1ebc0d1415587521ebc0d384d507da275c8bb89d503b2076c0c181dd28c20f6c0aa82d683bb2fbc9848c7282ab06248b691710f5e069c26a83a9119e1f04140924b256227e4334831701e61b4c19787370f3e2964495930918d2055415041a783b2076c1f093dc83072e3c4848b7e823309d4a6689d712f627548b68075005e039c3d782a5273e14d408c8b7f25e62bc40c1829b03462e4c53b833f107a11ec5c341a38316129c9e985a08307129c95381fb25a22e5c5c38b9310aa53aa08cc02f0a6a129c13a94cd13aa45b48b883cd00ea039c3d782a503b2076c319946103664ac40e283db05364b440c1816302322f820c1cc21183e16042034119a99a27548b692b1079a18cc8b881b3249606244ee89a713b626541d488cf259a058c18b831d18f22f1419786090ca2107c12c8117047101d601780e70f5e009413a82a503b2076c5768ac3299a27544eb91771212) (ReplayFast.packedGroup 6 0x25c5a0826d16a218a48fd8b13075e5314591438195f20624880437b87f20fdc3278381144e0dec1bc893688db18241d4838088d718242fc89b488331064907438187f20fdc211837f0702440220cc54901190e561fa83f90c522822199d1bf1456193a136c26d06fe130a04bc097164509b646883f907ea0fdc31788451419067e653890917d105063ba89d0816f45dc4bd93e70b7a15ea04bc0b71652199404b411b8a8e47b204bc141166202dc000865f04da067c04b83950666243c08d8b95175216dc2ad411b8c6e197c05b8001072a0ccc48d84a70cce063413d811b214e02441564395883209b457c43338cbe02dc000809704da067c5ac855513ae0bec1358333172a2e245c185b70ab62ea43de8579254e07a443a8a7c866702dc13d8b0c812f4a340c6809685af18d41ca426d828209b45984097894e025c8c4426d84da24541e581ad0386260c582940905ae2752136c26d16910b5e0e28b6084db05045988ab90a6602dc0cf80010e0a0f2c44383f307ea149c16b818b04da276c4cd846b251a11ea136d40907da0ea45ac826d16090b5e178819f0796221c19989db07da0ea45ba890f05ae2dea199c527033e1c141f983f5133611b40498b6485e306b429542ab8b024ac20cfc19f02822cc45a88af9122624645b080d116b1067e0a08b3107f20fdc15581c115e62d4459c8187122624645b08b5911a218bc0cf8611126d0aae05b800105270634946427b894e18540c686372596043c95382290f76500c2cc80010c0509b63be8a1684331844199414184322d2448a8219028209b448d8caa84db05041368219096202dc1e682f109f231445cd8919194a0a4c63f854504f6512c608863507460aaa13dc8e909a209ec8bd44f992360502178c14112360bc2149c5b7098505061498b6116b205043198af88283183457c88d107f20fdc0c4814088f72ce42db8b5085e302dc10c8c5103822dbc1788ae084db09b423d8b6085e3146c178447b922a08645a4429395720a4c1788418852702dc28d8b2884db16c42e88566843311ec0c484f90c6609b45ac856d09f211ec0c4863304da2d643e08919157208645a886370a8a4b7c4ea82928adb16c448c85678b86135626a8b5084db0fe41fb826c89f313e41868b59121e2d82186c3f307ee0c3227cc0b70acd11ee27c847a8acf14642908ad089f313e455c442b8796091a186c3a90c1a10aa0c2d1a106be2a6205bc537016d04a61d4860d090102de1868129016e061455f8ba5121e2ea42b38b9116460f3430b83a7016e24645d083ed13aa275c8b6897b09fe15b45ca4567964602dc178852112362e6a0c2c185157113ee20b9104830b173c2b38617121e246c27d8b491646061427c8c748adb103c9c29423027223a499181968acf04a45ac455b879a130a2a3d3b9215913ee207811a89f31484178411b9ea2046c85644d5879a2ce4261c3f907ea18bc422941109fd04a62e78ab9061a04a45918561030b2c8c1e693ad166104a60948184892b0af4886448187e60fdc290842b8ea616344d2430d88320c320c2c30d03820614579428b8abe0fba0c2cab9085602ec5b08b31122a06145a440bb881e0a2c40492ed0bde1d0c05d90a888572c8c240830d03822bcc59c86110855120605b8af9164607045798b510c220994199447b95f210660e08af2852310bca2782910ace152c2a687d709f2027420c808c8857061c46783f907ee18bc0a04333879a0ea411385bd18450cc640488e50e864bb2186c0b715f106161f983f70a42061217fc4a7081e4e04854811b91d223b43be85710066069a05bc0b7121e046a178c3f307ee4e8c30782f085db103c9c0800b0eee4c7c0d1411b96c22ae405b891b1692046c05b891916460b5e8b781c513aa18dc243829316e60bdc5fe429387de09961b18afe82372cc455c80b70b9e14dc48c891b023608660c488d10c6608641328aaf128e2bcc5a88b3916460c641ff83ef16262c1413ec34f04f909961ec8b5109fe2ce210cc3f307f20fdc30780cb126e25e44fe93a30986148461f411b8c660f6408d80f1036a102c4c4883d155a4fa429b842f03cf49e49e9416782a645ea05bc0b70c62086205bcb59016e2c8c1e583a902ce4dcc59183cb075206d4078891316a209943068b3115720c440748b0c82cf2d645b08b230312079ca66860d13aa059c598426d8c1a1d4c38a42658752233c0c483f907ee24dc4ea8a9522be22649df425581e245d20c2c753030902de05b821996722c8c1e58b59075218d42e781ad0a8a08645b088d7122a2d240e1818b07da275c8bb89a5251a2cc210ccb5916464b7c4ea94cc83cf233c1fc83f7028317a4098c9472999046e2178140816f02dc5ac811b0c1a2cc459180d10253244c5b0411b919e18c40c483f907ee17a44a381e7164503462f894cc816f2d4431883f516b202dc3068b3116462ae41d48311161a03445b094a7022f03c4074c7bd254d034616b830d29f902de0c48631119e0fe41fa83f7126624d44eb8a0b153e161459183a90796544204fc641099501f6199829909ed018e32193ba80a701f40df402b83820ee415e815320a210ac8fd818b005642ac491402b838203a40598063005641441dc81530c3e47ec15e824300a6202405b834f013e034408b817708f6175c4988db6822f4b2c15340d1a0a2))) (q (ReplayFast.packedGroup 6 0x15a427442db8c92137a11dc1e104762224170943905b50686007863307b20e8c1f689d522da23fc47e86d30b4e107c0fc880f102a06821f9c14b286d025e0fc94cc801f003c0c9809703950e5629880ba871321a442f800886ff0f34a05878286f7129c989402990ee00a21bcc41b083a060c20c8095045b08b4995431587924eb2186c88b11c50c0e21784a70a624f42175c64307290a8630f84a7286e103c298854909c60654031808d086628da106c641008206fa007c097001e2d020f3c531270101462a28365094e50dc02890a8801f003c57941db885e23fc47e878b107a079a031c0d901be001a009c6b50d661a72007c01300c6003c5ac890b16c1003e0318013001e2d6431581db0b6206f41e0909b0e862ce42d98b29043e0834598421f881e0e4429882a108625412106c3f307ee181c28e820d25b5076e48b8b48837b0f0484d88d50c3e062c2a2831d016246248aa885f03b5018e0098b5916a2003c009821f033e018c0c585b116260bac59183cd037a2be431588fd064a20f458d8435292d0bae00785b91652151431588d10b6206241ec82eb1662181c1818aa70629087e5a885b51671018e2d88b5916c22d442dc85b516522ce431f819f16462c4c03183a3061a2be431683cb0682056410f430d96c2187c46a818b0c7e151430185b1095e0c34217809e861b187c0ba8041006213ea03ac7550d35004e009800f00ea1824467818b07f20fdc5b08b2315720ea41bc85b50c522d443288a27126e0dfc244830c86f32ce41d488d70c124a3459884811692244400b8ea116a22c4c0318b1b1022180203ac5b10a2a0de42da8b391572147c03a8b3086f32d845a88ab90a520c364888b488027004c0078b390b660c3455c8b231652145428f83cd0c3e2cc420784a709c21d0c20f4333886e027a18ac65711f90c4ea4784990822027203ac545031613ba009c30d1572145431580130a3e14a42928b3116922ca44c184a7273e4f4c1b28b05161a1e2c078824500e90c3631586090ca228cc4a394cd1645004e3158609119e0fe41fb8af9031224dc4998a27154e2614016865113f2492c59885150f1603c48eb400f80260c34007860907f20fdc468862b22020de41898b22801f003c59c8b5900260c3457983150a2218ac46883f307f20fdc1998b310c0e192c5138a29126e25dc26087430d3a15a42b18fe886672cc428f8ab8862b2c8c57988d503164a341998013061a2bcc0cf8389062a181c6358c0918ca0e8ca84852915ad0cce5798013061a025c48b8b230a22067c18a860718d630241d194732a1227548b694eb064a20f460e81c915ae19040bb852525761714625431580260c34315837b00c62d420cfc5450c3e067c41b944b02a64144110857284db21e40054265885a16ba009c09700262d0201ec32d0c4a504c34e4013802600f45a841658c7e15141f28041265606fc28285ae807b003c5798013007a2d640b28b22833f18942a2883702a617142b7416596c209941368ab880c70d7c589403d80c6321c61b8adb191e025c63d803d062a31fc00b8c0c80c72d84186816511ae0c34304818b07ea2afc1f28ae7159e4a3456b819f15c2018c00b833287eb2c8c1fa8b5084070f9443b820287eb0c340c5831507ea0d3c1ac8b1b10ee0f7c21a898f162510d60bb8af887eb235c23a83f513ba269c329851f086a005c9468c64886b4a3460443f5875218fc46e952707d60f141fa8877184e005c60143f5812e0e5627b87ab12510c56304835f153226d20cec0291251004e579800f062a2d840098129186d004e5ac801303390c3604b8b40833f1474186419d95b604a6432831c802704a41ca8013033e00f60b28b950aba28a45199177128e00f417d8be326b22fe2009c60910ca004c99589110af206744eb89dd22ee269c2f386530aba1d0c28a8c65142e0ab20cec78b0c120ea417d8bf717f6188c294819d22860fb45ec8743078e038c5f89487257d0e560c5809718be166c63d40d382ea1ba406984ab03b1067e4888c7e825304a404b819f122232520cfc12902ca147c3298a29146645dc4a382fb12222e6c5fd9359033d05262a6816f0292229a18ac315121631d42888c8e8703190446a85451052426c2e39462862b245c1e0809707e60fdc4858ca11956181c28e909b0e8613044bb831482cb18b40b24333886a2b22189c609119e0fe41fb910106fe17720b2c18907ee0fe44678609126628a42f5400f812e2d04579800f0c0e18245988b5902ca2d444858829122e2d840488b2316922c141e68ab90a5219f20b2c0971682003c3038b310c122d640098165162615dc55c8b23110e025c5a084d506be2d84136c475121a2d220b2c3c1012e2d04015883716462c6c9d58ab906b211d45a44013812e0722007c09716820fd41fc800f0b4646fc515904a801f025c5a08629001e2d640098b6112162d444248b1b12162d44591809716820dec1a7835f280e2c4a009c097168218a41fc83f711a209b45a8891716462d241e68ab909120de4880400f801e2c6c04b8b410c520fe41fa83330b0e0c4c2368b22801f11ec4678097168218a41fc83f706160e541c088cf012e2d0433c8013001e0fe433983f7035a05944ba864f22022c8c5428a2906f211b442c9177111a238a199c09706662d021cac097072a2d0223dc8551636) (q (ReplayFast.packedGroup 6 0x235414289d522e245b492589f9256203c43c5884727ca143c2868da9095e12b4219803a850b378c33c83ef02d60d646d44221921e379c6f182211b8e148448781c10b361c1469d8d970c660a141d1835f28e61e2c8ba834113aa276c078815922da250c9588ca3107a211c3a18da90d3a4ec43414221a89620dc82881530cca08820e3cde11ba6332c6dc8015022a071c48784f7275a347a0e3c115199606040e3916f1b05071e0e08d3a83030054095c90f1bcd00ee1e082bd01fa00ec0958945065904566ef8681038e1a0408a81810ce636e4343862b079a00543b886210a6a4a6c32290ad00aa495c7ad878b0f4e1e8c47f812b155e135c97f46878d0204543398db903020054665939f121a3acc70f83871d351a0ea2e800a8d0300540c08673039214b63b8869d0316188446a8535094e191419ad0a7215904560c080150ce636e466582a5022a18ac48684f705c2245c3b8862125360fdc05e83350c16381c6fe831129b2135a19ac681066a0e9c29643358c56381c19a8dfc822b24341708e1f022a0fdc71743ab87560022340ce1d022a38b219ac0f708160cd444983e88cfb25ec9d14679a81235b2339c015030219cc6dc8ccb0cf208dc6e94679922e28cc4a38de307de0d8c6aa4673830200544868de689f3037400344d7874e0e8c70741e38ea2078c130409b801a026a260c70709ba517c44e439182b219ba0c0c1811bbd08b632383c10316235411e83910d4210640c1822d09b50e1612180f10f1613e20c0c181039508e61e6860b12fd06060e48de1199600540c08db90472130431283c111aa379c6b6862b074a10dc1c28d828983130426b8e971dfa3bcc30394e68473072c11c81c889af35b43368dd2847336e40c084d71bc200544858ccb1ada19b411c8dd287e715241f9466d874a14a430380cd0eae19cc96d85e5098e28144a389af0cd919ce1d28a29146626ac4a3866d8c960df4a0444d7802a242c6dc8ccb0302135c6f0447b8782062c46a847a89af360c6b683c9048a0e94a0489d713ba26ac4d3864b0aba374c2d884d714cd0e1611e83910709192e066875704c506060e58ddf002a0abc17e8ccb0cda07246dc83e10c96092c0c588d51ba6379c30394e529b60e8c3c5810f259606046cb41d7845e4b640eb4181854602040c0466d83924d6415746619a3e4eb46e9465f8dfa1d3c3e746578f1e1d1c3e5464b85c2130206ac3a301a90c3e18792b0805b4fac8e1802c885318cc214460f879a4eb22fcc743273917de8b994cc8bd30d6454b44f7879a13da1bcc8d70c8e483c2a486a107ca0de22edd44d13f21fdc36980f5024a15f42c445bd8c1219448e089088ab704042744015802a37922a1c0bd0ce10056665839b1b7216f46e980151bce150c0688d3a8a8716f40e08d1f0ac2374a00acccb0b7a374c1d480150ab634ec1e583ed13ae15542a18d1e8ab716f4a1f8dd2802b235c66585bd1ba60ea46c183c905f6275c00a8d3b062217642aa8d1f0ab624546b6950d1bc100562de8dd30382005468f45bd8b7a34ec1e593091ada17a46c180250bb517d631983cb004a18341d4824701d60fb43ac874913aa45b43ec89f90da61fdc2dd45e98b7a34ec1e5860d0916091c6f38753122a37822ded3091ada16f46c181c11a3e46b42edc2a51bc116f618a81c11a3d0ee60c583b920a20af41cf80bd048627da2a1c18b0c72235c30a8533094e1ef448986030a8606542a345bb8f3e296c2c645a3882242b22cec6a7103629d42c241fd821e4a9a0f2c8d92175015e1f188d70496526c07183bd0316079413f8683268e015c0fe41e583160ef4071949b073e079413f459b879a0f2c71745998bb210da2adc4a70c6e18540c5855b0c0500562af82fa801f003c00a409b801e026a2cac00f1025074600781d08b1f003c477458d801e24ea2c4c00f12d5161e007937c8b0b003c4a8457d801e23c22bac24d015115b61d480f7260d159e38288a086ef1d4c2908a030f960ddc1ba917e8ac709142fb455b81c6526c2ab91ec8a8f43ec2a4808e86d703dc08e895f12c245c44bb836b26bd0e6e1cd8dde8537103c2e9829a8a5f174c97645118eea038c9b7425fa2ee233c2f3825f219d13ee1d483c907ce275c467950d0eaa0914858825f8bc2097a1cdc1c91996072c6f28db9073637842888d83273e0a9427d4511873637841d4860907920bec075841f13ba20243a189a70a22379ca728407005a145429285b11ba64bb46e345118c12244400b8de30d5e365a1cdc18d012e379c323839b1b064d64a1f84fb9ada4c246e9439b812e379c46b86090792107ca8687430ea635b46e980e32936188ca4a41bb87ba43b40dd80a90bfe0e6c9f644f9a9464caa27bc3c91d6506ee05481bb09df12bc9f644e181c60dea26bc4a70a62135c1504181a19205ac0c044d5856a12ca261c51501751306294851f1de512ee1d791d889634e34351881a826304c451943318662238a045c00f07660f6430486512126289c514916d22ee4ac4a7788e50fee1b4c353874b0115045608a852e89030af425d4221844215c223dc419034d11b641b83bb137e02340d34437879a45a43c14435841e02420fcc1f905f50fe61e4909c87ef1dcc32288d5031a02442538535214e52da1fac9d5144e2a541f585eb113252ba170c6250efa024425380e32936) (ReplayFast.packedGroup 6 0xc4c18141658a7210bc31e818100820414a744157811a036a0aac18f281d008601094b081b70e4c06d8006826f0e8c1fc412991ae092c0ab4069843a526a010c6490392062c01088d70c7e151430f8603095e12b40b28ea10f564a34486812925b204dc1de83e526b206e4995820d008211544fd8023029620f4437887302aa03c4216822106da06ac10385b108fe07d44388253084a01a4a52883484a702b435b883482cb192401081290392062c46b863f0a8a187c30184af095a4b641f28165037221cc0a58929001600f20fac653144e331465f8cc303ea32ea114c7dd265504de0108129026d08760c5862301c6129c1e241378c9207240c5802111ae18fc09b86250a8a180c96c83e5037212b4257814b02ca00f44198154840b14a428f8dd6837308a404a41378c9204dc0e440458372011209bc18b0042235c31f85450c3e180c96c83bd026e16c42578041044104de01083e5040a062c46b863f0a8a187c30192d9077a19249ac928d095e0bac020820d107a21dc110809501e217140a5813703560acc05e821d037240ec292851f08023aec34f8ee0843b13bc3298a271b7e35f46d18d4f12e20a3a102c02125b2192482881c9043a0f9422a41b984ea36bc1af8d8e8363147c6ec408781f60d32022c2751b450086010808719a9008601081bd0c9207243248021056e4b642a28045079a189446a81b9010e062c3208603095a12bc00580410872135c3038cc8808b021c66240218c9207240d88021008906c69ea8044813f0d9c24a4045840a01143248087037206c457e8d03013d081632481c90b8a151402280870372340c3248641257e081427b825319e2342c6848cf91022189a129c62b079a094c67a8cef04ea0ad421784b484a7330466982531985081630f814926c6414410e833305d906c695f81c8813f3354315864f1466251c66890d919e6094467b4045808a062c2a2861f0cb1011604f85b101e2192404381b91a06151425e859b008a06c441e82710b5d011610282e719fe33f40228cec840b34046858d09040a33c22cdd2d90c3e0ef432481ab0296166a25ec4bd20a1027e32481c9036e027a0d8c08702b208740d88cd719b2336ca898cdc897b037425e427584ee09d22cdc08d03910d3615e834c8ab71dec3b5800887270e4c00344eb89d6156a27bcd0119fe33f4679825319d905be2558030810f05bc97a8086897b07240a4808c88e720ac04843c5a4b2138a08fc11f0ca5001600293ca872f2c9c05384732261087606b84f6810f19240e4816f0292190430f92d926c6067c82880bd01ae01040038053066616c42e28455011a10ec1e29301107a0e3c95b859b043a021c04484f8871f18243038dda866715141998fb8846736cc1a88da082df05bc0dcc0e303160e5a0b7c38f0c920724330816f259619041de818b0a8a187c96c82210b621714000859b2312194c2578a29146645dc4a38233097a06e495f810b011a00c47ae44bd9d723b6c5388edc8467062c30f8001231212b432482b7001610e498088790372370a110c61f0a8a062c04f8233087600048c484af006212f20b7c1b725b205d40b782208cc3192401081c88b37149428f8ee480434b642e3831d00420cd20dccea31bf2519c6d0405387c2014a010c3bd031605bc0ba81b9036e0104402802101ae4f3a2ccc10123a215aa27cc65312ce04821c7c18b071e038c1cbd28d06f60002022c81100890e4e0108a92871f0e3c30486071bb60e3c30392d90c3e151432481c90c82062c46a8603095e12b402081bd056e002c21c809f0b5e16c42e2883d1b6e0f34a758aad155e269c4a386530a4a3b84a338eba837b171c0de438fa5b219240e4838f02de08a21c7d2d90c3e151432481c90c82062c1cb81bf071e0e4c1e28603095e135c21d8007006204da26bc5450c82027c2d785b1107a4ada1cbd2d90c3e151432481c90c82062c9658105021602340188137072e135c132842d107a027c2d893971af913de06e804089df149476a404b80960cb226bc42d289e16bc2d8883d05cd12ce15282fc866b151418b944e85db035c27c42c385860d1215bc69d0ee6249a148c3a929c90a3e1ad84b2850b1eb41474229811a05d4110c04103fb008427741818a720a420b4c62b1bcd0456161808e805f005408a891b005d04ae93090ac805f00bc6f0403b8a7a103c9bd402f8302070c01d84a7022a14cc31b80150c2e00bc0fe810f04f605a43da812b045100be6dc8ccb002a045401d8181121e08846f383cd050a35b4a0489d513ae45b44d8897b056e00bc75b85d90f06360a017c4a70a6618dc703802f12b203c470a8229254e0f7437481bf0f7e500c3b39380856f387474c8eb1074e166475b4285894e18dc30b88d5031a14cc11dc0910efa0cd2110c01512320452108c3c10122038c3be8667206d06066dc803b002a045417081c1121e166c0c086790be234ea0c0c1810229071e218950682d310c43dd81e88257173c176403b9bc2332c00a81151b72071c01d812b079a198201dc9191ba60f0448781c10b360a0431b86170a42379c46882210a6e378c69d8b35031218cc01d8d9707460d7ca399175068250d44ea89d713b603d407987910f1a45b44d589b9132a250c958865f107e211c2c485870b1a25d44cb81690422355415b823b04920cba01dcde30316))))) (q (q (q (ReplayFast.packedGroup 6 0x36440358dbe858b031405f82c51baa53344ea916d061a369c19f802f061e53344ea916d0cd2154c18b8dd8861b0c34187c1c11a710c3666494cd13aa45b48b883a90c6645d4245944d256227e40788d8102b220f43c58a8d04260ac415dc22f04934b640188507000d031605f8dd71bd2333c06281c11a7d03166f98dbd168a122c2fa40bf817e37746948df51bf646b466a40bf861a0aec05f83251bb502fe05f826d1b6d02fe46883cd07520b146ea8b2d1a3a33240c3861125d235aca6694c3048e27544eb88090e9a1d148b6897b0332066c09c80bf018a34e40c6830f1b0251646e9862f09fe29dc47f8dd90da61fdc035858d1b2a09244ae430fa6e245ec6e940c587521844a6689d712f6066c05f80c5033227548b69171079a091c3a2874d298618cc18785db22e90aee15d8dd6864f010c9cc430d861a37546ed8db71bba34746d394cd13aa275c8b6833f016e374a186c30d1b8636cc6fa86871bf50c3615d830d064b3704669860f1a4d0c3613682c58ea618341e68246857736f4667860f1a450a169d68d2684db33148d68d18849b058c6dc8de10c1a0ea49c5863e83fb37a46f684851b7507c61998ce8814b208c41980a4810f0af403283b7010d06ee1b382bd031a07c42c5824f2722208405241b591a20f5c9cb923b109621440dd404386ce1202002c3b7031a0f741b382bd0e5e514418093932722001402181b48133219c19380990cc24caa0f8c18d0b160d9c032935c83df0edc752414f829e4f22043d17712f64f0a032c8d7076e3a9412683df057a06349c981f103de0194054932b010e136a057c77911d21da405782c50149012e15e83dd031a0d1412683b72726012a0ddc2bb0b0906d62ba90c0820b0d9c15e83dd131e4f140b9816d015202340fe40b1a5b2187c0dd81b70216041404680310a0d012e1b3882b2722514402180a9131d00a642293968017002c0108029071e2434158402980420ac40258db7001602c41428029121a37646d38ddb078e1abc00b8d948017012c6db8ddd079a06d40108cc91ad60e941f689d513ae27748b6897b134e53ac869883d1a3a09b46eb855d0b6218f42a2800b0b4909b60258ddd036a00846b58db7074a0f341f689d522da02c432489171bb20c941368da6836b012c6db83cd0c560e3c6ed83a91992122414882511bae14946ec81b51b8909461d483cd0c56544c12883f513ae45b48bb830d29d509b6a2c81c882eb1824a86404ba53e02c402585170a3e108c7d08cc68097008494f80b100961a0c158404b81624a7ca2c826d009605d41e98df50cda370a1e9d29f0162012ca2c826d02ea033408786070c92539c11b8dbd1b4628a44bb8757094a125a0bac60719aa18ac3288a33128e1474662404b84da4a7c05892cb02ea5164087802107c2181c3248cbd1ae235946bb83d3092e08dc95a878b1466211c9c489471ae612bc10694b11ace00942b283ef1aea358c1a7882b283e012a136c0b1253e51643038fa10d121a3c066826d0d26539c6fd8db3078e245ca048be727ed1a4e6e18db5046e28b44b185bf1a9d1a3e3038cd529ce3312344d459004232f46b28d77046e28cc4a38d672572351a28ec51d19851a1e1e380248d071eb408787f328391a061d294a906fa033a16ac3a505a919e61e694088ce70f6c90c451d878e5022263c51d0eae1372133c51d0a3e33aa067d15d019e099a252c78b098e12949c4426d8c0e09b2330c6eb100117163e784b58ea61d5c6ba403d8aa6002e46a82f9095e18740c584b5087210ec005803c8aa745b48b8863d1f7a513495885fb0aa500760c5861f066a0be425a8175095e007222ac05908a910962538424866b171c19a427784ee368a10fc5d3043d01462e2805080fb0f8c03e446f8a4e11ba265c9bb09950be60c5948c800b0be40024379831a0de2038c6dd00e1196646c86a08b9b0cdca4c4341804200ba112c3b5044909961e5834084b70ec412d417791aa0634a4684af0c7a05dc13292be8a73375c2948cc88847147428f8cce882b18241d48422871324246b3414787b2051a0dac5cd0711051e217863d22e245b40da81b301e205640a38a370f164ca42d743898a8a18f421785390e4649c4a478499082a0e2404e91608c7f1d4c2f345ed8c16181c702403d806200f22f2c3c90bd916f651989470b350a1e3a9841e84db16f4484875d0bca0a1a132c10b0c4a23542a28031096a0994136803c8bdb1d7420f459b879250222cbc359064a459c27bc3a5152d13be6d188471b7d13969848dfa8523182414844d79b6e35f45108dc080930124943404b81fa0cb2024c0490095132e92881a281630084153401d8162007225ed12522a10bae30382ea896b236ca18429391ae0a4a256c07b23c9127e46a861d2311125631f93bc88ff35646a485031abd115651c85690b8110b669792b11b19013e24c84a1009e413a212c5310ab64e02016c02d1be5100633f8688878b165c2654393882a127a1c6c5ff27a600021b6c6090c0e3aba199c5290a3e3ab2189c46908ba4162175c51d09cd0ade24c804f09410a3e0aa808e82f317b497c417182f205c406d4275878e35ea138c5290719094e0f8882f0e424bc2110c7ab060508764eb8490840f15142e39146805318fc01441f5883a038427241b9894e14d428441818b9a14d431e842f0e46) (q (ReplayFast.packedGroup 6 0x6340d581fd20d2447c05684550022435c1698231274e352a092c7090249088e6df8d25062a33420fed1392292117c83441af9b6a346c6e8860f198d06ae1b9867306e1057628c8521198d056e12583db058504963828d5a81fb37e41b18d5e81eb35f46c480c786c6352203eccc71b6a0c5468d4025921e003601288d700fa376c6f98dc11bda00344898df719a6031c6a180f51aea12d434080fc81eb03d46c58123862a03f60e08d2681eb06340e0816b1a4e367c9d1835f1c35031e6f98cd31bb614844898df7018e35d425a83ff13b6250c26e8d5c818f334c6ed8df307964eb4693818b0a42244c6fb83bd018e362c07b80f5002a18c41f483631ab903d607b83cb122637dc24a88770f1603d41398d5c81eb27544ed9171128606bc3e681590e0a0afc6e740c787be235c125816b0f7a15e41ce8d9f244a00541d182a3011318c412a400d9b8237cc6d883c71bb6334c9d68d2707a6334c6ed85211b620f1c0068d75096a0e9406694090ce227544eb89db1b1625c44d589630f7a15e448983e30c96047441e8df704860e0c078835905460804190400d9b620f1c6ed8cd3275a349c2908b550112362c07b89131bee0d641f7896505c60fa44ea89d713b602f406380c1001a178c8b889b1128606bc9d4865f0f26056c2be858f0b12210c15c87fb0b2a41446cf4089877a18646d883c703260b144b887bd0af2244c117883d1bee0d641f7867713b603c40868963023a02f40d580fd130d01f6012808900fa37a46ea81fd1542251c17d8d85263218343a982891b5501f6044807d0049003e092800e817f0f24167408790220d7c84a407d817e375c664812300fa360417d83c913aa275c8b8815d1a7209344898dd90382347404380f482bb03dc38f81af1ba6056443b82d680fb02fc09189131bb20f7c6eb8cc911ae01f46b592e91a3a0c3c1e583ff2926275c6ca89ab077101f64898dd90c72235c03e8d39031a07040b58d1d01eb06146ca407d84960f7c59683a907960fb44ea89d713b245c44bd89410f7a15e41ce883d1ba6354c318870706c6529c0d9889d01e203d40ae880910220a8c0078d9500fa0ce49218d1c824702fc6eb8cc9055e048c69c8223049b35ac974823f83823472111c12326b234e2091c3a91b4e0f1c1f689d713aa25c48b881ad25f6374c0918d81062217640758809122637643578d9522f6054c05b8d1c824745dc6d383c70c720ea446b87bd0af2244c6ec83590c26170c05b8d1d0316048c0c98d6b0eaa524c4708d951012059a0c9c18b077a04a2091c83d0cee12b41e240bf91ae02fc66793091ae2048c6d683df122637c40c98d3f047e06340e0816b1a46366c89693a283274c246b8860d07520f2c2028d9b057a064c8c88d87062a0c440758d230c6220240a9917b1bc1064e0c581928247048c1118d3e847f361c18a81c11a45088e1e381c103274eb469141238246244c6f84123878e18341d483592a4e18044ea8809102245c46cd92fb1bc245ec18d81531a4502fe1d489a5153e2a841f8894705f602fc0918223032634bc65f93a3046b070468942238752269454f83f1044632e465e915d038232da111c3a9134a2a7c1f893a3261234440d4c1c11a59064e48980bf03264d6465c419384960ea44d28aa1128e2a7c1f888d727460fbc1e1858b076e3a940c58d0c8247048c1d489a5153e0fc43a9860d0382091c1e38cc32746345a091c6871a6502fe3a9860d085502260128dbb1b6e36f41368dbd1b6e1d4c3068cc50a42064c6b380bf0382244c69a8dbf011235f407b836b06ee02f43c58495002a1c7c4c29177024502261de852103161d4c46b824b0ce63644a388a9d128602220c9cdb7198a14843a9860d11ea03341d989091442244c18489ff14ca450c54e8dbf0e6e1bdc38387050f42258c530811d0242254c02f92ae817f064c8f083bd1b4636f466285210ea6183405f8d7d06d602f4a8a8139122636fc8288d9104ee1022091d47120a2364205fcda307a20ef40c588d707c604a405f89710f7a15e4489883d1b7e08bc12583bd1b4614840c587530c1a353c1b8835b0e0e19dc53284d9021a0ebc4048d91029e048a05fc5210ea6298c4898dbf011313746a74025817e02246f78dc31bba37d46fd8025079603160e08d44811302fc062824d1bb637046f6833507a6334c29083cd011235d425a80cd2812275c4ed89ab12c6250c13081210b8a08d46ae408999a645bc6c583db079a062c1de824b03ca357413789d513b645c48b69461132a250ca2692b113f2080410a82970532056441e81a90e861f0c9d88009011237dc4228363005e08fc15f80931b9d0226100806b1b3e0d7411f80890126373c2ea87210a6e12848088223223d06a641e815904961f3c26e87091bee373c03585d50a6e0afc6cf94b5002a0d740d48581223909be139826f1bee01ac6cf43359b820cd41e9c1c11a850cd66d88163005e36c419282c593aa0aee95c8d5c849b031405f8193058a36ec15d91e11b6e368c126832514c60f4c5568989289a05643a983351b7e328c2c88db487a74ac441e831d09dd0cce29b81da864b45c48b68317a89a4ac40ac830d907a0b5a15dcdb7032647841588cc522de35f40c58d4f057614843a98a63152a1374a38830c857733148b78d7d04960f6c8b89461289a084c0ac82ba861b) (ReplayFast.packedGroup 6 0x35741ab8db0802700440068025123a004a01ec61112fd004e0098d531b6e35ac66483a5122a37746ec836304e6460c4eb8dd312f600f468e92f31236376a01ec6351b6e37646a989151bba09cc4ea85c30a8a4b7c1874013923a00f46b38cc5019a24546e1891b1b820ecc3ae89090a762a5454e8963135a098c8b68dbf198a0df427f802f1a9e16fc6da80131f4234d201ec91d122a246c01e8d77197a35d41e6804f05022c042fa81a8807b246c48a80bf019e030c1e6803d29524c2469340cf9bee4c2466840c3879a502c27f802f079a50244ea89d713b645dc4b1890919a635742df8dcf0a8207046a18633028d02fe2728cd4809f4eb4688403d879a52a465b40258022003448a80251b6e35ac6c08cc91bba00f468e891b26ae376a01eccc9061e10a46b54025922a00946be8d611b1a32fc1e693091b1600f4a548d12807b070401e89191b1100f66978d7d1b1a0f341ff89d522e245b4a26842d09fe013a012c915004a359c6e18cc5048a246c6e083b30eba158c06789a91a3245c40e0933f1a69009648a8025018602fc01e40c3817e35dc65e848b0351009601283c90186246c14240258382245406b8d771aea009448c8d72804b34b465e933f22e2275401240d7922a030c1d2891b1bf611c46a140c39236334a023c91d1bb1004602380111b76375400682a51ade03fc6ab83a5122237bc1e6835d03c20f9c4eb89ab199a4f0448b8dec808f00446dd8dd5001a36140238ded01ae04846c28dab122237bc07f83a90c1a0f241a882b50aca189c4ea89d7102a203c8b68971073245dc19f883d0bce377c3a4831d0b8e3484a4b822729ae056409e813b0186074418f41219b7602fc6b78ccd062a02c469040ff9b3202cc66640f387920d4415a866b09ed035e6c28dbb1a7a24446f7848b199902fe30680be808f004448b800c802336ec6ea800d199a00440238ded26120a946b74047802236ec6f5800d199a02cc6cc835f039224346f783cd063251cc6ef89d512e251646d582b5108e4fca008cdbb1bd6375466680b31b320d7c1d18d8507920f9c4eb91770022514c6f64011801a33340598d991b760e8c6c283c91bd60d7c1f389d5121a37bc008832b1b5500466dd8deb1baa003466680b31b320e8c6c283c906be0f9c4eb897b03ee34844ea9171002234f44868def22da4f340bb8dde8023003499f890d1bdd00360088dd51bd200346dd8ccd0396072491180b30a4236641d180d7110e242c6f783cd07da275c4ed89ab12ee258c4a180471ade03cc6c283e1021e092c96581d7068a05640998dab09e2198c34e82010e864c3c15140f38746242c6f783cd07da27548b69371037a377a023c5210eae03343e587cf0892131413081e3023a04843c8804708c2017c07f40d7802236ec666800d039637a46ea81c9124e37ac5dc88d501660f046cc83a306be03cc6b783ef13b6250c4b1852126b2361432b8793016236ac092832d017a037406b92a501e2136c10681591bbe212433741258166366415a852106be0fbc4ed89430cbe275c4dc83a3167a04e416e8809101a1a742c3874325b2052c52187cf09ba328c04a8ffd072103ce1f789db1286275c4d586470a421d5c066864b0f960e144b240b98e86512a038c2bd060d012638387051aa1004600882b0807b344418a8cbc804b09cc6a3401180220aba009c63322da051c27f802e802300340088ccf123235646de890f1bea0f346eb8df104e64eb44ea8d2322e245b40e084ff1a7e0c5c6f04011801a2464125800d077e243c46a80111b6e37746a98cc91bb20f3413983630e0e27548b6897109fe374c0098d390aa613d4217804903161cb46e281ab0171004e125818d07c2516496583451b4e05641598492802300341df890f04960a0430b88d50022062c0e081ab004a36fc6628dc31a9e34d42908707007a0c2c0b58d9106c203cc009872d27de1c9c22085370862441c038911681e7199c88f403d9b7e13bc6d192b106b62aa4555894112861302012c8d5077e092c0c581ab0382243c30b8025079a03cc290803d1a8234ac09282730e0e27544ed89d922da250c4a084ff0f9a1374260802f11ee1d0c34e8809114616c4199872d1a6e02ac05cc09320a900f61df890f03822354125818b0356185c01283cd0c6602e4117803d02d60f0c6ce83ef07462754132840d02b2084c124403d9ab636bc0b192b9005e00f44ea40b98c2e0efc487818b0382009446a824b079a049405c83ee824b0d8c1e18359024903ce1e68cd1197232ec13980b993aa45c48b6944d09fe4ac4027c159061a00ba012c281077e095c46a8b5d1bf2351466a8d5f01fa09cc3838189079614844eb89db13b2250c4a084dd0f9a197c26087470da61e8452c8a610b0e234c42187f91b6605ac6d083a3125e23cc07980c112c9004600680250022246430b865b0cce1994027815d0496070c1f093ef21ba4f72027c24b038606341f08345077e085c05c8779009e4b2c099810f07c206bc21782a3066e4fd205cc3bf0b820efc46a84172896429c8e880b925c5085e12583bf0932128c03c91ef042e452c13f88e90ae106be1f0818d03464b2c217947503ca4fd20aec3bf0ef21ad42e041258ce63532008c011055d02b66e18d29062a3352008c9190e5a05740d781250156092c48c83bf0c2e235433386650386))) (q (ReplayFast.packedGroup 6 0x5243b7800b011a0ab429a938f0faa0592056c8552569027e28f94e680fb0f3430482910a3e0ea431483ed01d6107c4ea916d0d4e29dc47f884b0961011e023818d02ce027c6bc807d068211cc02586291b0235ec96d8a2722da0cfc4858d8c80fb32fc2948d61121619b46c68d810c560f3483794091a262754253916d093e47ec03e94ea813f059c02387c1013e02b466084731992108c30384e712163352056c1671216059c04f83bf008e02b46d081cf04e102b61a0862908e602e46ee92db015a28cc4a3827d07dd02e63e0864909da09c4302874301fd027e0b380471216027c66a8cbd0c560dfa04fc0b9013e368205cc0b904e235dc122867104b602f48288d2882cf011c3248167197e330466983c90c1254341438cbd25ee33220b3c0470a52059c6c58d79012e36340b58d61068206ec13a909e82d7025c6c686092a1a1aa403a83c70c520d3c6bd8203005d059e29483c902ce367c304950d213e0d046b14167879214a40b383410c52427c0b5838f09da19446fd8a330376251c01283ee82d70f24294909f0c5205d41fc83a702d505d6305816ba5ea349a0b3c3c90a5219240b5800b071e0e6c314909f02ce0fe20b5c3c902d605d4294864902ee0e6c84f8d750b3627744d3855d26c620c41bc945682ef0f240b5829302eb37ec0ba8d7682d718ac0fc843702cf0e946ba409f8a5218ac96084370e860e8484d4047813e011c6cd8d871be60f240b38dd70016108c303802f0c52242c84e8df5074a38046b88855009636b20b3c82b0776333c23986a51ae21d0c122867104b602f48288d22808f245c0c68cd31b3e362c1e489111bf6011c01588311a4e0014305897f1ae9011e6698db102ce376c005838f0a3e011c700416782ce0cfc55789470575059e01781810b4104fe305868c826314d404681651eb649943b681a2813f04fc1d4860911ba19240988d9b199e361c04f82fb07920e6c84f89d70c521454211852522ee05ac2ee413191ba192448881671af232fc6c6809f073604c43158609046e4b0c3288d810b6216cc28a8d7f005602ec689416782ce33040bb8189a5aa28ca0bbc64911ba027c1cd83671222335430492c30b62140439188312a42232a0b3c3c912220ea430482fb13ae27748bb89a702ce368411b840729ca36542d885150a4a0cc46c941678b4e202400282a6827f04fc1d48609199e361c6d682fb079e275c4ee9177134e059c314909f0c9e1454211852502d716c46eb83311b95059e1a082ac827f244409f83a90c1235ec6618db305f6539420389d70a2a149428f85b122ee36941988da6827f244409f8d8d161205741ab8d4882bb18ac1e383a90c12453ca068601286a1a9c4ea873322da53ac3fb88530b7504fe1e3815d027e0d5c6af816b0b4e101c40485b102ce351a0b5c34110aa29da0b3c34f0b3627548b694eb107a1fbc465413f878e0ea4304940d0c0227544eb880922da26ac09f833f06820a9a09fd14f0e86182409f80ad1a52377416894d6827f335409f8d770682260c84f851f1bb904fe3228cd5075223743248a21048a377429a84a70ede188c94d80bd01b209740ef813f0046042c0b2850b073610cc84f85251ba105963118641094e023494d850b0876018a0aecd8f02ba366c01b83a9281a27548b689dd134e059c1a0816482cf0cfc6d041658c1223743248da11982358c19f823729ce0e6c6ca85250302364a0aec9111b35053616689d6828f1d0c845413d84be275a092c125027704ec18981fc8277115c231846520b904ce83490ef08a2417a092d4f520cd048e041817c815303c405484da8243107427140ffa9da249a07ac5b70acd035e1d4835104be0bba052c61d0b82029412793ae81970f7ca4040c586be2202061c1d303aa0cba03ecd7b10aa360a023cdb110aa3792009cd89108a360a008cdf7108a3792006c00d00260a940084037806e0d5c90540379a9a0d746c740118022003401b891b1bb636040238cc91b6e0f2417d89d513ae45b448a8ddd091613fc69c8dd3016e08fa01bc011001a004c01b891d00fa36fc48d8dc11a6a24546e18d7d07ae14ec31d818d198a18346a791e101964fac951897913021d0c8b68aa109fe26d42bd802f1b222024309854509a21fbc3ee92e50b8615bc1c6816524b236d405590f90e16024c821407d9b7e33146be83d501ee24546e18633267e102c4c48845155a00bc29d80c31b6a146c03e8d4e818717240ed40bf876a082a01bc011001a00dc009407d81260822027c1c11a5100de48e891b009e0f34061803701ea34bc65f831b046900de48d80c3006e44441114037817e246c061860d018a0bec4ea916d079a091c3a194c310120c5435784ff005e18d406b8d0d1a2a063429d85c309a215148bd92e5029a0594046800100fa00dc95f851b06e2448206bc1c102ce34c2062c3a919a232e465d81c106c632dc8c18219005d02fe48d80bf0187030c58485f51b15030e06183a90916334465d827306c627548c18325005d030e6698df71aba03dc1b1941a817f334c0918d42809f246c02780bf1b1234bc6a48cbf038209cc689867d13ad02fe48d80bf009f013c48a8d8c809f013c06280c2819f0d5c6d740c5875218341e58915062203ac6fc80ad0c622024408802f02ce3682061c91519a902fe48a80c50159013e48a8dfa804b) (q (ReplayFast.packedGroup 6 0x50e015864925ed00ae09f82cb0026053c005802b06ce0584a58402b829e04fc41886490396414401594c90596004c0a7800b027e20c41f094b10c3e41440a9814302ea0c120a7c14f056105d624194410ae5059630e818d0701009601683ef004a0ea4148816507d905ae227914482cf0b943794165878e36ca016c02d1b8505860b09050827f0a0c09f416182864b2a0a7c2cb273e004a0a4cdf71be247646ec4145884614e209fc2cb002607b4324892682630adc4f541278c9e53ec86a92db1bb10416304860b1a4d03fe97a8d2c81d7235c32193268173181c013400f801e06ca04fc03f25350266028800a811b00a4005406788263d42025c26703e1003e033800f033100a60c5805080274a7c002c005002635f200dc68b2765001600280131b21005e8c69239017a17e2002c0050036059400b8649039605dc494401b800a004c32481cb1216005c1f2864902ca008404c83410c524bd41c78cc51b8236f41028db70ca21d4c5148a2d22ee250c46f848f10121e2c23b93df0036053c046809527ea48d494140278b6a0602002c005002600a43248d19198a370c312804b1b7e009c2968dbd01fe1d0c13840278c5633140058db7005e181c28f85b5004e4f32025c62529da245c3a182711b7900a668c8cc51b82370c30481a51b7a012c6df809f0052005204fc0210171012e1eb8dc10c1233140258015013e36dc26b851f1ace4ad441e8855020a368a04fc09f0b664bac6da409f87ae027a025c00b27c605243b7804a813f15643c5876f031a4bac0008645083231f2025c641026100e60228dca805b0cfc6d14005802600146e18cc5005a192423c402d87ae18ac005860b0072375c6678de1005a147c83792b51ae221544228dad009637c201cc4ed09ce108c664402d9bae00b4667400580260a0c0638005018e00e404f802f1e8a28a44bd80eb21a63402075c83701223a2a04fc0c70072182c00a8f45144e28a4516916d12f645dc4cd8df519aa37ec1da918d27ce238c47280bd027220243a1837b28923744201846f08fd00e604f83bb106e024401780390c5203aa04fc0150b6637ec6e885310175001604f83d70c1600141dd8837012200bc01c85590f2a3a2201cc5b30bae087c6b4400587ae18ac468860b030e00540938559272e193c3cb87990f2a21144258855145245dc00283b50072238c134859c800b3a7478080051da5049e00a860b0b6216cc09384ed09ce14042618cd2824f37cc1ca8dca813f0f5c315860b013e03ac2ac90850f2a33ea075c645031a235490785490b6211b428a853120de140204fc3d70c56182c00a80eb0ab2027c84287951a0d03ae00a85b10b6603ac280839519a503ae315860b09da41bc6f984c31b95031e0c68051a51a000429880510b2102ee2d885b30176374204fc3d711a209141d8860b030e3d142ac93970072289c5148a330f2e21543ad832f12f609a40da8127033100a62da8028813b1e9c2538659013a00fc20d9044808f16f4213400590620012022c5d30661004e0228d79008a32fc0228047013e03ac1a08d890b6a008400980171b0e031c23a40138c9204fc6c680131b02181c173413f8c421df41fb80fe81d705946b094b11b1236341e6940913aa45b427f819f005d027e0228047013e03ac00b813f068218a4a5881750752361c8ec92f51b0104fe0b280eb81d60d0409f81611b1a16d41e68845256e4bd41b6413f8b6a3d145138a3322da251c11582731c7d03ae09f814502c203ac6c6413f9cfa182409f40eb879a0e9407586091b15058670581a91c190516305813f0472363209fce7d04a239fa04fc0471b120116022809f19810116023809f02c2367409f814506820b846ca851f2a0202c40224145808e027c0b0813f079205ac017862902ce358c0a28d9482cf011c04f816102ce04fa0b5c167001504fe6ce83c902d60d0431485b5027e34520b0c09f1982027c1e4804703560d040b081af036228cc4a382fb1b3d06be764841f213e1d0c28a851f142e3b0a0b0c629079205842da813f07f6384a0b0c62907923b2470885a7083e427c18a813f02c220243a185150a4a3b0c2d8813929e24e0475f41ab808e027ca588d9d1d0212444ee89a7035606c401781af055906c631485b50bd6367a0d7c00b0442188c25b41ab9b3e36840d4c60904a105ae68a83871ac5027e0b5809f008e52c40bb83c9055a2434296800b005e41246688cd51992211430392b68303211495b416b82d6027ca588177a89609e4828416b808e027ca5883c902ee002c01786290302512c01590510e8602f43388d6b02d635920c0cd731bb205161d28607028905dea5881678a5a0ab204fc047013e0f240b38341004218a48248cd119a610541b18cba82cf027c67294b1008e0f246688cd30c1203ae32483ed017227741cd89a729f5027e02394b101d6027c1e483410c5200840b38175868200ac97a8df71bb636c40b5c51f2a0503ae04f83c9017219241cd862901d6059e30483a90912177486a85b5002e37e20b2c017055903ae3248dfb002e24a204fc3c9013e0d0401092f5071e05946fb801105e5027e1e4864901720e6c075838f02ca376c04f8d7482cb427c12881b081d7192405c839b079200ac075860907520bec84f840713ae14542d88a6722ee0cc2075cdf71aea165c6d840b98016) (ReplayFast.packedGroup 6 0x141d782cb003a151411285c713ae451c11983ea812303d400e81271bf634a43058dc3079202446bb897f19a9024694f801d0c9202441fb820e81eb4a7c002818d01ea0ebc093811f0792182400e8cd50922277412389a70e86014409f802f0416374207ad29f003a049c6fd8cd511aa0014253811f036a03041d18531092203d46e84149934e0b62093c01d253e0014005802f0c52377466a86070a3e04dc6e1411f803a370a056c51f015903d626482d881e71ccc40a85ba81cb37dc6e68609075e134c09f40d3813200ba062ccd101723322009c0131b020d2c68940c185f200ba054c18b0355014e1d78609034900e600e8cd48043363400ec025003a4a7c002943f00a600e400e929f000a00846ca8cc126120a946b14053804200744868d9e8043009400e8d9b00a600e4010801d018202a4a1f81cc81830084324935a80a70084029801d05b650fc69840a99ac633043368d9480a7242c005802f007200740548d94807300746c840358c0e3652010c013003b52c40108911253e191c0c5802111ae187c00e802f10ca002c2a290bd091a171c072873d01a6169200ed29f0182007402980350042242c1d18629018a35c49848dd700720366a1f8d86807335c49848dd70c52182417d83c90332275c84f85b322ee145401c40c5a53e030400e8053006a18241d1852909761aa41fc8d6b287e3582029c03501820084485801d0c12192465e8ccf00ea54341a883c919864c6465f4035806a0304010890b003a062c6ba8df30cda376c0d58035253e030400e8021121637cc6ba866d1bb618a40628035253e030400e8021121637cc6ba866d1bb614a41d1849107f2276c2ef85e112c6250c1bc84a701e6014c6d840c5a87e362a060c02112224a7c010801d018201841a086090c5205143288a33128e03141fe8d58818b12ec1f7835d1aa5030601a83410c524a7c010890b003a01846f9852901361944519894707de0d746ae40358042242c669401d806a008494f88d7003900d601089111b7a008494f802f0c52242c01a8cc500c2030404ac6a91acd01861bc943f0c8e062c32c8177094e187c1f280e301624b6427489fb02ae02543bd876b0ab6020c030818302cd0306010890b1b81014e31185290c92074c3c587cb0e8613a406f8052806b36dc25d8dc0804352c494f8035004224341168dbf0016376401780a98c0e049a052ce0927463ab201ac0352961017e70183ad19cd014e05e80d90152047201ad29f0042243401a835f045a002c0a29501005d00d694f8021121a33146de80351ace08b40de8db70b6a017a01ac021253e08b494f82cb006a02c413b403580424a7c6db8cc5121a36f41a086070a52109c5168963144e25c42da8b1f014a4d646d18d7d056a212410483cf01ea0c8c0ac815f09b603c4952811f018200d2023c2e10559008602394b1018a0ebc30482cb00420d0410c862908d636fc94f80531bb2052428f82a50ca206240f140538c8e4b646df86492936052c0a78d8902c2064c4028052829f0f2424485dd1be2144453340c5808e03146c58df71b820d7c66983410b6a11d41528df2818b011c6e08df70792519c4ee89a70746334c1a082d9039e373c04d84e10209011e02394b1253e03146df8cd11ae64c246ec8623029e50fc6c4414f9b7e4c246ec8609079254341238df10e86144a062c047296211ac046802e808f03146e08df706be0fbc4eb89dd22ee269c0238d8b287e002c04d94fb029d011e6e08df706be35d41f789d722ee03141d194b10792011c005809b0362053a023c18b035637046fb835f19a60fbc4ee89a711ae011c16c85150a52373c2538df3032a06cc35840c59aea350c6fb8dc1074603140788cd31b82192416a8ddb0d6224a20e6c0251b3e358c6608d9b039a34c2111c39d0be5071e25386590a62071c2124221817a253a10cccc119a611ac6684217804a33020b4c62902d1084e9cf81c8841b1c8c29f829b081e174c1f9849900f2018c854816f2831082e31485250b661932104c35309a908166cd80971b3d080e04b8dac83f30e8c21b41f79b1210dc6f841f1801637840dd84bb1bc9049e0128127078653820f6cdb71afa0bac6de41e39b06362c2358d8883b7360c6be8d8d030235ea0eacd831afa363418c8d8883a7191c0658928834b49ac0d294cc83a30eb45148a351465073e1e481b0818b18b41e580c4815f519c8c58a70814b02bc1df80a4813b14d404e41bd801636e20dac645036906ce32281b2828b051400641bb8016374a09dc5b1027505de30d817682b7063c0ad409b871e0032045c633011500d601a809a836b08f423d41b3831a106207ac5b90a4618a43cd80f480bf147c3298a2d128628a44bb89ab019a1d5c26384c5207613e40f18ca300be4b720d8c6290b6a1a120d2c1a513a906be031837a8357014401741a9a1f6132c51b41a5a2e245b40cfc2ab2899067630d856f0ae2152420e805281eb0d5442480f483330094937859283030cfc8b3856480db01b433d4177831e152407541758aa2133a0b0c64703390096012929e82a70e246db414f9ba637944848d6c82871ebc18141278c52002c093413f894e079a015c3650c7a129c1474025827e00ac165801302860d0431482a5028a063403586490396187c828827929da0e3c3288a27146645b44a393590049)))) (q (q (ReplayFast.packedGroup 6 0x212c8bb88e301e62392022c01d00ea00440138db10302023400a401d804e01bc00a801d00520112029c20d1b490116009851f1b6d004601380750026062c022808b00221824073851f00a6005402881ba80a7004c03a804501160044304825101ce149428f802d0f82001404a8053273e00b46a0820d1a6d014e03a80450116014c00840958c120f34315800505022cb46b594092986107c53b89d5102a203c3a5885122da161c32a88fe802301d41e680270c5635d4a0489d513ba45b44d387d9004e004c03a82371bb6062c0528027002601d411b8ddb005a15dc16c80d30021022e009802700de0054005802d000a022c29281431b69022e0228d67163e009c0378015012e0ebc304802d0f8201d43158005050219440458a291a6a45dc95f8a7111c604240818dbf10120762037c097002611ac00e851f0a4a36dc0168dbf041a36d200ec045012e182403a862b0ca228a48bb8153004e009400e8d671a9e07fc0f0806e808b0014152802d804e01d4315800505020264016809f012a06041a8834103e201146f98b4502b902561018db0805b009c03a862b002600b404a40a580a20052016c0991b7a004c1a080750c56007429480970c121944513916d0059025e0138dc0808b009403a83cd008a27744d389d522da45c401380130316025c2ae85b100a200bc0cf82d91a86373c150895b06f5027e0128204812b370404a8dbc808b502402283ec804f0014013804b8d5a0bda01acd9d030236ba013c0750096004c005802f004e027c48b80051bb2181c28f94e7054a35ca013c3cd004a0c6401a8026813f004c005802f009601d401281450132027c3038d950302369a04fc3cd0c56009495a88551b5a11f46c740998562026494f404b8096027c296929e813f012c48b801300ea36dc11b8a291356002c01780251b22012c00280b906fa0dd41528d67019a353c0f0825c80974a7c002804b013b191417b404b804a36446de8013001600bc03a809d003a00b40258db6813b004c03a929f013236dc6b38237019a1d5c51489ab0892353a04cc1d7000901d6002801d05b6351404f8075273e37d203ac11f003a02746fd860905b63514012800501320d0400a8d7700ea51641194099823e004c294801d013a37ec30480251b4218a404c8650813b027c00e82db1a8a14b400e809f07820b6c6a28649013a00bc0b28926813b027c1e0801d002637d4294811f004a3684a858df9013a0b6410f8dd0813b007404e40999466251c04c409f803a370c00e8ddd0c0e004c00581690a3e194404eca33128e009404dcda101330fbc02fc35d1abd012e8488236808b0e8c6b14013803a335466283cd0096334c3048013068232f4a868045199d004e009804b19a6182400e8cd5198a0f3431582170aee017c65e950d199e32ec1ae8415229e14043ae820d1991017e662801d19aa085c0c08cc30096334c02f80b11971017e00e8cd5042e2ad400282810341012e00e801319aa33141e6862b000a012c65e82db1972245c667940913ba19144d382f725b63322025ccc5042e007466a8005054a12cc66481450c0e039a009c21703160264009802e808b00143d7818b1996002c01cc63d271e0086086809e802700e405d8cc4800b0014025929f0c8a01140c680af0042029404d8005008a004a002d29f00960114002818d003a363465f80991afa00bc0ea81db079a245c0588d8b1ac21824a618247080e4c24a7388090e8616cc6c085150a5e35fa025c0ad0042011494f8005015e012c052809d1b0e35f4082805e814b358468982391af9012e02285ed0095017e31583cd08f9012e3158045253e00140258651145225ec02f83cd08fa0292057c045197d02b601080451b0e011494f8cbf0a5200146be83cd0746039c14883ed0c0e362c4ee8d8111aa06d44d384a7018214c416c8d7e804301140104091a15a04fc20e8090813f06e429a8623094e0e340aa84390c06018c2a5809e808b0114a58409d803a192421a409b8a6a1dd404e813f03ea31f4048c0010365011694f818d013606ac0578091015a1824276929f000a0ebc46e809b094e0f5c315846b018a124409b89d513ae091c28a852522da45dc3a180e511fe011499e878b0002372c20e81b318f9031625386230c8a06346de8dbf0a6a02741068c7d000206cc06f8120815b026c94f818d0356026c94f80af012218ac00280ad074610dc18c849113ba269c16c80c50a5a37dc069c20d1b9d03160fb8df31b960f0410f40ad9b8214b40da8dbd0a62140c6da81491559026e94f80af0122001404d8609015a02c415340ad801600bc1eb862b015a060409b851f1b4d02b6005802f1b6e02b46d1409ba53e001404880af01ea031431589170136034a07ac00b005e0f5c31580b9063203d43038dd8817336dc05c8dbe81a737040698dda81eb37646df80d38a3e04da062c0910c564a7c00281ed028a0e8c21b81370c0e375a057d29f031a3314069929f012218ac00280af075e10dc66788dd059615dc10c8181198602c465e85e5080e3324106850081770c6466840afa53e02ec057802f001614b466940bb81220f5c94f80af19a614b448b80c4815f0244315929f000a33140fc8cce812300746e18127003a4a7c002809101ea34a430d8609079202bc0e88df9029e379c0b48f450ca2145405d414fa53e) (q (ReplayFast.packedGroup 6 0xbf40e540a38c6a172ca7c408f811e008405181e883774a9c00641b5a3da00320d9c0790b3d06c631a90bc81e7077407991190b06449a079c57f01e506ae1d382a88143028401241a98e8644ba0d2c0492291068629e90a8807b117401e4093812600f20cfc5270079066e22c803c8333119401e41898b6e00f20c3c4510079060e226803c82f7112c01e4177888e00f20b5c445007905a6221803c82bf11a401e415588ce00f20a9c4630079053e385803c8123186c04841478c86071a090c61d024100e63e88038828b246406f411980b210842ab84f281af0f1c06b40f5806a046203bc03500ed00de01b80f51a9d04f622b803c825704b40bd886d24a5028e2a780a2824b153c28283aa8243208c98f40e98256009601284a30079033e0d480a321f5033682380cd019e36fa066c36306b6368a053c0ad06a202ba03ec4a100fa00f204ec49d014e00f2023c00d008e027405c404781860a04023800c818702cc06f80af121a245c0528095017f0c64063802e816f186c30883b512f645dc05f819b247217ec0a3403d807a36d2046c55b13a1021e25385330c6e1ef42bc81e90a1e0434963403d810e3744046803d079202dc06181550019030e006808d038202dc01e80c3198e373c69b856d0e861d542998a171ad1030e046814f122a372a05bc90f011900f601e8d7e801f0fb44ea88cf030e030c308818513ae25ec8b8800f01cd00f601e80cd011900f607483cb016e04946638121007a346a090c12502420034046814f1226088a092c14f011a243c6e74121811a0484074c0871ba234dc09e808c816f35a40a780b71a36023431c800102a6003205bc1451a6e02340a7890f198e05141e580b7005e121c4ea89d722e225ec98a93a301e204940748ee2816f0234487808d122637341ce8da504d6275c05b8dce82a714cc0344145828a4d640a7c0871ba1051604680871d2204f6965810f0f7a15e43338954810f057c69b8153198e051404383cd011a18444bf814f1cf60bec18a813c829f057c0438145198e0f34308897f1c4a053c03a8e8e82bf021c6b4808d079a50244ea81c50019054e0a98d1a810f021c0a2c15f1b9d021e0a28d1b001a4bd404681451a3607041d48087198e053c75e8e29054a18cc1888e9e828b05146d281692a3e0bd20b4c00d13ae1554046416784d6275c0b0c555001905160a283a9079a02341f68161079a02344ea89d722da13fc0b2c0b7005d05160a781651b9a396c1d4815f029e02341b18273230605144eb4165810e053c6cd83b707520f341934087810e0e8c663814f1b9634dc1528633062235fa043c15f1b9e02340a783cd0382346c0438dcb02c324746e6415f829e023448d8dca82bb129c46a823a829f02343e0800d029e09ec15741559a3638641f6815d13ad053e0a781551a35053e00683cd011a0e9c1f6814f13a9010631d818d217a15142e182d70956476c20e804082bb15546e74155801a02340aa821102be05746b4415f82a602341088e25079a50244ea916d011a000431b84a705ee389c9b880c082bb0f340a4808c82ab373ca6689d5011a053c0a9c1c10119053e0e28d36829317c4a0441459dce02dc7764143941e0b7a09ec55f1d19049669b812187960ea40178631001a331c8ba801107da03c46bf89d50c6e14cc0e2932f0f7a3742050c0a1015601e424c411f811e036a032c8090272019200ac0c70029004e00e800d016602bc1d180ad121a245c05280950aca27540098213017104169cf82a680fb0414090811f024a4182010c615094e008203ad39f001901be037807d07ae01d2037c3cd079201ba09dc5350019031e063800c826f0f24122813d09ed04ce86f827e82571c9c9da872c824f0edc160882106010496090844d20d50486082811f08c6112c831411f88ce11940b54105826643bc2348453228101c61db807081eb00dc9348d9081e707ec88d40a781e60e5c05384be81e70e5c079845b0886418a079d05d089e44d2032c8d700ca0e2c0f7400f8c62003a073c3cb26e64c52072c09f25d2026206fc01d01150356299861502562742069c61521590336299800c818b096480740b18162072a002c0051a7902ee0028d6e817300146c240b3800a36ea057c0051b3102b60028daa814b00146f7409f800a37a204cc0051a41025e0028dec812b00146f5408d800a3722045c005199901f60028ea680eb001476c406f800a3ad2029c3b10b5501162e7857080731acc2d6403591b2236c004400d800a0032016c40f270223a42b54027804e12f489291291126456a013c809139a44948a9889922550096092813b004a07f422d913a804b119c97e40218c6e180a00ec0050165004e1aa832a802318c41884005800a52c2005c18b0f5e00e2002c0050026009403a8027005a00446cf86091b220f3400582a51ac6539ca61841f080e145429288090e8616c49768d92801701d401380250022367c3048d9104a200b43e0801300163654017930900f90046016802700ea062c0028011003a0114304806f054a022c28a8035002a1ebc8eb863d004100d60098075002200740228609000a00b403782a50116149412880250302014c01a408b8c561944a738a3301aa3592037c075003a011430483a3002200b43e08013000a0a04005802f03022c5c6d3851f046e536c7008a2910a2) (ReplayFast.packedGroup 6 0x18bc1e691690fb101c6061801c80d70034038806b01131384006406b80d60034311818b0112038ca4d86451ea22a9408c4089801a01c608282b080d7003429a81c100d6011c00e406b8382011c49240678a620032032c53301a5018680581552035017e2ea849a80a70e9c1d28d10809f186c00640458cce01f200ec04511ea00c4323800d094e50fc027800f122a1eac35882290a6a02cc04a80c7017206e408586ed0792022c21f801d015e06a49c0404f91ea00c43e08929001a50fc3e085330c2a0de408d40459b8223d40188df719a6025c0c6800d122a50fc0078d8b008a013c3a1814706f6150c6ba404f827e0032022c0970382349c1d3818d11ae0034024819f004250fc6c5849113b6250c3e6878b26564a9c0f4810b258d010e47a80311a8232e4021800f009e01240cf80450f1634d43e68a6b128e09cc6954045808a03c40dd8004809f01140788005001a0b7c21981c30b9e0fcc0d74045800a0114027890f1a8634d41d48d2f001a070c17d818b13ae051c4d5813f06f60884696404f808a001400687bd094e14f446b81c3246206542a38020808b010c47a8031001e001431c8d41005e235c0c48049008a1ef465c8043001e067c47a80311a820124002800d0c2a14cc04392a703d2031407540459972067c002800d1a5e129c29980450f164a9c0f4886300fe09644e891ed022205d48a440459a6a1f345318a6b1362251ca984043922a0012020c18f0269003e00780411be636f4006809f008a003c0208df31b7a027c00681c10085010604f800d0a6618dc30a80411ae2013c0c6815c809f013c0e14041999e013c691809f123237c446a8dbd001e0f34006897f281217644ea89d722da07144bd87d909fe34fc029883d1bc204e4020404f813e36f400783cd001a0b840e08d71029234fa022c0d11a7d010e2b08d22801f027c00f890f1be636f400780431a7d003e6f98dbd11ae0ea404f800d199e003c691932d13aa45c425380c10e3e039c08b8d86801f36f41e588f5006237c41d4809f265a275c0078164808723d40188df1013e070469181851b36333c1d4800d008636b402289d709220362022c61112f645dc97993e7277e01946b8404391ea00c46f8809f0382059c6914031803e244c0e4801f002f235c006818d0c8e00c448593591226025c05c80b305f6275c4bd917700c20de49078017013100c60188913017500c648989111216025c06f80af013e1d5405980310f7a02e417d813707920532018c00d011602cc4858097013e1d5407280df015e191c1f2847701964cac05680a7107a229406b84fb0cde19d412180b902b208041518103021200c40ce401f80be007c0de8dfa803f02246a280a5009e007c07089d6803f370c04d8dc3014a01140448d45038234a41d3805f028a37ec0c6801f1aee01ac1db8d8d0086087200fc05f028a37ec05280891a8a07046948611003e33546e1916500cd017e6fc8dc31abe01c46bb805f1bf633540448d45014a09cc4eb897b25e6013a038cdf900be37ec0228cd5011235146e180a5001a070469481851b42357c1b1827313ae276c4bd9177132a4f9c8c6857b027202f44048071067a077c049814f0481017e00f80891a8a017c033c10f1b19017e6e18cd500ce02246a280a5038234a41d3801f01e212444ed896300be0472033c0670a2a02246a280a5001a173c17f406799aa02940cf891b1be9011600f80891a8a043c6d9801f01e233546e18d8d008a019c6fa819f016e34a41d380c913ae276c4b1811d01c2017c6fd40e182c20292064cdc3014a0bec2f48dfb123237e205bc0891a8a0704052406781123514052804f1b66370c0bc8140808b36340448d451b86003405280451bf60ea40e084910abe34a2022c0a5001a14f46e183c70112351448c8df903820d64694805f035604e42e7804480bf3354052800d017a03244e8877d1aed007e0cb80b71bea007c6fd80a5001a017c29e8cd50112351431d861507ba06fc0e0817302da34a49748d7701b60384033401f814a007c6e1891901f9017e00f8dc30286017c6d0414381123514052863b034e065c95f81bf003e0d3c00682bd0285065e6e18197003d069e6e1801f011235141ee81979b6605e61ab8d5e8283370c1d38cd501123514052800d12364e7c6fd8d8d07920f9c4eb897b25e646346bb80bd0281007e05280891a8a003400f8d770cce05e46fd83bf034d05e66e180a50112351400681c1051634a205bc0a50cca199c6e180891a8a0704694891b123a37ec6fc80b713ae09cc6af40b7816e003200fccd5011235146e180a5003e246c6fd81c11d2634a200fc0a50cce37d46e18cd5074a02246a280a5001a19940e083ef1a52275c4ed80c925d225ec4a181971bf604e448c8df9008a01240cf801f0f9901162079437008a23a40bc4089835a070c0e68dfb011235dc170800c839b370c0448d77014a00341d4932d13ae18dc29985551a52062c50b949b01c61dec8f684e1023102260448d8d039a3352044c257056202940068dc3074a0bc46948637001651140448de6839b370c0e68dfb074a029400684910022275c6f3855500a2062c69441cd801a029431b81cd1b1a06b429582f71a51073646a8dc3074a003466a84a7062200442ec9165018234a20e3c4a70a664f4c48182be837b246448b800d0562))) (q (ReplayFast.packedGroup 6 0x1543d780270fc2221c9ba809b0019006e02a87af0d5a006c37180278372003200dc0550f5e04ec00d86ed004701f428681310155006e02f888700aa1ebc35680830276006c0228509042a49e41b880cd00b1006e02f88870d5a04ec02a87af0de210c421c843d015600040128047003613f401a90a7004e008c1b8401b8d5a04ec023867f004a046404c932f21f603e464b81c30ade414400d405f80ea01560068055013201ac03f805f010b000c6a7405f801a017c00683a70922275c00180951ab901fe00680031a91017e0018d0e80ab0a9c00689830385005e19480ab0866167c00b404d9b821d546b3404191b2153c010403582fa013c020400981c600dc004855b0951008e1ed8054800700d4001832926f2013403f843300f6017c01186bd0345008e0018035009a10f404f807f00f64de41948085007600dc10d95231e1e008c852405f80761ab432c805b008d0136356803500064de4253803700be10c42088413009a0abc158808f0d2247ac07a87ff058e047a047c0090ab64ec2026c003006a4de402f8431013e00ec01b84130822129c3f487dd043601ec05a9231000e00842a78125009a0a9a02fc001006a000c194803b006e016c023802100a210742a48a5d000e01ec2a380b5055e1fa410d4003806a00ec01b8f510366000c01d805b0049000e01d80371ea2000c04d4035807600dc0468091006a026c7a8809d03d6465c02f90d0806b016c04691bb007648c4048808d00fa1f5c35b86df0e5200d4209808f055d0276046803b006e3d448cb809c813f00d42088000810b027c475808500761ab432e8a25052e475a04fc08d01f6024201fc03f0099026e01b803b215901561b9834d06e100f601e805480db211400f404d80120134036403d8136054c01e409b813605ec09e9134813744e40b59140807b01540c3803d2261015602a91372266060c89d405580aa44fc0bb914880ab05a40cd9144800b015400240999236001202fc05f0009023e0478004810f021c0024097a3960012010c021000902562aa8004812709ec002409183d20012046c2df0009022e15f8004810724540024081867a001203dd2a7000901ce2e8800480e3173c002406f8b920012032c90f0009018648e800480af14f4002403b8a66001201cc667000900de30a80048047001425386370c2a106c0764019908a024a00ac0050a6618543bb85a28027001400980150c6e197400640138032001400a8013010a02042a285c30225004e00280230c6a005412581c103160bb401c8a25054a0a5c14a908d006e172c0a880db1232004a01bc005007200dc2e682d6806f092c01b403984961bbc90883db067221b443b8037868a00ea011c01500461534097812d032600dc90883db02b600e4436803b854a248201cc0050c6a0d1c2d485cb06e500de00286350dde1bc42d74015807201841528921000a0034152806100b600dc00a83bd0316235c31c812900ae51543bd84cf007603a2030c061031601440064061800a00e400a81c1005e0034018806102c6368c0688db080c334c469981811a69016e3328004806f001401b85cf015500de00a8037002a016a02ec00505be003202dc0050c6e0ef412581c10c32062c1b480ab11ce443ca0a853700e601e4285943b0a1a17fc017829d073e0b240794059805e05fc43f80f2808b1eec3794015802a00e6259800c802b005400cd49b0019005600a80dd00b2005e00b800c802b001400a806f0ba2247400c818b04960f6c1de81e503820114a1680390aae0dbc051925300f60a8c36f805d2736019201cc005002a22dc0c5824b07b60ef40f281c109a2494c03d82a30dbe017401c8060808b001437c85d1077a092c0e0818b00b6232c2b4804480b700142e883db03ca0cec0959339073e016c0418393000101be00a80190316092c1ed83bd03ca0d24435805d0019019600283bd0c32062c037827e80bb0014071808c8033001400a80190ba22314022c667014100660028557002a174408080190316092c1ed83bd03ca1864022806500ba01be31b90de80cb001412583bd02020704030d39b04fd011600283bd03822474200939b25c5006600280150316092c1de80e3003209fc022840f0aae000432d84ce808b038c00b403b800a18640c584cd01dd006600280e30c32064408084eb0ba217ba00ac005002a037402c81b4802f47b40024015800a0dcc006818b054a038c00c829f007607040a5804506921be409180150e5a00143328016808b0014071818b04960f6c1de81e50dce023201dc3db031605c4a128342803300141b983db04960a8c01d812d00324acc25581b10342000201dc3db022a0d0a00bc0450009005601d8004802700141de8619031618d42a285990265001604584df000a018400b8013003a029405680b301be02bc0c0801480c30184492892911ea00c2030c099039101560e085c9085e0d94085810f036e071c030806513a2035402a815680c315340894047808e0184807815f1e4101860cc81531e51011e0308f24802f01bc03881cb002e011c4944017802e01be00f80b301be01bc04a80bf015d01be006809b273e026c48b80970172026c48b80b10166037c937806f07da275c4ea916d040e00bc05280af017618bc47f86450a6a09143c58f5b04be1d0c048409b924a026602381ca8127) (q (ReplayFast.packedGroup 5 0x19400e4003800600140e1800d0052010a002c0390012003c41e8001000a00bc037801f006e00442178006802300140178001001e20f40454005800a01b4007c0031a6a000c002800f0f16003400f803b094e00040128d3b00320c641d383a51a6203fc686400f801e000c00f801128120fb4a6683a7001a34b46a182e11a19003e0078011879a007a007c9d522da23ec00f4007800e06dc02e4007800646542fe9279001e003469a81c3004e0f34170802b1a5a34bc33c801113a9000600d800500b60004007800d002e0124009900f03124a34017400389ea0034054800509ea003c0038089001a000c00a8065003e0f64a7e8aab136600846b380231afa01043ca925a8047012c0064021800a53f455789470cf2351a00ac4f5000e02240068067027e00b41bd807100c610cc00a8090800f13d40c58001001a00ec0238021000e021c004804b006d006e00493648027001400b81a48013221c002c00d0012006c01183e1021e0634049808d00f606f400284310f161ed40178033010a00d4018801307460ea46cf403584a601da019c0090036024c002802f021e01ec3c58023037a01ac018803300a6004a019c00f1a3237046b3804d0089008e004806b1a4a36fc00483a7001a008c6c4810f287e024c03d801f000a1e2c009802e80470024007800d1b7e0e9c0c6849113aa275c8b680951bee0144032802f26e2007a009c3cd270e18bc84740098012070a008c24500250026004800d05c2012c0034009801200dc00880091a810046004800d005200bc6fb8631001a002401983a9294e0044078807b0f7a3622009c79522da26c49b888fb051a00bc41e80f100de00f2004c00d0386002402780390026103c01f802d00f2018c04b816f0101004e0398039081e00d2004c1c30072231445588b700aa1c8438d80232936002400d8013024e0ba442b40558386013e01c8001008e008a00bc19f002d00460088016808f1ab40344045a542005a020c0f7002d001e00382ac806f001c490400f800e003a019c0850019005e01b800c802b001c25c92470069002e003803b094e0dec00a813f081e002c00b88e9024215c401980ce806f000c65d4017809e005a015c037005500fe02b8ff8807b019c0f94035893200f2016c07107e5009e02b8194804b019c9e94023800e0ac200dc007055d005e038802c80171df40f3400780b6018402f80070d5a026402a8083001a511400180f11c4639d47298e770bee492a003c05500ea006c35680550276009c0118017004a0034a2284a7020e04340e19231001610fc2098411000e010401f4017804e005c011c0550f5e04ec01140278d5a) (ReplayFast.packedGroup 0 0x3401d800100e2002401d80010006002c01b40038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43277 : (runProg 6 (evenMask 217) (s43277,get4 s43277 0) p43277).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h64 h72 h76 h80 h84 h88 h103 h106 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u128 (R u88 (R u80 Z1652 80) 88) 128)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s43277 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u113 Z2928 113),Z6580,(R u1 Z3 1)⟩,⟨Z936,Z3675,Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4418,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2326 109),Z5097,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z128 65),Z3049,Z7011,(R u65 Z128 65)⟩,⟨Z1148,Z3854,Z1148,Z1148⟩,⟨Z1853,Z4680,Z1853,Z1853⟩,⟨(R u113 Z2507 113),(R Z5432 u96 96),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3237,Z7543,(R Z326 u39 39)⟩,⟨Z1355,(R (R Z4061 u12 12) u76 76),Z1355,Z1355⟩,⟨(R u103 Z2020 103),(R (R Z4858 u72 72) u96 96),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2642,Z5869,Z2642,Z2642⟩⟩,⟨⟨(R Z562 u76 76),Z3458,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1476 29),Z4198,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2199,(R (R Z4970 u12 12) u76 76),Z2199,Z2199⟩,⟨Z2782,Z6244,Z2782,Z2782⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z2976,Z6640,(R u65 Z24 65)⟩,⟨(R Z986 u84 84),Z3739,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1761,Z4494,Z1761,Z1761⟩,⟨(R u109 Z2363 109),(R Z5198 u84 84),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z3077 u64 64),Z7065,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1193,Z3879,Z1193,Z1193⟩,⟨Z1869,Z4707,Z1869,Z1869⟩,⟨(R u49 Z2524 49),Z5527,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R u128 (R Z3312 u96 96) 128),Z7709,(R (R Z379 u16 16) u24 24)⟩,⟨Z1382,(R (R (R Z4078 u12 12) u76 76) u96 96),Z1382,Z1382⟩,⟨Z2046,(R (R Z4916 u12 12) u76 76),Z2046,Z2046⟩,⟨Z2668,Z5998,Z2668,Z2668⟩⟩,⟨⟨(R u80 Z710 80),Z3512,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1500,Z4243,Z1500,Z1500⟩,⟨Z2234,(R (R Z4990 u12 12) u76 76),Z2234,Z2234⟩,⟨(R Z2813 u39 39),Z6370,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3002,Z6704,(R u1 Z42 1)⟩,⟨(R Z1015 u24 24),Z3793,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1818,(R Z4542 u96 96),Z1818,Z1818⟩,⟨(R u109 Z2421 109),(R Z5340 u84 84),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z251,Z3094,Z7137,Z251⟩,⟨(R u93 Z1287 93),(R (R Z3986 u72 72) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1945,(R (R (R Z4738 u12 12) u72 72) u76 76),Z1945,Z1945⟩,⟨(R u113 Z2556 113),Z5621,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3333,Z7770,(R (R Z481 u12 12) u42 42)⟩,⟨Z1406,(R (R Z4103 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2073,(R (R Z4934 u12 12) u76 76),Z2073,Z2073⟩,⟨Z2731,Z6072,Z2731,Z2731⟩⟩,⟨⟨(R u80 Z807 80),Z3575,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1536 93),(R Z4278 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2268 u12 12) u42 42),(R (R (R Z5010 u12 12) u76 76) u96 96),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z2840,Z6424,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3029,Z6849,(R u1 Z90 1)⟩,⟨(R Z1118 u24 24),Z3825,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1834,Z4604,Z1834,Z1834⟩,⟨(R u128 Z2478 128),(R Z5381 u84 84),(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z292,(R Z3180 u64 64),Z7344,Z292⟩,⟨Z1333,(R Z4035 u72 72),Z1333,Z1333⟩,⟨Z1971,(R (R Z4790 u72 72) u84 84),Z1971,Z1971⟩,⟨(R u113 Z2603 113),Z5758,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z530,Z3393,Z530,Z530⟩,⟨Z1428,(R (R Z4119 u12 12) u76 76),Z1428,Z1428⟩,⟨(R u106 Z2177 106),(R (R Z4952 u12 12) u76 76),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2757,Z6140,Z2757,Z2757⟩⟩,⟨⟨Z894,Z3620,Z894,Z894⟩,⟨(R u93 Z1593 93),Z4346,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2301 45),(R (R Z5043 u12 12) u76 76),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u128 Z2877 128),Z6534,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z2946,Z6596,(R u1 Z7 1)⟩,⟨Z957,Z3716,Z957,Z957⟩,⟨Z1735,Z4435,Z1735,Z1735⟩,⟨(R u45 Z2332 45),Z5111,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z141,Z3054,Z7040,Z141⟩,⟨Z1167,Z3859,Z1167,Z1167⟩,⟨Z1857,Z4686,Z1857,Z1857⟩,⟨(R u113 Z2511 113),(R Z5460 u96 96),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z343,Z3263,Z7581,Z343⟩,⟨Z1359,(R (R Z4065 u12 12) u76 76),Z1359,Z1359⟩,⟨(R u103 Z2024 103),(R Z4902 u72 72),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2647,Z5960,Z2647,Z2647⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3465,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1485 93),Z4207,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2217,(R (R Z4976 u12 12) u76 76),Z2217,Z2217⟩,⟨Z2786,Z6268,Z2786,Z2786⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u106 Z2984 106),Z6660,(R u65 Z28 65)⟩,⟨Z993,Z3759,Z993,Z993⟩,⟨(R Z1788 u39 39),Z4502,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u45 Z2383 45),Z5237,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3082,Z7097,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u96 96),Z3883,(R (R u88 (R Z1249 u84 84) 88) u96 96),(R (R u88 (R Z1249 u84 84) 88) u96 96)⟩,⟨(R u109 Z1905 109),Z4716,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2528 49),Z5545,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z415 1),(R u128 (R Z3316 u96 96) 128),Z7720,(R u1 Z415 1)⟩,⟨Z1390,(R (R Z4083 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2050,(R (R Z4920 u12 12) u76 76),Z2050,Z2050⟩,⟨(R Z2677 u84 84),Z6006,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z715,Z3527,Z715,Z715⟩,⟨(R u29 Z1504 29),Z4251,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2238,(R (R Z4996 u12 12) u76 76),Z2238,Z2238⟩,⟨Z2820,Z6378,Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3009,Z6798,(R u65 Z62 65)⟩,⟨Z1065,Z3799,Z1065,Z1065⟩,⟨Z1822,Z4553,Z1822,Z1822⟩,⟨Z2435,(R Z5359 u84 84),Z2435,Z2435⟩⟩,⟨⟨Z261,Z3098,Z7143,Z261⟩,⟨Z1304,(R Z3999 u72 72),Z1304,Z1304⟩,⟨Z1950,(R (R (R Z4742 u12 12) u72 72) u76 76),Z1950,Z1950⟩,⟨Z2575,Z5650,Z2575,Z2575⟩⟩,⟨⟨Z491,Z3351,Z7797,Z491⟩,⟨Z1410,(R (R Z4107 u12 12) u76 76),Z1410,Z1410⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R (R Z4938 u12 12) u76 76) u84 84),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2742,Z6084,Z2742,Z2742⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),Z3586,(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨(R u29 Z1555 29),(R Z4300 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2273,(R (R Z5016 u12 12) u76 76),Z2273,Z2273⟩,⟨Z2852,Z6436,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3033,Z6857,(R u1 Z100 1)⟩,⟨(R u88 Z1124 88),Z3830,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1838,Z4610,Z1838,Z1838⟩,⟨(R u49 Z2490 49),(R Z5387 u84 84),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z296 u72 72),(R u128 Z3195 128),Z7390,(R Z296 u72 72)⟩,⟨Z1341,(R Z4040 u72 72),Z1341,Z1341⟩,⟨Z1975,(R Z4817 u72 72),Z1975,Z1975⟩,⟨(R u113 Z2613 113),Z5776,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z536 u12 12),Z3413,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),(R Z4146 u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,⟨(R u106 Z2182 106),(R (R Z4956 u12 12) u76 76),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2769,Z6184,Z2769,Z2769⟩⟩,⟨⟨Z906,Z3637,Z906,Z906⟩,⟨(R (R Z1628 u24 24) u64 64),Z4355,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2312 45),(R (R Z5047 u12 12) u76 76),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 (R u88 Z2881 88) 128),Z6541,(R u128 (R u88 Z2881 88) 128),(R u128 (R u88 Z2881 88) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2959,Z6608,(R u1 Z15 1)⟩,⟨Z962,Z3725,Z962,Z962⟩,⟨Z1750,Z4455,Z1750,Z1750⟩,⟨(R u45 Z2339 45),Z5124,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z153,Z3061,Z7057,Z153⟩,⟨(R u88 Z1177 88),Z3866,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1861,Z4692,Z1861,Z1861⟩,⟨(R u113 Z2515 113),Z5472,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z347 u72 72),(R u128 Z3295 128),Z7597,(R Z347 u72 72)⟩,⟨Z1369,(R (R Z4070 u12 12) u76 76),Z1369,Z1369⟩,⟨(R u103 Z2028 103),(R (R Z4906 u12 12) u76 76),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2651,Z5976,Z2651,Z2651⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3495,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1490 93),Z4219,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2223,(R (R (R Z4980 u12 12) u76 76) u96 96),Z2223,Z2223⟩,⟨Z2792,Z6284,Z2792,Z2792⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u106 Z2988 106),Z6676,(R u65 Z34 65)⟩,⟨Z1003,Z3763,Z1003,Z1003⟩,⟨(R u103 Z1797 103),(R Z4516 u96 96),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u45 Z2395 45),(R Z5314 u84 84),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3086,Z7101,(R u1 Z206 1)⟩,⟨(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u96 96),(R (R Z3899 u12 12) u76 76),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u96 96)⟩,⟨Z1924,Z4726,Z1924,Z1924⟩,⟨(R u49 Z2532 49),Z5574,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3320,Z7733,(R u65 Z441 65)⟩,⟨Z1394,(R (R Z4087 u12 12) u76 76),Z1394,Z1394⟩,⟨(R u103 Z2057 103),(R (R Z4924 u12 12) u76 76),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2681,Z6020,Z2681,Z2681⟩⟩,⟨⟨(R Z746 u16 16),Z3536,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1508 29),(R Z4258 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2242,(R (R Z5000 u12 12) u76 76),Z2242,Z2242⟩,⟨(R u103 Z2827 103),Z6392,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3016,Z6811,(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),Z3813,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1826,Z4575,Z1826,Z1826⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5363 u84 84) u96 96),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z268,(R u45 (R u29 Z3121 29) 45),Z7150,Z268⟩,⟨Z1317,(R Z4011 u72 72),Z1317,Z1317⟩,⟨Z1957,(R (R (R Z4748 u12 12) u72 72) u76 76),Z1957,Z1957⟩,⟨(R u49 Z2579 49),Z5671,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u106 Z503 106),Z3357,Z7820,(R u106 Z503 106)⟩,⟨Z1414,(R (R Z4111 u12 12) u76 76),Z1414,Z1414⟩,⟨(R u106 Z2164 106),(R (R (R Z4942 u12 12) u76 76) u84 84),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2747,Z6108,Z2747,Z2747⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3596,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1565 29),(R Z4308 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u106 Z2280 106),(R (R Z5020 u12 12) u76 76),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z2867,Z6500,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3038,Z6890,(R u1 Z104 1)⟩,⟨(R u88 Z1133 88),Z3843,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1845,Z4616,Z1845,Z1845⟩,⟨(R u49 Z2496 49),(R Z5407 u84 84),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z300,Z3202,Z7514,Z300⟩,⟨Z1346,(R (R Z4050 u12 12) u76 76),Z1346,Z1346⟩,⟨(R u103 Z2008 103),(R Z4837 u72 72),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u113 Z2617 113),Z5787,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z554,Z3424,Z554,Z554⟩,⟨(R (R (R Z1464 u76 76) u84 84) u96 96),Z4176,(R (R (R Z1464 u76 76) u84 84) u96 96),(R (R (R Z1464 u76 76) u84 84) u96 96)⟩,⟨(R u106 Z2186 106),(R (R Z4962 u12 12) u76 76),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z2774,Z6204,Z2774,Z2774⟩⟩,⟨⟨Z927,Z3644,Z927,Z927⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z4375,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2316 109),(R (R Z5051 u12 12) u76 76),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u88 Z2885 88),Z6552,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z2969 u42 42),Z6624,(R u65 Z20 65)⟩,⟨Z982,Z3732,Z982,Z982⟩,⟨Z1754,(R Z4470 u96 96),Z1754,Z1754⟩,⟨(R u109 Z2359 109),Z5155,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z164,Z3068,Z7061,Z164⟩,⟨(R u88 Z1181 88),Z3875,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1865,Z4698,Z1865,Z1865⟩,⟨(R u113 Z2519 113),Z5496,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z366,(R u128 Z3302 128),Z7698,Z366⟩,⟨Z1377,(R (R Z4074 u12 12) u76 76),Z1377,Z1377⟩,⟨Z2042,(R (R (R Z4910 u12 12) u76 76) u96 96),Z2042,Z2042⟩,⟨Z2660,Z5990,Z2660,Z2660⟩⟩,⟨⟨(R Z694 u16 16),Z3501,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1496 93),Z4238,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2230,(R (R Z4986 u12 12) u76 76),Z2230,Z2230⟩,⟨Z2805,Z6364,Z2805,Z2805⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u106 Z2992 106),Z6683,(R u1 Z38 1)⟩,⟨(R Z1010 u24 24),Z3769,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u103 Z1808 103),(R Z4534 u96 96),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u109 Z2411 109),(R Z5328 u84 84),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u65 Z227 65),(R u128 Z3090 128),Z7119,(R u65 Z227 65)⟩,⟨(R u29 Z1267 29),(R (R (R Z3975 u12 12) u72 72) u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1938,(R (R (R Z4734 u12 12) u72 72) u76 76),Z1938,Z1938⟩,⟨(R u113 Z2552 113),(R Z5607 u96 96),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z459,Z3326,Z7742,Z459⟩,⟨Z1401,(R (R Z4099 u12 12) u76 76),Z1401,Z1401⟩,⟨(R u103 Z2062 103),(R (R Z4928 u12 12) u76 76),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u113 Z2708 113),Z6052,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u80 Z756 80),Z3564,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1532 93),(R Z4274 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2259,(R (R (R Z5006 u12 12) u76 76) u96 96),Z2259,Z2259⟩,⟨Z2831,Z6414,Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3021,Z6840,(R u65 Z70 65)⟩,⟨Z1102,Z3820,Z1102,Z1102⟩,⟨Z1830,Z4598,Z1830,Z1830⟩,⟨(R u80 Z2470 80),(R Z5377 u84 84),(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨Z282,(R u109 (R u93 Z3150 93) 109),Z7285,Z282⟩,⟨Z1327,(R Z4026 u72 72),Z1327,Z1327⟩,⟨Z1965,(R Z4781 u72 72),Z1965,Z1965⟩,⟨(R u49 Z2589 49),(R Z5746 u96 96),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z512,Z3382,Z7835,Z512⟩,⟨Z1420,(R (R Z4115 u12 12) u76 76),Z1420,Z1420⟩,⟨(R u106 Z2173 106),(R (R (R Z4948 u12 12) u76 76) u84 84),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2751,Z6132,Z2751,Z2751⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3616,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1569 29),Z4315,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2297 45),(R (R Z5026 u12 12) u76 76),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2872,Z6516,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3045,Z6960,(R u65 Z118 65)⟩,⟨(R u88 Z1137 88),Z3849,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1849,Z4674,Z1849,Z1849⟩,⟨(R u49 Z2502 49),(R Z5417 u84 84),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z314,Z3229,Z7539,Z314⟩,⟨Z1350,(R (R Z4055 u12 12) u76 76),Z1350,Z1350⟩,⟨(R u103 Z2013 103),(R Z4848 u72 72),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2636,Z5811,Z2636,Z2636⟩⟩,⟨⟨Z558,Z3451,Z558,Z558⟩,⟨(R u29 Z1471 29),Z4186,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2193,(R (R Z4966 u12 12) u76 76),Z2193,Z2193⟩,⟨Z2778,Z6220,Z2778,Z2778⟩⟩,⟨⟨(R Z931 u84 84),Z3651,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4399,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2320 109),(R (R Z5055 u12 12) u76 76),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u49 Z2908 49),Z6570,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u113 Z2933 113),Z6584,(R u1 Z4 1)⟩,⟨Z941,Z3677,Z941,Z941⟩,⟨Z1712,Z4423,Z1712,Z1712⟩,⟨(R u109 Z2328 109),(R Z5104 u96 96),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z129 65),Z3050,Z7022,(R u65 Z129 65)⟩,⟨Z1160,Z3855,Z1160,Z1160⟩,⟨Z1854,Z4681,Z1854,Z1854⟩,⟨(R u113 Z2508 113),Z5434,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z340,(R u128 Z3242 128),Z7544,Z340⟩,⟨Z1356,(R (R Z4062 u12 12) u76 76),Z1356,Z1356⟩,⟨(R u103 Z2021 103),(R Z4874 u72 72),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2644,Z5874,Z2644,Z2644⟩⟩,⟨⟨(R Z563 u76 76),Z3460,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1477 29),Z4199,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2209,(R (R Z4973 u12 12) u76 76),Z2209,Z2209⟩,⟨Z2783,Z6252,Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u106 Z2978 106),Z6644,(R u65 Z25 65)⟩,⟨Z988,Z3741,Z988,Z988⟩,⟨Z1765,Z4496,Z1765,Z1765⟩,⟨(R u109 Z2364 109),(R Z5205 u84 84),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z3078 u64 64),Z7066,(R (R Z189 u72 72) u76 76)⟩,⟨Z1200,Z3880,Z1200,Z1200⟩,⟨Z1870,Z4708,Z1870,Z1870⟩,⟨(R u49 Z2525 49),Z5531,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z406,(R u128 (R Z3313 u96 96) 128),Z7712,Z406⟩,⟨Z1383,(R (R (R Z4079 u12 12) u76 76) u96 96),Z1383,Z1383⟩,⟨Z2047,(R (R Z4917 u12 12) u76 76),Z2047,Z2047⟩,⟨Z2671,Z6000,Z2671,Z2671⟩⟩,⟨⟨(R u80 Z711 80),Z3519,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1501 29),Z4246,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2235,(R (R (R Z4991 u12 12) u76 76) u96 96),Z2235,Z2235⟩,⟨(R u103 Z2816 103),Z6371,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3003,Z6725,(R u1 Z43 1)⟩,⟨Z1042,Z3794,Z1042,Z1042⟩,⟨Z1819,(R Z4543 u96 96),Z1819,Z1819⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5342 u84 84),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z256,(R u128 Z3095 128),Z7139,Z256⟩,⟨(R u93 Z1292 93),(R Z3990 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1946,(R (R (R Z4739 u12 12) u72 72) u76 76),Z1946,Z1946⟩,⟨(R u113 Z2557 113),Z5622,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3335,Z7772,(R (R Z482 u12 12) u42 42)⟩,⟨Z1407,(R (R Z4104 u12 12) u76 76),Z1407,Z1407⟩,⟨(R Z2082 u72 72),(R (R Z4935 u12 12) u76 76),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2734,Z6074,Z2734,Z2734⟩⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),Z3581,(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨(R Z1552 u96 96),(R Z4280 u84 84),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u106 Z2269 106),(R (R (R Z5011 u12 12) u76 76) u96 96),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z2841,Z6426,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3030,Z6850,(R u1 Z91 1)⟩,⟨(R Z1119 u24 24),Z3826,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1835,Z4605,Z1835,Z1835⟩,⟨(R u80 Z2479 80),(R Z5384 u84 84),(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z293,(R Z3181 u64 64),Z7346,Z293⟩,⟨Z1335,(R Z4036 u72 72),Z1335,Z1335⟩,⟨Z1972,(R (R Z4794 u72 72) u84 84),Z1972,Z1972⟩,⟨(R u113 Z2604 113),Z5759,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z531,Z3395,Z531,Z531⟩,⟨Z1431,(R (R Z4120 u12 12) u76 76),Z1431,Z1431⟩,⟨(R u106 Z2178 106),(R (R Z4953 u12 12) u76 76),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2763,Z6148,Z2763,Z2763⟩⟩,⟨⟨Z901,Z3632,Z901,Z901⟩,⟨(R u93 Z1594 93),Z4347,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2302 45),(R (R Z5044 u12 12) u76 76),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2878,Z6536,Z2878,Z2878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2947,Z6602,(R u1 Z9 1)⟩,⟨Z958,Z3718,Z958,Z958⟩,⟨(R Z1736 u42 42),Z4446,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u45 Z2333 45),Z5113,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z147,Z3055,Z7045,Z147⟩,⟨(R Z1169 u24 24),Z3860,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1858,Z4688,Z1858,Z1858⟩,⟨(R u113 Z2512 113),(R Z5463 u96 96),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u103 Z344 103),(R u128 Z3291 128),Z7582,(R u103 Z344 103)⟩,⟨Z1360,(R (R Z4066 u12 12) u76 76),Z1360,Z1360⟩,⟨(R u103 Z2025 103),(R Z4903 u72 72),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2648,Z5964,Z2648,Z2648⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3488,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),(R Z4210 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2219,(R (R Z4977 u12 12) u76 76),Z2219,Z2219⟩,⟨Z2787,Z6272,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2985,Z6662,(R u65 Z29 65)⟩,⟨Z997,Z3760,Z997,Z997⟩,⟨Z1789,Z4506,Z1789,Z1789⟩,⟨(R u45 Z2385 45),Z5274,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R u128 Z3083 128),Z7098,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),Z3884,(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨(R u109 Z1906 109),Z4719,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2529 49),Z5548,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3317,Z7721,(R u1 Z420 1)⟩,⟨Z1391,(R (R Z4084 u12 12) u76 76),Z1391,Z1391⟩,⟨(R Z2051 u39 39),(R (R (R Z4921 u12 12) u76 76) u84 84),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2678 u84 84),Z6008,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z722,Z3528,Z722,Z722⟩,⟨(R u29 Z1505 29),Z4252,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2239,(R (R Z4997 u12 12) u76 76),Z2239,Z2239⟩,⟨(R u103 Z2821 103),Z6380,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3011,Z6800,(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),Z3800,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1823,Z4555,Z1823,Z1823⟩,⟨(R Z2456 u64 64),(R Z5360 u84 84),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z262,Z3102,Z7145,Z262⟩,⟨Z1307,(R Z4002 u72 72),Z1307,Z1307⟩,⟨Z1951,(R (R (R Z4745 u12 12) u72 72) u76 76),Z1951,Z1951⟩,⟨(R u49 Z2576 49),(R Z5653 u96 96),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u106 Z492 106),Z3352,Z7800,(R u106 Z492 106)⟩,⟨Z1411,(R (R Z4108 u12 12) u76 76),Z1411,Z1411⟩,⟨(R u109 Z2121 109),(R (R (R Z4939 u12 12) u76 76) u84 84),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2743,Z6092,Z2743,Z2743⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),Z3589,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨(R u29 Z1556 29),(R Z4302 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2274,(R (R Z5017 u12 12) u76 76),Z2274,Z2274⟩,⟨(R (R Z2864 u24 24) u64 64),Z6440,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3034,Z6863,(R u1 Z101 1)⟩,⟨(R u88 Z1125 88),Z3832,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1839,Z4611,Z1839,Z1839⟩,⟨(R u49 Z2492 49),(R Z5388 u84 84),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z297 u72 72),(R u128 Z3197 128),Z7490,(R Z297 u72 72)⟩,⟨Z1343,(R Z4042 u72 72),Z1343,Z1343⟩,⟨Z1976,(R Z4822 u72 72),Z1976,Z1976⟩,⟨(R u113 Z2614 113),Z5783,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z537 u12 12),Z3417,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R (R Z1461 u84 84) u96 96),Z4152,(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,⟨(R u106 Z2183 106),(R (R Z4957 u12 12) u76 76),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2770,Z6192,Z2770,Z2770⟩⟩,⟨⟨Z907,Z3639,Z907,Z907⟩,⟨(R (R Z1629 u16 16) u64 64),Z4358,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2313 109),(R (R Z5048 u12 12) u76 76),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u88 Z2882 88),Z6542,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2961,Z6612,(R u1 Z16 1)⟩,⟨Z979,Z3726,Z979,Z979⟩,⟨Z1751,Z4456,Z1751,Z1751⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5125,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨Z160,Z3062,Z7058,Z160⟩,⟨(R u88 Z1178 88),Z3868,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1862,Z4694,Z1862,Z1862⟩,⟨(R u113 Z2516 113),Z5476,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z354,(R u128 Z3296 128),Z7609,Z354⟩,⟨Z1370,(R (R Z4071 u12 12) u76 76),Z1370,Z1370⟩,⟨(R u103 Z2029 103),(R (R Z4907 u12 12) u76 76),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2652,Z5978,Z2652,Z2652⟩⟩,⟨⟨Z671,Z3496,Z671,Z671⟩,⟨(R u93 Z1492 93),Z4230,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2224,(R (R Z4981 u12 12) u76 76),Z2224,Z2224⟩,⟨Z2794,Z6350,Z2794,Z2794⟩⟩⟩,⟨⟨⟨Z35,(R u106 Z2989 106),Z6680,Z35⟩,⟨Z1004,Z3764,Z1004,Z1004⟩,⟨(R u103 Z1798 103),(R Z4518 u96 96),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u45 Z2398 45),(R Z5317 u84 84),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3087,Z7103,(R u1 Z207 1)⟩,⟨Z1254,Z3939,Z1254,Z1254⟩,⟨Z1928,Z4727,Z1928,Z1928⟩,⟨(R u113 Z2549 113),Z5576,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3323,Z7734,(R u65 Z446 65)⟩,⟨Z1395,(R (R Z4088 u12 12) u76 76),Z1395,Z1395⟩,⟨(R u103 Z2058 103),(R (R Z4925 u12 12) u76 76),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u49 Z2682 49),Z6024,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z747 u16 16),Z3540,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1509 29),(R Z4262 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2247,(R (R Z5001 u12 12) u76 76),Z2247,Z2247⟩,⟨Z2828,Z6396,Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3017,Z6812,(R u65 Z67 65)⟩,⟨(R u93 Z1083 93),Z3814,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1827,Z4576,Z1827,Z1827⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5370 u84 84) u96 96),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z270,(R u45 (R u29 Z3124 29) 45),Z7165,Z270⟩,⟨Z1321,(R Z4012 u72 72),Z1321,Z1321⟩,⟨Z1961,(R (R (R Z4749 u12 12) u72 72) u76 76),Z1961,Z1961⟩,⟨(R u49 Z2586 49),Z5703,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u106 Z504 106),Z3359,Z7821,(R u106 Z504 106)⟩,⟨Z1415,(R (R Z4112 u12 12) u76 76),Z1415,Z1415⟩,⟨(R u106 Z2165 106),(R (R (R Z4943 u12 12) u76 76) u84 84),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2748,Z6116,Z2748,Z2748⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3613,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1566 29),(R Z4310 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u106 Z2282 106),(R (R Z5023 u12 12) u76 76),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u128 Z2868 128),Z6504,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3042,Z6912,(R u65 Z115 65)⟩,⟨(R u88 Z1134 88),Z3845,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1846,Z4618,Z1846,Z1846⟩,⟨(R u49 Z2497 49),(R Z5412 u84 84),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z302,Z3209,Z7516,Z302⟩,⟨Z1347,(R (R Z4051 u12 12) u76 76),Z1347,Z1347⟩,⟨(R u103 Z2009 103),(R (R Z4838 u72 72) u96 96),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2626,Z5803,Z2626,Z2626⟩⟩,⟨⟨Z555,Z3427,Z555,Z555⟩,⟨(R (R (R Z1465 u76 76) u84 84) u96 96),Z4179,(R (R (R Z1465 u76 76) u84 84) u96 96),(R (R (R Z1465 u76 76) u84 84) u96 96)⟩,⟨(R u106 Z2187 106),(R (R Z4963 u12 12) u76 76),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2775,Z6208,Z2775,Z2775⟩⟩,⟨⟨Z928,Z3645,Z928,Z928⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4378 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2317 109),(R (R Z5052 u12 12) u76 76),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 (R u88 Z2886 88) 128),Z6556,(R u128 (R u88 Z2886 88) 128),(R u128 (R u88 Z2886 88) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2970 u42 42),Z6630,(R u65 Z21 65)⟩,⟨(R Z983 u84 84),Z3733,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u106 Z1755 106),Z4478,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5160,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨(R Z165 u12 12),Z3072,Z7062,(R Z165 u12 12)⟩,⟨(R u88 Z1182 88),Z3876,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1866,Z4702,Z1866,Z1866⟩,⟨(R u113 Z2521 113),Z5498,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R u128 Z3304 128),Z7703,(R (R Z374 u16 16) u24 24)⟩,⟨Z1378,(R (R Z4075 u12 12) u76 76),Z1378,Z1378⟩,⟨Z2043,(R (R Z4911 u12 12) u76 76),Z2043,Z2043⟩,⟨Z2662,Z5992,Z2662,Z2662⟩⟩,⟨⟨(R Z695 u16 16),Z3503,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1497 93),Z4239,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2231,(R (R Z4987 u12 12) u76 76),Z2231,Z2231⟩,⟨(R Z2808 u39 39),Z6366,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2994,Z6684,(R u1 Z39 1)⟩,⟨(R Z1011 u24 24),Z3771,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u103 Z1809 103),(R Z4536 u96 96),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u109 Z2412 109),(R Z5330 u84 84),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z244,(R u128 Z3091 128),Z7120,Z244⟩,⟨Z1278,(R (R (R Z3976 u12 12) u72 72) u76 76),Z1278,Z1278⟩,⟨Z1939,(R (R (R (R Z4735 u12 12) u72 72) u76 76) u84 84),Z1939,Z1939⟩,⟨(R u113 Z2553 113),Z5608,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z465,Z3327,Z7748,Z465⟩,⟨Z1402,(R (R Z4100 u12 12) u76 76),Z1402,Z1402⟩,⟨(R u103 Z2064 103),(R (R Z4931 u12 12) u76 76),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u113 Z2713 113),Z6060,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u80 Z757 80),Z3566,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1533 93),(R Z4275 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2264 u12 12) u42 42),(R (R (R Z5007 u12 12) u76 76) u96 96),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u103 Z2832 103),Z6416,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3023,Z6841,(R u65 Z71 65)⟩,⟨Z1114,Z3821,Z1114,Z1114⟩,⟨Z1831,Z4600,Z1831,Z1831⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z5378 u84 84),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨Z283,(R u109 (R u93 Z3151 93) 109),Z7312,Z283⟩,⟨Z1329,(R Z4027 u72 72),Z1329,Z1329⟩,⟨Z1967,(R Z4782 u72 72),Z1967,Z1967⟩,⟨(R u49 Z2590 49),(R Z5751 u96 96),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z524,Z3385,Z7840,Z524⟩,⟨Z1422,(R (R Z4116 u12 12) u76 76),Z1422,Z1422⟩,⟨(R u106 Z2174 106),(R (R (R Z4949 u12 12) u76 76) u84 84),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2752,Z6134,Z2752,Z2752⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3617,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),Z4318,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2298 45),(R (R Z5027 u12 12) u76 76),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u88 Z2873 88),Z6520,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3046,Z6966,(R u65 Z125 65)⟩,⟨Z1138,Z3850,Z1138,Z1138⟩,⟨Z1850,Z4675,Z1850,Z1850⟩,⟨(R u49 Z2503 49),Z5421,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R Z322 u39 39),(R Z3233 u64 64),Z7540,(R Z322 u39 39)⟩,⟨Z1351,(R (R Z4056 u12 12) u76 76),Z1351,Z1351⟩,⟨(R u103 Z2015 103),(R (R Z4855 u72 72) u96 96),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2638,Z5814,Z2638,Z2638⟩⟩,⟨⟨(R Z559 u76 76),Z3452,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1472 29),Z4187,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2196,(R (R Z4967 u12 12) u76 76),Z2196,Z2196⟩,⟨Z2779,Z6224,Z2779,Z2779⟩⟩,⟨⟨(R Z932 u84 84),Z3656,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4407,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2322 109),(R (R Z5056 u12 12) u76 76),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2916,Z6572,Z2916,Z2916⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u113 Z2934 113),Z6588,(R u1 Z5 1)⟩,⟨Z953,Z3679,Z953,Z953⟩,⟨(R Z1733 u42 42),(R Z4426 u96 96),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2329,Z5106,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z130 65),Z3051,Z7029,(R u65 Z130 65)⟩,⟨Z1161,Z3856,Z1161,Z1161⟩,⟨Z1855,Z4682,Z1855,Z1855⟩,⟨(R u113 Z2509 113),Z5439,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u103 Z341 103),(R u128 Z3243 128),Z7559,(R u103 Z341 103)⟩,⟨Z1357,(R (R Z4063 u12 12) u76 76),Z1357,Z1357⟩,⟨(R u103 Z2022 103),(R Z4896 u72 72),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2645,Z5938,Z2645,Z2645⟩⟩,⟨⟨Z564,Z3462,Z564,Z564⟩,⟨(R u29 Z1483 29),Z4202,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2210,(R (R Z4974 u12 12) u76 76),Z2210,Z2210⟩,⟨Z2784,Z6256,Z2784,Z2784⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2979,Z6648,(R u65 Z26 65)⟩,⟨Z991,Z3756,Z991,Z991⟩,⟨(R Z1786 u39 39),Z4498,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u109 Z2365 109),Z5212,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R u128 Z3079 128),Z7087,(R (R Z190 u72 72) u84 84)⟩,⟨(R u88 Z1231 88),Z3881,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1871,Z4711,Z1871,Z1871⟩,⟨(R u49 Z2526 49),(R Z5533 u96 96),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z408 1),(R u128 (R Z3314 u96 96) 128),Z7715,(R u1 Z408 1)⟩,⟨Z1388,(R (R (R Z4080 u12 12) u76 76) u96 96),Z1388,Z1388⟩,⟨Z2048,(R (R Z4918 u12 12) u76 76),Z2048,Z2048⟩,⟨Z2675,Z6002,Z2675,Z2675⟩⟩,⟨⟨(R u80 Z712 80),Z3521,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1502 29),Z4247,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2236,(R (R Z4992 u12 12) u76 76),Z2236,Z2236⟩,⟨Z2817,Z6372,Z2817,Z2817⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3005,Z6793,(R u1 Z44 1)⟩,⟨(R u29 Z1044 29),Z3795,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1820,(R Z4546 u96 96),Z1820,Z1820⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5353 u84 84),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z258,(R u128 Z3096 128),Z7140,Z258⟩,⟨(R u93 Z1293 93),(R Z3994 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1947,(R (R (R (R Z4740 u12 12) u72 72) u76 76) u96 96),Z1947,Z1947⟩,⟨(R u113 Z2558 113),Z5623,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3337,Z7776,(R (R Z483 u12 12) u42 42)⟩,⟨Z1408,(R (R Z4105 u12 12) u76 76),Z1408,Z1408⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z4936 u12 12) u76 76),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2736,Z6076,Z2736,Z2736⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z3582,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1553,(R Z4290 u84 84),Z1553,Z1553⟩,⟨(R u106 Z2270 106),(R (R Z5012 u12 12) u76 76),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z2843,Z6428,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3031,Z6851,(R u1 Z92 1)⟩,⟨(R Z1121 u24 24),Z3827,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1836,Z4607,Z1836,Z1836⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z5385 u84 84),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨(R Z294 u72 72),(R Z3182 u64 64),Z7351,(R Z294 u72 72)⟩,⟨Z1336,(R Z4038 u72 72),Z1336,Z1336⟩,⟨Z1973,(R Z4811 u72 72),Z1973,Z1973⟩,⟨(R u113 Z2605 113),Z5760,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z533 u12 12),Z3397,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R Z1437 u12 12),(R Z4127 u84 84),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u106 Z2179 106),(R (R Z4954 u12 12) u76 76),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2764,Z6152,Z2764,Z2764⟩⟩,⟨⟨Z904,Z3633,Z904,Z904⟩,⟨(R u93 Z1595 93),Z4350,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2303 45),(R (R Z5045 u12 12) u76 76),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u88 Z2879 88),Z6538,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2950,Z6604,(R u1 Z10 1)⟩,⟨Z959,Z3719,Z959,Z959⟩,⟨(R Z1737 u42 42),Z4447,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u45 Z2337 45),Z5114,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z148,Z3056,Z7054,Z148⟩,⟨(R Z1172 u24 24),Z3861,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1859,Z4690,Z1859,Z1859⟩,⟨(R u113 Z2513 113),Z5464,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u103 Z345 103),(R u128 Z3292 128),Z7583,(R u103 Z345 103)⟩,⟨Z1362,(R (R Z4067 u12 12) u76 76),Z1362,Z1362⟩,⟨(R u103 Z2026 103),(R (R Z4904 u12 12) u76 76),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2649,Z5968,Z2649,Z2649⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3489,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1488 93),Z4216,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2220,(R (R Z4978 u12 12) u76 76),Z2220,Z2220⟩,⟨Z2789,Z6276,Z2789,Z2789⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u106 Z2986 106),Z6664,(R u65 Z30 65)⟩,⟨Z998,Z3761,Z998,Z998⟩,⟨(R Z1791 u39 39),Z4510,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u45 Z2386 45),Z5300,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z194,(R u128 Z3084 128),Z7099,Z194⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u96 96),Z3885,(R (R u88 (R Z1251 u72 72) 88) u96 96),(R (R u88 (R Z1251 u72 72) 88) u96 96)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z4720,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2530 49),Z5555,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3318,Z7725,(R u65 Z434 65)⟩,⟨Z1392,(R (R Z4085 u12 12) u76 76),Z1392,Z1392⟩,⟨(R Z2052 u39 39),(R (R Z4922 u12 12) u76 76),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z2679 u84 84),Z6012,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z724,Z3531,Z724,Z724⟩,⟨(R u29 Z1506 29),(R Z4253 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2240,(R (R Z4998 u12 12) u76 76),Z2240,Z2240⟩,⟨Z2822,Z6384,Z2822,Z2822⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3012,Z6807,(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),Z3810,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1824,Z4556,Z1824,Z1824⟩,⟨(R Z2457 u16 16),(R Z5361 u84 84),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z263,Z3105,Z7146,Z263⟩,⟨Z1309,(R (R Z4006 u72 72) u96 96),Z1309,Z1309⟩,⟨Z1953,(R (R (R Z4746 u12 12) u72 72) u76 76),Z1953,Z1953⟩,⟨(R u49 Z2577 49),Z5666,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u106 Z495 106),Z3353,Z7805,(R u106 Z495 106)⟩,⟨Z1412,(R (R Z4109 u12 12) u76 76),Z1412,Z1412⟩,⟨(R u109 Z2122 109),(R (R (R Z4940 u12 12) u76 76) u84 84),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2745,Z6096,Z2745,Z2745⟩⟩,⟨⟨Z830,Z3591,Z830,Z830⟩,⟨(R u29 Z1557 29),(R Z4304 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2276,(R (R Z5018 u12 12) u76 76),Z2276,Z2276⟩,⟨(R (R Z2865 u24 24) u64 64),Z6444,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3035,Z6864,(R u1 Z102 1)⟩,⟨Z1127,Z3835,Z1127,Z1127⟩,⟨Z1841,Z4612,Z1841,Z1841⟩,⟨(R u49 Z2493 49),(R Z5389 u84 84),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z298,(R u128 Z3199 128),Z7493,Z298⟩,⟨Z1344,(R Z4046 u72 72),Z1344,Z1344⟩,⟨(R u103 Z2004 103),(R (R Z4827 u72 72) u96 96),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2615 113),Z5784,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z550,Z3420,Z550,Z550⟩,⟨(R (R Z1462 u76 76) u96 96),Z4174,(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u106 Z2184 106),(R (R Z4960 u12 12) u76 76),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2772,Z6196,Z2772,Z2772⟩⟩,⟨⟨Z908,Z3641,Z908,Z908⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z4362,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2314 109),(R (R Z5049 u12 12) u76 76),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 Z2883 128),Z6544,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2964,Z6616,(R u1 Z18 1)⟩,⟨Z980,Z3729,Z980,Z980⟩,⟨(R u106 Z1752 106),Z4459,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u109 Z2357 109),Z5132,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z162 u12 12),Z3066,Z7059,(R Z162 u12 12)⟩,⟨(R u88 Z1179 88),Z3873,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1863,Z4695,Z1863,Z1863⟩,⟨(R u113 Z2517 113),Z5478,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z357,(R u128 Z3298 128),Z7625,Z357⟩,⟨Z1374,(R (R Z4072 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2030,(R (R Z4908 u12 12) u76 76),Z2030,Z2030⟩,⟨Z2653,Z5980,Z2653,Z2653⟩⟩,⟨⟨Z688,Z3498,Z688,Z688⟩,⟨(R u93 Z1493 93),Z4231,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2225,(R (R Z4982 u12 12) u76 76),Z2225,Z2225⟩,⟨Z2796,Z6352,Z2796,Z2796⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2990,Z6681,(R u1 Z36 1)⟩,⟨Z1005,Z3765,Z1005,Z1005⟩,⟨Z1799,(R Z4530 u96 96),Z1799,Z1799⟩,⟨(R u109 Z2409 109),(R Z5318 u84 84),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3088,Z7104,(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),(R (R (R Z3973 u12 12) u72 72) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1936,Z4730,Z1936,Z1936⟩,⟨(R u113 Z2550 113),Z5580,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3324,Z7735,(R u65 Z447 65)⟩,⟨Z1396,(R (R Z4097 u12 12) u76 76),Z1396,Z1396⟩,⟨(R u103 Z2059 103),(R (R (R Z4926 u12 12) u76 76) u96 96),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u49 Z2688 49),Z6036,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z748 u16 16),Z3559,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1510 29),(R Z4266 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2248,(R (R (R Z5002 u12 12) u76 76) u96 96),Z2248,Z2248⟩,⟨(R u103 Z2829 103),Z6408,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3018,Z6833,(R u65 Z68 65)⟩,⟨Z1091,Z3816,Z1091,Z1091⟩,⟨Z1828,Z4584,Z1828,Z1828⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5373 u84 84),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z272,(R u109 (R u93 Z3141 93) 109),Z7207,Z272⟩,⟨Z1322,(R Z4014 u72 72),Z1322,Z1322⟩,⟨Z1962,(R (R (R Z4750 u12 12) u72 72) u76 76),Z1962,Z1962⟩,⟨(R u49 Z2587 49),(R Z5708 u96 96),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u106 Z505 106),Z3373,Z7825,(R u106 Z505 106)⟩,⟨Z1417,(R (R Z4113 u12 12) u76 76),Z1417,Z1417⟩,⟨(R u106 Z2170 106),(R (R (R Z4946 u12 12) u76 76) u84 84),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2749,Z6118,Z2749,Z2749⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3614,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1567 29),(R Z4311 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2285,(R (R Z5024 u12 12) u76 76),Z2285,Z2285⟩,⟨(R u88 Z2870 88),Z6508,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3043,Z6951,(R u65 Z116 65)⟩,⟨(R u88 Z1135 88),Z3847,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1847,Z4619,Z1847,Z1847⟩,⟨(R u49 Z2498 49),(R Z5415 u84 84),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z305,Z3211,Z7523,Z305⟩,⟨Z1348,(R (R Z4052 u12 12) u76 76),Z1348,Z1348⟩,⟨(R u103 Z2010 103),(R Z4846 u72 72),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2628,Z5804,Z2628,Z2628⟩⟩,⟨⟨Z556,Z3428,Z556,Z556⟩,⟨(R u29 Z1468 29),Z4183,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u106 Z2188 106),(R (R Z4964 u12 12) u76 76),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2776,Z6212,Z2776,Z2776⟩⟩,⟨⟨Z929,Z3647,Z929,Z929⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4386,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2318 109),(R (R Z5053 u12 12) u76 76),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2893,Z6560,Z2893,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2972 u42 42),Z6632,(R u65 Z22 65)⟩,⟨(R Z984 u84 84),Z3735,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u106 Z1756 106),Z4479,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5180,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩⟩,⟨⟨(R Z166 u12 12),(R Z3074 u64 64),Z7063,(R Z166 u12 12)⟩,⟨(R u88 Z1183 88),Z3877,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1867,Z4704,Z1867,Z1867⟩,⟨Z2522,Z5504,Z2522,Z2522⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R u128 Z3307 128),Z7705,(R (R Z377 u16 16) u24 24)⟩,⟨Z1380,(R (R Z4076 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2044,(R (R Z4912 u12 12) u76 76),Z2044,Z2044⟩,⟨Z2665,Z5994,Z2665,Z2665⟩⟩,⟨⟨(R u80 Z708 80),Z3505,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1498 93),Z4240,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2232,(R (R Z4988 u12 12) u76 76),Z2232,Z2232⟩,⟨Z2809,Z6368,Z2809,Z2809⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2999,Z6692,(R u1 Z40 1)⟩,⟨Z1013,Z3773,Z1013,Z1013⟩,⟨(R u103 Z1810 103),(R Z4538 u96 96),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5337 u84 84),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z247,Z3092,Z7128,Z247⟩,⟨(R u93 Z1281 93),(R Z3982 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1940,(R (R (R Z4736 u12 12) u72 72) u76 76),Z1940,Z1940⟩,⟨(R u113 Z2554 113),Z5613,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z476,Z3328,Z7761,Z476⟩,⟨Z1403,(R (R Z4101 u12 12) u76 76),Z1403,Z1403⟩,⟨Z2067,(R (R Z4932 u12 12) u76 76),Z2067,Z2067⟩,⟨(R u113 Z2719 113),Z6064,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u80 Z758 80),Z3568,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1534 93),(R Z4276 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2266 u12 12) u42 42),(R (R (R Z5008 u12 12) u76 76) u96 96),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u103 Z2833 103),Z6418,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩⟩,⟨⟨⟨Z88,Z3026,Z6842,Z88⟩,⟨(R Z1116 u24 24),Z3823,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1832,Z4602,Z1832,Z1832⟩,⟨(R u80 Z2476 80),(R Z5379 u84 84),(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z290,Z3158,Z7323,Z290⟩,⟨Z1330,(R Z4028 u72 72),Z1330,Z1330⟩,⟨Z1968,(R Z4783 u72 72),Z1968,Z1968⟩,⟨(R u49 Z2591 49),(R Z5752 u96 96),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z525,Z3386,Z7844,Z525⟩,⟨Z1424,(R (R Z4117 u12 12) u76 76),Z1424,Z1424⟩,⟨(R u106 Z2175 106),(R (R (R Z4950 u12 12) u76 76) u84 84),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2754,Z6136,Z2754,Z2754⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3618,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1591 93),Z4322,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2299 45),(R (R Z5028 u12 12) u76 76),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 (R u88 Z2875 88) 128),Z6524,(R u128 (R u88 Z2875 88) 128),(R u128 (R u88 Z2875 88) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3047,Z6987,(R u65 Z126 65)⟩,⟨Z1140,Z3852,Z1140,Z1140⟩,⟨Z1851,Z4676,Z1851,Z1851⟩,⟨(R u49 Z2505 49),Z5429,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z323 u39 39),(R Z3234 u64 64),Z7541,(R Z323 u39 39)⟩,⟨Z1353,(R (R (R Z4058 u12 12) u76 76) u84 84),Z1353,Z1353⟩,⟨(R u103 Z2016 103),(R (R Z4856 u72 72) u96 96),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2639,Z5859,Z2639,Z2639⟩⟩,⟨⟨(R Z560 u76 76),Z3455,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1474 29),(R Z4190 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2197,(R (R (R Z4968 u12 12) u76 76) u96 96),Z2197,Z2197⟩,⟨Z2780,Z6228,Z2780,Z2780⟩⟩,⟨⟨(R Z933 u84 84),Z3671,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4411,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2323 109),Z5067,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u113 Z2921 113),Z6574,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2942,Z6592,(R u1 Z6 1)⟩,⟨Z954,Z3691,Z954,Z954⟩,⟨(R Z1734 u42 42),Z4434,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u45 Z2331 45),Z5109,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z139,Z3052,Z7032,Z139⟩,⟨Z1165,Z3857,Z1165,Z1165⟩,⟨Z1856,Z4683,Z1856,Z1856⟩,⟨(R u113 Z2510 113),Z5441,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u103 Z342 103),(R u128 Z3246 128),Z7580,(R u103 Z342 103)⟩,⟨Z1358,(R (R Z4064 u12 12) u76 76),Z1358,Z1358⟩,⟨(R u103 Z2023 103),(R Z4899 u72 72),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2646,Z5956,Z2646,Z2646⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3464,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1484 93),Z4206,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2211,(R (R Z4975 u12 12) u76 76),Z2211,Z2211⟩,⟨Z2785,Z6264,Z2785,Z2785⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u106 Z2982 106),Z6656,(R u65 Z27 65)⟩,⟨Z992,Z3758,Z992,Z992⟩,⟨(R Z1787 u39 39),Z4499,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2382,Z5225,Z2382,Z2382⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3080,Z7096,(R (R Z191 u76 76) u84 84)⟩,⟨(R (R u88 (R (R Z1248 u72 72) u84 84) 88) u96 96),Z3882,(R (R u88 (R (R Z1248 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1248 u72 72) u84 84) 88) u96 96)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z4715,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2527 49),(R Z5537 u96 96),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z414 1),(R u128 (R Z3315 u96 96) 128),Z7716,(R u1 Z414 1)⟩,⟨Z1389,(R (R Z4081 u12 12) u76 76),Z1389,Z1389⟩,⟨Z2049,(R (R Z4919 u12 12) u76 76),Z2049,Z2049⟩,⟨(R Z2676 u84 84),Z6004,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u80 Z713 80),Z3525,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u29 Z1503 29),Z4250,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2237,(R (R Z4993 u12 12) u76 76),Z2237,Z2237⟩,⟨(R u103 Z2819 103),Z6376,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3006,Z6795,(R u1 Z45 1)⟩,⟨(R u29 Z1057 29),Z3797,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1821,(R Z4550 u96 96),Z1821,Z1821⟩,⟨(R u109 Z2424 109),(R Z5357 u84 84),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z260,(R u128 Z3097 128),Z7141,Z260⟩,⟨(R u93 Z1299 93),(R Z3998 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1948,(R (R (R Z4741 u12 12) u72 72) u76 76),Z1948,Z1948⟩,⟨Z2574,Z5648,Z2574,Z2574⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3339,Z7789,(R (R Z485 u12 12) u42 42)⟩,⟨Z1409,(R (R Z4106 u12 12) u76 76),Z1409,Z1409⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R (R Z4937 u12 12) u76 76) u84 84),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2737,Z6080,Z2737,Z2737⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),Z3585,(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨(R u29 Z1554 29),(R Z4292 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u106 Z2271 106),(R (R Z5015 u12 12) u76 76),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z2846,Z6432,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3032,Z6856,(R u1 Z99 1)⟩,⟨(R u88 Z1122 88),Z3829,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1837,Z4608,Z1837,Z1837⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z5386 u84 84),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨(R Z295 u72 72),Z3183,Z7362,(R Z295 u72 72)⟩,⟨Z1337,(R Z4039 u72 72),Z1337,Z1337⟩,⟨Z1974,(R (R Z4815 u72 72) u96 96),Z1974,Z1974⟩,⟨(R u113 Z2612 113),Z5775,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z534 u12 12),Z3399,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1443,Z4130,Z1443,Z1443⟩,⟨(R u106 Z2180 106),(R (R (R Z4955 u12 12) u76 76) u96 96),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2768,Z6180,Z2768,Z2768⟩⟩,⟨⟨Z905,Z3635,Z905,Z905⟩,⟨(R (R Z1627 u16 16) u24 24),Z4352,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2305 45),(R (R Z5046 u12 12) u76 76),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u128 Z2880 128),Z6540,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2953,Z6606,(R u1 Z11 1)⟩,⟨Z960,Z3722,Z960,Z960⟩,⟨(R u106 Z1749 106),Z4450,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u45 Z2338 45),Z5121,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z151,Z3060,Z7055,Z151⟩,⟨(R u88 Z1175 88),Z3863,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1860,Z4691,Z1860,Z1860⟩,⟨(R u113 Z2514 113),Z5469,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u103 Z346 103),(R u128 Z3293 128),Z7584,(R u103 Z346 103)⟩,⟨Z1368,(R (R Z4068 u12 12) u76 76),Z1368,Z1368⟩,⟨(R u103 Z2027 103),(R (R (R Z4905 u12 12) u76 76) u84 84),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2650,Z5974,Z2650,Z2650⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3493,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1489 93),Z4218,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2222,(R (R Z4979 u12 12) u76 76),Z2222,Z2222⟩,⟨Z2791,Z6280,Z2791,Z2791⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2987,Z6668,(R u65 Z31 65)⟩,⟨Z999,Z3762,Z999,Z999⟩,⟨(R u103 Z1796 103),(R Z4514 u96 96),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u45 Z2394 45),Z5302,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u1 Z195 1),(R u128 Z3085 128),Z7100,(R u1 Z195 1)⟩,⟨(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u96 96),Z3886,(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u96 96)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z4723,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2531 49),Z5557,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3319,Z7730,(R u65 Z440 65)⟩,⟨Z1393,(R (R Z4086 u12 12) u76 76),Z1393,Z1393⟩,⟨(R Z2053 u39 39),(R (R Z4923 u12 12) u76 76),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2680 u84 84),Z6016,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R Z745 u16 16),Z3534,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1507 29),(R Z4254 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2241,(R (R Z4999 u12 12) u76 76),Z2241,Z2241⟩,⟨(R u103 Z2823 103),Z6388,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3015,Z6810,(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),Z3811,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1825,Z4568,Z1825,Z1825⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5362 u84 84),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z267,(R u45 (R u29 Z3115 29) 45),Z7148,Z267⟩,⟨Z1316,(R (R Z4007 u72 72) u96 96),Z1316,Z1316⟩,⟨Z1956,(R (R (R Z4747 u12 12) u72 72) u76 76),Z1956,Z1956⟩,⟨(R u49 Z2578 49),Z5669,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z502,Z3355,Z7810,Z502⟩,⟨Z1413,(R (R Z4110 u12 12) u76 76),Z1413,Z1413⟩,⟨(R u109 Z2128 109),(R (R (R (R Z4941 u12 12) u76 76) u84 84) u96 96),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2746,Z6106,Z2746,Z2746⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3594,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),(R Z4306 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u106 Z2279 106),(R (R Z5019 u12 12) u76 76),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6496,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3037,Z6876,(R u1 Z103 1)⟩,⟨(R u88 Z1132 88),Z3842,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1844,Z4614,Z1844,Z1844⟩,⟨(R u49 Z2494 49),(R Z5405 u84 84),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z299 u72 72),(R u128 Z3200 128),Z7495,(R Z299 u72 72)⟩,⟨Z1345,(R Z4048 u72 72),Z1345,Z1345⟩,⟨(R u103 Z2007 103),(R Z4835 u72 72),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2616 113),Z5786,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z551,Z3422,Z551,Z551⟩,⟨(R (R Z1463 u76 76) u84 84),Z4175,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u106 Z2185 106),(R (R Z4961 u12 12) u76 76),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2773,Z6200,Z2773,Z2773⟩⟩,⟨⟨Z926,Z3642,Z926,Z926⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z4366,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2315 109),(R (R Z5050 u12 12) u76 76),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 (R u88 Z2884 88) 128),Z6548,(R u128 (R u88 Z2884 88) 128),(R u128 (R u88 Z2884 88) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z2967 u42 42),Z6620,(R u65 Z19 65)⟩,⟨Z981,Z3730,Z981,Z981⟩,⟨(R u106 Z1753 106),Z4466,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u109 Z2358 109),Z5154,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z163 u12 12),Z3067,Z7060,(R Z163 u12 12)⟩,⟨(R u88 Z1180 88),Z3874,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1864,Z4696,Z1864,Z1864⟩,⟨(R u113 Z2518 113),Z5495,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z360,(R u128 Z3301 128),Z7697,Z360⟩,⟨Z1376,(R (R Z4073 u12 12) u76 76),Z1376,Z1376⟩,⟨Z2041,(R (R Z4909 u12 12) u76 76),Z2041,Z2041⟩,⟨Z2654,Z5988,Z2654,Z2654⟩⟩,⟨⟨(R Z692 u16 16),Z3500,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1495 93),Z4234,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2229,(R (R Z4985 u12 12) u76 76),Z2229,Z2229⟩,⟨Z2802,Z6360,Z2802,Z2802⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u106 Z2991 106),Z6682,(R u1 Z37 1)⟩,⟨Z1009,Z3767,Z1009,Z1009⟩,⟨Z1800,(R Z4531 u96 96),Z1800,Z1800⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5324 u84 84),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u65 Z226 65),(R u128 Z3089 128),Z7105,(R u65 Z226 65)⟩,⟨(R u29 Z1260 29),(R (R (R Z3974 u12 12) u72 72) u76 76),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1937,(R (R (R Z4733 u12 12) u72 72) u76 76),Z1937,Z1937⟩,⟨(R u113 Z2551 113),(R Z5606 u96 96),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z455,Z3325,Z7741,Z455⟩,⟨Z1400,(R (R Z4098 u12 12) u76 76),Z1400,Z1400⟩,⟨(R u103 Z2061 103),(R (R Z4927 u12 12) u76 76),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u49 Z2694 49),Z6048,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u80 Z755 80),Z3563,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1531 93),(R (R Z4270 u84 84) u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2250,(R (R (R Z5003 u12 12) u76 76) u96 96),Z2250,Z2250⟩,⟨(R u103 Z2830 103),Z6412,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3020,Z6839,(R u65 Z69 65)⟩,⟨Z1095,Z3818,Z1095,Z1095⟩,⟨Z1829,Z4588,Z1829,Z1829⟩,⟨(R u128 Z2469 128),(R Z5376 u84 84),(R u128 Z2469 128),(R u128 Z2469 128)⟩⟩,⟨⟨Z281,(R u109 (R u93 Z3147 93) 109),Z7266,Z281⟩,⟨Z1323,(R Z4015 u72 72),Z1323,Z1323⟩,⟨Z1963,(R (R Z4773 u72 72) u96 96),Z1963,Z1963⟩,⟨(R u49 Z2588 49),(R Z5740 u96 96),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z506 u76 76),Z3375,Z7830,(R Z506 u76 76)⟩,⟨Z1418,(R (R Z4114 u12 12) u76 76),Z1418,Z1418⟩,⟨(R u106 Z2171 106),(R (R (R Z4947 u12 12) u76 76) u84 84),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2750,Z6120,Z2750,Z2750⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3615,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1568 29),(R Z4312 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2293 u76 76),(R (R Z5025 u12 12) u76 76),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u128 Z2871 128),Z6512,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3044,Z6954,(R u65 Z117 65)⟩,⟨(R u88 Z1136 88),Z3848,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1848,Z4620,Z1848,Z1848⟩,⟨(R u49 Z2500 49),(R Z5416 u84 84),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z308,Z3228,Z7531,Z308⟩,⟨Z1349,(R (R Z4054 u12 12) u76 76),Z1349,Z1349⟩,⟨(R u103 Z2012 103),(R Z4847 u72 72),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2633,Z5809,Z2633,Z2633⟩⟩,⟨⟨Z557,Z3430,Z557,Z557⟩,⟨(R u29 Z1470 29),Z4184,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2189,(R (R Z4965 u12 12) u76 76),Z2189,Z2189⟩,⟨Z2777,Z6216,Z2777,Z2777⟩⟩,⟨⟨(R Z930 u84 84),Z3649,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4387,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2319 109),(R (R Z5054 u12 12) u76 76),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u49 Z2895 49),Z6564,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u106 Z2975 106),Z6636,(R u65 Z23 65)⟩,⟨(R Z985 u84 84),Z3737,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u106 Z1758 106),Z4490,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5182,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨(R Z167 u12 12),(R Z3075 u64 64),Z7064,(R Z167 u12 12)⟩,⟨(R u88 Z1184 88),Z3878,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1868,Z4706,Z1868,Z1868⟩,⟨(R u49 Z2523 49),Z5511,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R u128 Z3311 128),Z7706,(R (R Z378 u16 16) u24 24)⟩,⟨Z1381,(R (R (R Z4077 u12 12) u76 76) u96 96),Z1381,Z1381⟩,⟨Z2045,(R (R Z4915 u12 12) u76 76),Z2045,Z2045⟩,⟨Z2666,Z5996,Z2666,Z2666⟩⟩,⟨⟨(R u80 Z709 80),Z3506,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1499 93),Z4242,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2233,(R (R Z4989 u12 12) u76 76),Z2233,Z2233⟩,⟨(R Z2810 u39 39),Z6369,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3000,Z6696,(R u1 Z41 1)⟩,⟨(R Z1014 u24 24),Z3774,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1815,(R Z4539 u96 96),Z1815,Z1815⟩,⟨(R u109 Z2420 109),(R Z5339 u84 84),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z249,Z3093,Z7129,Z249⟩,⟨(R u93 Z1286 93),(R Z3983 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1943,(R (R (R Z4737 u12 12) u72 72) u76 76),Z1943,Z1943⟩,⟨(R u113 Z2555 113),Z5614,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z480 u12 12),Z3331,Z7769,(R Z480 u12 12)⟩,⟨Z1404,(R (R Z4102 u12 12) u76 76),Z1404,Z1404⟩,⟨Z2068,(R (R Z4933 u12 12) u76 76),Z2068,Z2068⟩,⟨(R u113 Z2720 113),Z6068,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z776,Z3572,Z776,Z776⟩,⟨(R u93 Z1535 93),(R Z4277 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2267 u12 12),(R (R (R Z5009 u12 12) u76 76) u96 96),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z2835,Z6420,Z2835,Z2835⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3028,Z6848,(R u1 Z89 1)⟩,⟨(R Z1117 u24 24),Z3824,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1833,Z4603,Z1833,Z1833⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z5380 u84 84),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨Z291,(R Z3179 u64 64),Z7324,Z291⟩,⟨Z1331,(R Z4030 u72 72),Z1331,Z1331⟩,⟨Z1969,(R (R Z4789 u72 72) u84 84),Z1969,Z1969⟩,⟨(R u113 Z2602 113),Z5757,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z528,Z3392,Z7846,Z528⟩,⟨Z1426,(R (R Z4118 u12 12) u76 76),Z1426,Z1426⟩,⟨(R u106 Z2176 106),(R (R (R Z4951 u12 12) u76 76) u84 84),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2755,Z6138,Z2755,Z2755⟩⟩,⟨⟨Z883,Z3619,Z883,Z883⟩,⟨(R u93 Z1592 93),(R Z4326 u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2300 45),(R (R Z5042 u12 12) u76 76),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u88 Z2876 88),Z6528,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3048,Z7003,(R u65 Z127 65)⟩,⟨Z1146,Z3853,Z1146,Z1146⟩,⟨Z1852,Z4679,Z1852,Z1852⟩,⟨(R u113 Z2506 113),Z5430,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z325 u39 39),(R Z3235 u64 64),Z7542,(R Z325 u39 39)⟩,⟨Z1354,(R (R (R Z4059 u12 12) u76 76) u84 84),Z1354,Z1354⟩,⟨(R u103 Z2019 103),(R (R Z4857 u72 72) u96 96),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2640,Z5860,Z2640,Z2640⟩⟩,⟨⟨(R Z561 u76 76),Z3456,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1475 29),Z4194,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2198,(R (R Z4969 u12 12) u76 76),Z2198,Z2198⟩,⟨Z2781,Z6240,Z2781,Z2781⟩⟩,⟨⟨Z934,Z3672,Z934,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4414,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2325 109),(R Z5078 u84 84),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u113 Z2927 113),Z6576,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43277 ok43277)
