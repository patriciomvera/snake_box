import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s40476 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539325) (lf 138005219033144) (lf 57349)) (node (lf 6936768500368374268044) (lf 138551552344148) (lf 107763951239224) (lf 6936768500368374268044)) (node (lf 61029271330887) (lf 810740298346299432) (lf 61029271330887) (lf 61029271330887)) (node (lf 132507192074417) (lf 105558351347776) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9597722763) (lf 878307491057238046) (lf 96768029392904) (lf 9597722763)) (node (lf 31339638464533) (lf 918828887084204048) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827019) (lf 810742496698466348) (lf 1827019) (lf 1827019)) (node (lf 114852565098911132447113276) (lf 1135019264605601868) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 47832447049751) (lf 1080971124496269356) (lf 8781388846397831544844) (lf 47832447049751)) (node (lf 1400987) (lf 6443089936) (lf 1400987) (lf 1400987)) (node (lf 7852564517) (lf 9371756733043346669614) (lf 7852564517) (lf 7852564517)) (node (lf 3391773) (lf 138004682096648) (lf 3391773) (lf 3391773))) (node (node (lf 100616656707719) (lf 105564055650368) (lf 127550328602644) (lf 100616656707719)) (node (lf 1026932878448541828) (lf 7084369466302363254814) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 110016382146554406048989228) (lf 9371810779537410097204) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3293511) (lf 138001997414422) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335443) (lf 94568939094032) (lf 1130533262130511942) (lf 1335443)) (node (lf 91277957943849737030778894) (lf 138549404860512) (lf 1107999869354557520) (lf 91277957943849737030778894)) (node (lf 53331750412305) (lf 918826688061177896) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 1135012667535769664) (lf 16577880243) (lf 16577880243))) (node (node (lf 918828891447050372) (lf 1144003926154002462) (lf 114361021104136) (lf 918828891447050372)) (node (lf 1499191) (lf 95663954444304) (lf 1499191) (lf 1499191)) (node (lf 761933) (lf 864785692092792876) (lf 761933) (lf 761933)) (node (lf 8523849841) (lf 138546787385422) (lf 8523849841) (lf 8523849841))) (node (node (lf 10551960982613777367054) (lf 95668451147822) (lf 1062926485121597452) (lf 10551960982613777367054)) (node (lf 12953559213) (lf 1135039055815114768) (lf 12953559213) (lf 12953559213)) (node (lf 7047274535) (lf 864786792409727022) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 1130511268005314572) (lf 3211559) (lf 3211559))) (node (node (lf 57728185999397) (lf 1144019869408149568) (lf 1062958370958917654) (lf 57728185999397)) (node (lf 57729796874311) (lf 9371810767442782191646) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104127590573) (lf 1144013269854961716) (lf 139104127590573) (lf 139104127590573)) (node (lf 3424597) (lf 1130534359360454692) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221798021) (lf 112155286855696) (lf 1130538761970434152) (lf 13221798021)) (node (lf 132503030849709) (lf 756691601501437968) (lf 8707800060372300988486) (lf 132503030849709)) (node (lf 5839167571) (lf 92365419823144) (lf 5839167571) (lf 5839167571)) (node (lf 1135041812513980596) (lf 112155421147208) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 81604190059559036492267526) (lf 107213658636328) (lf 1044943972181000200) (lf 81604190059559036492267526)) (node (lf 104465887019174) (lf 918834384642424848) (lf 104465887019174) (lf 104465887019174)) (node (lf 17047478430) (lf 8855355984270085161004) (lf 17047478430) (lf 17047478430)) (node (lf 3195139) (lf 139646433230934) (lf 3195139) (lf 3195139))) (node (node (lf 55528894308389) (lf 918833285130903604) (lf 738668407972724750) (lf 55528894308389)) (node (lf 8523341855) (lf 6715389548831227346974) (lf 8523341855) (lf 8523341855)) (node (lf 9076870068535266164902) (lf 9371864819434403758126) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522863) (lf 1130494775464869902) (lf 3522863) (lf 3522863))) (node (node (lf 1400875) (lf 112155421147203) (lf 936838887815708708) (lf 1400875)) (node (lf 44535388872717) (lf 1134993975838097438) (lf 44535388872717) (lf 44535388872717)) (node (lf 61029808201775) (lf 864791189785149494) (lf 61029808201775) (lf 61029808201775)) (node (lf 3514795) (lf 1130538757541249062) (lf 3514795) (lf 3514795)))) (node (node (node (lf 108862792384647) (lf 138549404860432) (lf 78066802081800) (lf 108862792384647)) (node (lf 7717953587) (lf 810740295393411088) (lf 7717953587) (lf 7717953587)) (node (lf 103367511432038389123694614) (lf 9372080988917983051816) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577896681) (lf 139646433230920) (lf 16577896681) (lf 16577896681))) (node (node (lf 1225023080250851340) (lf 878307491996762156) (lf 7305550241306580729868) (lf 1225023080250851340)) (node (lf 516139) (lf 1144019866924613648) (lf 516139) (lf 516139)) (node (lf 1892547) (lf 1135001672419557420) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 91269867290632) (lf 3326217) (lf 3326217))) (node (node (lf 8412526037914533249156) (lf 107214598111286) (lf 1044931880103510030) (lf 8412526037914533249156)) (node (lf 1597507) (lf 783713201815928862) (lf 1597507) (lf 1597507)) (node (lf 7449960491) (lf 1080959575597514798) (lf 7449960491) (lf 7449960491)) (node (lf 3522875) (lf 16845766676) (lf 3522875) (lf 3522875))) (node (node (lf 11068532857727317475340) (lf 5772001347) (lf 9076861023945032040484) (lf 11068532857727317475340)) (node (lf 130306960629957) (lf 774711499716657192) (lf 130306960629957) (lf 130306960629957)) (node (lf 1974385) (lf 1080963973643878454) (lf 1974385) (lf 1974385)) (node (lf 3309935) (lf 134152231018612) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1106053) (lf 3473791) (lf 1130517868833275972) (lf 1106053)) (node (lf 8707709974640019669132) (lf 6443155523) (lf 129754184122424) (lf 8707709974640019669132)) (node (lf 100949364644900102929465358) (lf 7527091329569755938856) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057660081) (lf 1144019866924679232) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1140957195) (lf 107212987547678) (lf 1062939679260966920) (lf 1140957195)) (node (lf 93089501971846011145191444) (lf 94564442800144) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 2056395) (lf 9371756731943835041836) (lf 2056395) (lf 2056395)) (node (lf 1139548160517701820) (lf 1144026463994642508) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1302683) (lf 1144008874291871788) (lf 7674593209172499939340) (lf 1302683)) (node (lf 1548349) (lf 5772050448) (lf 1548349) (lf 1548349)) (node (lf 15638241477) (lf 819750794927980590) (lf 15638241477) (lf 15638241477)) (node (lf 3522845) (lf 1130481581190922252) (lf 3522845) (lf 3522845))) (node (node (lf 8486322024707362447522) (lf 107215269298240) (lf 96768163627030) (lf 8486322024707362447522)) (node (lf 56630687899719) (lf 819742000042917918) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507057873101) (lf 98962489540660) (lf 132507057873101) (lf 132507057873101)) (node (lf 3375437) (lf 138004547862550) (lf 3375437) (lf 3375437)))) (node (node (node (lf 872488965) (lf 107214061027344) (lf 1044949473161969744) (lf 872488965)) (node (lf 131403519221927) (lf 139648916504672) (lf 1044942872669356088) (lf 131403519221927)) (node (lf 62128917192781) (lf 1080956277062434856) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727329415221) (lf 1135012667535818816) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1171471) (lf 878296496611885096) (lf 134152230699016) (lf 1171471)) (node (lf 31339772698647) (lf 819754091852234768) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826911) (lf 9298023798844391161900) (lf 1826911) (lf 1826911)) (node (lf 8523751489) (lf 1144052852273938510) (lf 8523751489) (lf 8523751489))) (node (node (lf 1581215) (lf 1080971124630487086) (lf 8560226075896518934540) (lf 1581215)) (node (lf 16980091053) (lf 6420223629252828135454) (lf 16980091053) (lf 16980091053)) (node (lf 7986798631) (lf 918829986596061230) (lf 7986798631) (lf 7986798631)) (node (lf 3457321) (lf 1130517865075179532) (lf 3457321) (lf 3457321))) (node (node (lf 10920940888539839889416) (lf 112163272884296) (lf 792724804888477732) (lf 10920940888539839889416)) (node (lf 44535120437257) (lf 1134993975838048286) (lf 44535120437257) (lf 44535120437257)) (node (lf 9298240007368016167084) (lf 1080962874132316212) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3424599) (lf 91267719954470) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1543577607) (lf 10939432976) (lf 1130537662727225452) (lf 1543577607)) (node (lf 106114751766697) (lf 819741997224149008) (lf 8707908152260916215888) (lf 106114751766697)) (node (lf 64327135043605) (lf 92365419872296) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975162423) (lf 1135019264605519944) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 96217938911367) (lf 107213658783784) (lf 1062963868517138440) (lf 96217938911367)) (node (lf 135252682399910) (lf 100062001020944) (lf 135252682399910) (lf 135252682399910)) (node (lf 942181) (lf 94563771990060) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 1135039055815114848) (lf 3293443) (lf 3293443))) (node (node (lf 88255274378863047984037892) (lf 98961818411060) (lf 9002749776382260445198) (lf 88255274378863047984037892)) (node (lf 17114341567) (lf 774706002561171486) (lf 17114341567) (lf 17114341567)) (node (lf 108807456308923179341512744) (lf 1080959575597367342) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359031) (lf 1130511268139532302) (lf 3359031) (lf 3359031))) (node (node (lf 90068884478223274941366282) (lf 112161125564492) (lf 1098968476816965668) (lf 90068884478223274941366282)) (node (lf 100344237589254090412032012) (lf 1134993975838146590) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507192090799) (lf 100061330079798) (lf 132507192090799) (lf 132507192090799)) (node (lf 3228003) (lf 107763951951940) (lf 3228003) (lf 3228003)))) (node (node (node (lf 40134926016521) (lf 139646432993296) (lf 78069083783176) (lf 40134926016521)) (node (lf 12148170899) (lf 918826688060915728) (lf 12148170899) (lf 12148170899)) (node (lf 1007709) (lf 7527055302971760164908) (lf 1007709) (lf 1007709)) (node (lf 16510779624) (lf 112155958034508) (lf 16510779624) (lf 16510779624))) (node (node (lf 5570207763) (lf 918841537910636588) (lf 96766418649100) (lf 5570207763)) (node (lf 1564861) (lf 131948912115728) (lf 1564861) (lf 1564861)) (node (lf 1925283) (lf 1144008871808598060) (lf 1925283) (lf 1925283)) (node (lf 3211535) (lf 10402332680) (lf 3211535) (lf 3211535))) (node (node (lf 25841275035655) (lf 100061330038838) (lf 1044913185855307790) (lf 25841275035655)) (node (lf 680003) (lf 8855220868584682405918) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 9372026949020989390894) (lf 16040943787) (lf 16040943787)) (node (lf 3440961) (lf 138002668584980) (lf 3440961) (lf 3440961))) (node (node (lf 97318390292645) (lf 131948912164931) (lf 1062946280223637542) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 6715398561528040243240) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211049) (lf 1135007169977679926) (lf 7584211049) (lf 7584211049)) (node (lf 3162487) (lf 138001863180344) (lf 3162487) (lf 3162487))))) (node (node (node (node (lf 1597573) (lf 3244417) (lf 1130533261996294212) (lf 1597573)) (node (lf 61026049810447) (lf 138546787303491) (lf 891820490170613828) (lf 61026049810447)) (node (lf 44535523156041) (lf 9371765736944066543656) (lf 44535523156041) (lf 44535523156041)) (node (lf 8892402629997261095088) (lf 918839883542921280) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5167521805) (lf 89620801650718) (lf 891803990382395400) (lf 5167521805)) (node (lf 134702322573477) (lf 810743593928343568) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510321749) (lf 819749695819005996) (lf 6510321749) (lf 6510321749)) (node (lf 8523735135) (lf 131948912214094) (lf 8523735135) (lf 8523735135))) (node (node (lf 156136825323532) (lf 810743594935025710) (lf 891809492638416908) (lf 156136825323532)) (node (lf 8389140541) (lf 139646433132560) (lf 8389140541) (lf 8389140541)) (node (lf 15906676901) (lf 8855256906177794457646) (lf 15906676901) (lf 15906676901)) (node (lf 3473695) (lf 1130493675819008012) (lf 3473695) (lf 3473695))) (node (node (lf 1384489) (lf 105559559266368) (lf 108863462883350) (lf 1384489)) (node (lf 15436669122) (lf 864777994706092062) (lf 15436669122) (lf 15436669122)) (node (lf 130307900154029) (lf 918833286473154612) (lf 130307900154029) (lf 130307900154029)) (node (lf 3408207) (lf 1130494776941264932) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1409392645) (lf 100066497314832) (lf 1130534362313244752) (lf 1409392645)) (node (lf 7010555477762724118670) (lf 1135039055815114819) (lf 7674737355146901635140) (lf 7010555477762724118670)) (node (lf 53331750363153) (lf 918826688598081576) (lf 53331750363153) (lf 53331750363153)) (node (lf 64328208916533) (lf 1135012667535835200) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 25839664226311) (lf 864783498371137576) (lf 127550328602632) (lf 25839664226311)) (node (lf 65424633258023) (lf 98961281417232) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510338079) (lf 94564443029548) (lf 6510338079) (lf 6510338079)) (node (lf 8389402689) (lf 131948912312404) (lf 8389402689) (lf 8389402689))) (node (node (lf 352291) (lf 1144009973803499566) (lf 747675606019391502) (lf 352291)) (node (lf 4362592303) (lf 756691604051656734) (lf 4362592303) (lf 4362592303)) (node (lf 15638257863) (lf 1135002771931070510) (lf 15638257863) (lf 15638257863)) (node (lf 3391789) (lf 1062934733606715404) (lf 3391789) (lf 3391789))) (node (node (lf 128104984289447) (lf 13086933064) (lf 8707610890496253411364) (lf 128104984289447)) (node (lf 7181295691) (lf 918821191174160414) (lf 7181295691) (lf 7181295691)) (node (lf 9298240007367613317292) (lf 1135006070466150452) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3440987) (lf 1130512369261789222) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2617368583) (lf 5771911184) (lf 1130537662861443182) (lf 2617368583)) (node (lf 864788446912544936) (lf 86866653331472) (lf 9076897092324469669996) (lf 864788446912544936)) (node (lf 102762974726246480931749908) (lf 92365419888680) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783987) (lf 138546787237960) (lf 17114783987) (lf 17114783987))) (node (node (lf 95668115988618) (lf 1144006675268616232) (lf 1099005860212703240) (lf 95668115988618)) (node (lf 35737953558569) (lf 105557948629008) (lf 35737953558569) (lf 35737953558569)) (node (lf 106994141370981130044981282) (lf 1144008871808450604) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3482023) (lf 129752774959212) (lf 3482023) (lf 3482023))) (node (node (lf 125905692598437) (lf 107214464090164) (lf 8560036925811680657422) (lf 125905692598437)) (node (lf 12819226783) (lf 8855211861385427648542) (lf 12819226783) (lf 12819226783)) (node (lf 16175145191) (lf 95663954755630) (lf 16175145191) (lf 16175145191)) (node (lf 3211577) (lf 1130531059349127182) (lf 3211577) (lf 3211577))) (node (node (lf 11745452171) (lf 1080976068271767619) (lf 8560226089090658467876) (lf 11745452171)) (node (lf 100344827939109294114897932) (lf 1134993975838162974) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773485231) (lf 1144014369366540342) (lf 140203773485231) (lf 140203773485231)) (node (lf 3211625) (lf 114361021718608) (lf 3211625) (lf 3211625)))) (node (node (node (lf 9740205152082650513412) (lf 774708756708950046) (lf 1062927584632881160) (lf 9740205152082650513412)) (node (lf 16308920467) (lf 92365419511824) (lf 16308920467) (lf 16308920467)) (node (lf 680011) (lf 783720899605282860) (lf 680011) (lf 680011)) (node (lf 1007731) (lf 1144026463994495052) (lf 1007731) (lf 1007731))) (node (node (lf 3556941843) (lf 94563637682220) (lf 96766418665484) (lf 3556941843)) (node (lf 2056381) (lf 112155823800336) (lf 2056381) (lf 2056381)) (node (lf 1876069) (lf 6715425586424339398702) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 138001997414408) (lf 3457297) (lf 3457297))) (node (node (lf 56628540203047) (lf 107214598307894) (lf 7674728318260832927758) (lf 56628540203047)) (node (lf 1728707) (lf 7527082316872943042590) (lf 1728707) (lf 1728707)) (node (lf 68726792478797) (lf 819754094670823476) (lf 68726792478797) (lf 68726792478797)) (node (lf 3547567) (lf 138004547862548) (lf 3547567) (lf 3547567))) (node (node (lf 97318390243469) (lf 138551552344142) (lf 936839987327336486) (lf 97318390243469)) (node (lf 44535523139655) (lf 783718699374067752) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129722695761) (lf 1144014369366655030) (lf 62129722695761) (lf 62129722695761)) (node (lf 3342711) (lf 138002668585016) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 1597575) (lf 86865915133968) (lf 1130517868967493702) (lf 1597575)) (node (lf 11142328850567594852390) (lf 131952334995552) (lf 1044943977013116998) (lf 11142328850567594852390)) (node (lf 53331750412361) (lf 864783493203755048) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986913395) (lf 105558754050112) (lf 7986913395) (lf 7986913395))) (node (node (lf 112711552835723) (lf 1080971123556745246) (lf 1098969576328445960) (lf 112711552835723)) (node (lf 134153036538034) (lf 918829986595848208) (lf 134153036538034) (lf 134153036538034)) (node (lf 6241820749) (lf 9297978762848117375020) (lf 6241820749) (lf 6241820749)) (node (lf 1148555360443678910) (lf 131948912230478) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1302559) (lf 95668451000366) (lf 1071953477733564428) (lf 1302559)) (node (lf 499757) (lf 139646433148944) (lf 499757) (lf 499757)) (node (lf 1892455) (lf 7527136368864564609070) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 138000521592844) (lf 3195173) (lf 3195173))) (node (node (lf 31338833174537) (lf 1080971125838446656) (lf 134148203675670) (lf 31338833174537)) (node (lf 126457193447558) (lf 864777995645616158) (lf 126457193447558) (lf 126457193447558)) (node (lf 139104396091597) (lf 98961818501172) (lf 139104396091597) (lf 139104396091597)) (node (lf 3211601) (lf 891802894427799588) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630683653) (lf 107215269134352) (lf 1130533264412213352) (lf 4630683653)) (node (lf 8781505959783715618958) (lf 1144046259834699888) (lf 8707800059272789360708) (lf 8781505959783715618958)) (node (lf 1712332) (lf 9298077839840896450600) (lf 1712332) (lf 1712332)) (node (lf 16980549861) (lf 1144019866924875840) (lf 16980549861) (lf 16980549861))) (node (node (lf 43433863553039) (lf 918826688060915747) (lf 1044942872669356040) (lf 43433863553039)) (node (lf 93696104730989123407855638) (lf 1135006070465789968) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8523604047) (lf 918828887218683948) (lf 8523604047) (lf 8523604047)) (node (lf 1729451533659799616) (lf 1144046255204073556) (lf 1729451533659799616) (lf 1729451533659799616))) (node (node (lf 1400995) (lf 819754092724666420) (lf 936826793187524622) (lf 1400995)) (node (lf 4228309023) (lf 9297915704756752678942) (lf 4228309023) (lf 4228309023)) (node (lf 16040911015) (lf 918829987267182638) (lf 16040911015) (lf 16040911015)) (node (lf 3408175) (lf 137998238924814) (lf 3408175) (lf 3408175))) (node (node (lf 1044931881915957412) (lf 138551552344136) (lf 1044931881579905060) (lf 1044931881915957412)) (node (lf 13758980235) (lf 9371864810638310735902) (lf 13758980235) (lf 13758980235)) (node (lf 62129856700463) (lf 9372080995515052818484) (lf 62129856700463) (lf 62129856700463)) (node (lf 3375457) (lf 1062940781927301158) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4765048839) (lf 13087014928) (lf 76967156219912) (lf 4765048839)) (node (lf 1080969475564863656) (lf 1080950779503951888) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 12618104422856248672326) (lf 1080956277062631464) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577781943) (lf 138546787303496) (lf 16577781943) (lf 16577781943))) (node (node (lf 44531361898509) (lf 810742501865848876) (lf 6051171644292049518604) (lf 44531361898509)) (node (lf 1405158271937314856) (lf 105558888153104) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1876163) (lf 1135001672419541036) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 137998238859272) (lf 3178761) (lf 3178761))) (node (node (lf 125906229502117) (lf 1144021519816441908) (lf 96766553161742) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 6715398556030482104350) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241449) (lf 95663954772014) (lf 15638241449) (lf 15638241449)) (node (lf 3391803) (lf 1098963530759962638) (lf 3391803) (lf 3391803))) (node (node (lf 24741897609229) (lf 1144026463994478659) (lf 9076734923155465437220) (lf 24741897609229)) (node (lf 114912724033677) (lf 1144001175227203614) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080995317913796782) (lf 8855355989767643299894) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3342697) (lf 129754184507500) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1006739467) (lf 810737553727979550) (lf 91262015422472) (lf 1006739467)) (node (lf 31339638579221) (lf 810742494416699408) (lf 31339638579221) (lf 31339638579221)) (node (lf 1810635) (lf 6715425585324827770924) (lf 1810635) (lf 1810635)) (node (lf 2056435) (lf 1135019264605585484) (lf 2056435) (lf 2056435))) (node (node (lf 5704687637) (lf 94564442988588) (lf 738667308461096972) (lf 5704687637)) (node (lf 2056383) (lf 1135019264605519888) (lf 2056383) (lf 2056383)) (node (lf 7047258149) (lf 810743596210094126) (lf 7047258149) (lf 7047258149)) (node (lf 3211543) (lf 138004279394312) (lf 3211543) (lf 3211543))) (node (node (lf 88859811120685952352403462) (lf 1144014371850010678) (lf 90163711868948) (lf 88859811120685952352403462)) (node (lf 97926090784102505085681668) (lf 810734800788160542) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 68726792429613) (lf 864790090273521716) (lf 68726792429613) (lf 68726792429613)) (node (lf 3342661) (lf 11812429846) (lf 3342661) (lf 3342661))) (node (node (lf 130304007577741) (lf 10939531348) (lf 1098969576328593446) (lf 130304007577741)) (node (lf 44535523106831) (lf 9371729708147047514152) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192107241) (lf 9298239977124063477814) (lf 132507192107241) (lf 132507192107241)) (node (lf 3375485) (lf 138004547862584) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 286727) (lf 3359103) (lf 891820486613844036) (lf 286727)) (node (lf 8707709976289488486564) (lf 139646433132611) (lf 108863462883384) (lf 8707709976289488486564)) (node (lf 61028197523471) (lf 9297969753449839362088) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507191877809) (lf 105559559307328) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11476787339) (lf 107212987498526) (lf 90163711868936) (lf 11476787339)) (node (lf 64325255864357) (lf 94563234840592) (lf 64325255864357) (lf 64325255864357)) (node (lf 2056415) (lf 810742497369554988) (lf 2056415) (lf 2056415)) (node (lf 1139548161054703836) (lf 1144026463994560588) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 47832446984199) (lf 1135001675037114412) (lf 792724803277864972) (lf 47832446984199)) (node (lf 2056363) (lf 131948912164880) (lf 2056363) (lf 2056363)) (node (lf 6778560549) (lf 7084369475098456277038) (lf 6778560549) (lf 6778560549)) (node (lf 3440925) (lf 138005084798984) (lf 3440925) (lf 3440925))) (node (node (lf 127005875314855) (lf 105558351306816) (lf 1108015258624950292) (lf 127005875314855)) (node (lf 125357547602052) (lf 7527091324072197799966) (lf 125357547602052) (lf 125357547602052)) (node (lf 110016824881924623630434348) (lf 98961281581108) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3342663) (lf 138002668584982) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597587) (lf 94562496643088) (lf 1130534361642156102) (lf 1597587)) (node (lf 131403519221931) (lf 138546787385411) (lf 1071984266475061352) (lf 131403519221931)) (node (lf 62127843434513) (lf 92364211814440) (lf 62127843434513) (lf 62127843434513)) (node (lf 16309182643) (lf 1144019866924728384) (lf 16309182643) (lf 16309182643))) (node (node (lf 112161729912970) (lf 1144001175226966046) (lf 127555160834056) (lf 112161729912970)) (node (lf 31339772796967) (lf 1080959575597105168) (lf 31339772796967) (lf 31339772796967)) (node (lf 1024093) (lf 864785692227010604) (lf 1024093) (lf 1024093)) (node (lf 8523849825) (lf 139646433230926) (lf 8523849825) (lf 8523849825))) (node (node (lf 12819095695) (lf 95663954616366) (lf 1098955282677432332) (lf 12819095695)) (node (lf 16980123837) (lf 1144046255204073488) (lf 16980123837) (lf 16980123837)) (node (lf 7449927751) (lf 8855301942174068244526) (lf 7449927751) (lf 7449927751)) (node (lf 3260711) (lf 1130512367516958732) (lf 3260711) (lf 3260711))) (node (node (lf 57727112224777) (lf 1144019866924638272) (lf 1071965570347876374) (lf 57727112224777)) (node (lf 44535120453641) (lf 918821190503039006) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307497500845) (lf 98962489638964) (lf 130307497500845) (lf 130307497500845)) (node (lf 3539285) (lf 96768164585510) (lf 3539285) (lf 3539285)))) (node (node (node (lf 107763146522757) (lf 112163272884240) (lf 1071986464089030764) (lf 107763146522757)) (node (lf 106114751783081) (lf 774706000279355408) (lf 8781695123058330501190) (lf 106114751783081)) (node (lf 5704933395) (lf 1080956277062484008) (lf 5704933395) (lf 5704933395)) (node (lf 2023543) (lf 112155823800392) (lf 2023543) (lf 2023543))) (node (node (lf 81605370651179753903570950) (lf 92365419511843) (lf 1071965570347876360) (lf 81605370651179753903570950)) (node (lf 1107989974220161190) (lf 100060793061392) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1585320401457348688) (lf 9298077842039919706156) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3219847) (lf 1135039055815114838) (lf 3219847) (lf 3219847))) (node (node (lf 29140078338053) (lf 98961281540148) (lf 7674584203072756809742) (lf 29140078338053)) (node (lf 12953575607) (lf 7084324430306089467934) (lf 12953575607) (lf 12953575607)) (node (lf 1908841) (lf 95663149400110) (lf 1908841) (lf 1908841)) (node (lf 3391797) (lf 96767426281486) (lf 3391797) (lf 3391797))) (node (node (lf 3154485291) (lf 112163272900684) (lf 1044925280483213348) (lf 3154485291)) (node (lf 59928820162573) (lf 1144001175227056158) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438094895) (lf 864791190456238134) (lf 69826438094895) (lf 69826438094895)) (node (lf 3539297) (lf 11812429880) (lf 3539297) (lf 3539297)))) (node (node (node (lf 22541129293831) (lf 138546787147792) (lf 738668406630367240) (lf 22541129293831)) (node (lf 3691405331) (lf 819747494782369808) (lf 3691405331) (lf 3691405331)) (node (lf 778333) (lf 6641611587432091074604) (lf 778333) (lf 778333)) (node (lf 2023669) (lf 1135039055815114824) (lf 2023669) (lf 2023669))) (node (node (lf 1225023080250851336) (lf 107213927022636) (lf 8559928838321111941132) (lf 1225023080250851336)) (node (lf 1007679) (lf 112155286896656) (lf 1007679) (lf 1007679)) (node (lf 1892515) (lf 1144008871808516140) (lf 1892515) (lf 1892515)) (node (lf 3358987) (lf 137999849668616) (lf 3358987) (lf 3358987))) (node (node (lf 8412526040113556504708) (lf 100060793167926) (lf 1098975075632054286) (lf 8412526040113556504708)) (node (lf 565315) (lf 783713202218582046) (lf 565315) (lf 565315)) (node (lf 7181262891) (lf 1135002771931267118) (lf 7181262891) (lf 7181262891)) (node (lf 3350935) (lf 10402332692) (lf 3350935) (lf 3350935))) (node (node (lf 11068532865973856059404) (lf 13086933070) (lf 96768163774502) (lf 11068532865973856059404)) (node (lf 130305886822541) (lf 7527046293573482151976) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946281) (lf 1135007169977630774) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342703) (lf 138005085290612) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1044942876092203076) (lf 1138821)) (node (lf 8707709976289488437388) (lf 13087014998) (lf 130853695766584) (lf 8707709976289488437388)) (node (lf 100949364644900102929432590) (lf 819747496795750440) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132506789224625) (lf 918839882334961728) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3020005387) (lf 86867056287774) (lf 1098968476816801800) (lf 3020005387)) (node (lf 93091568025198314593337380) (lf 1080958476085461008) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1663131) (lf 7084369473998944649260) (lf 1663131) (lf 1663131)) (node (lf 9335178535360133824700) (lf 9372026965513663807564) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1269907) (lf 1144008871808360492) (lf 8781397853597086302220) (lf 1269907)) (node (lf 4362575925) (lf 6443139088) (lf 4362575925) (lf 4362575925)) (node (lf 15638241445) (lf 819750795330633774) (lf 15638241445) (lf 15638241445)) (node (lf 3359007) (lf 76974068498444) (lf 3359007) (lf 3359007))) (node (node (lf 8486285992611741450374) (lf 105558888177728) (lf 891803990382395414) (lf 8486285992611741450374)) (node (lf 98530627489893313900199942) (lf 8855256897381701435422) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507057873069) (lf 1135006070465953844) (lf 132507057873069) (lf 132507057873069)) (node (lf 3391821) (lf 138004682096662) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1409359877) (lf 98966985670672) (lf 1130531063778312272) (lf 1409359877)) (node (lf 131403519221903) (lf 139646433230915) (lf 1044943972181000248) (lf 131403519221903)) (node (lf 53331750395921) (lf 1134999473396187176) (lf 53331750395921) (lf 53331750395921)) (node (lf 64329148440629) (lf 1144019866924777536) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 17043571204107) (lf 783718705078321192) (lf 107756703383560) (lf 17043571204107)) (node (lf 65424767508519) (lf 864790088797028368) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510338135) (lf 9371810775139363586092) (lf 6510338135) (lf 6510338135)) (node (lf 8523620417) (lf 6443155540) (lf 8523620417) (lf 8523620417))) (node (node (lf 1573022) (lf 1135002774548742190) (lf 8707800028486463782924) (lf 1573022)) (node (lf 1135012671898681516) (lf 6715371534432717832222) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6912794663) (lf 95663283568686) (lf 6912794663) (lf 6912794663)) (node (lf 3244331) (lf 1044920335097200652) (lf 3244331) (lf 3244331))) (node (node (lf 10920940896786378440712) (lf 10939383880) (lf 747687701855387684) (lf 10920940896786378440712)) (node (lf 57729259970569) (lf 1144001175227007006) (lf 57729259970569) (lf 57729259970569)) (node (lf 8855504637150434525356) (lf 1135006070466068532) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3539287) (lf 137999849816102) (lf 3539287) (lf 3539287)))) (node (node (node (lf 2617319431) (lf 5637693456) (lf 1108015261108060268) (lf 2617319431)) (node (lf 132503030833321) (lf 864777994168942608) (lf 9076861048134287851600) (lf 132503030833321)) (node (lf 12544308438262509879364) (lf 1080956277062533160) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 69826975031351) (lf 1144026463994478664) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 783713206178758790) (lf 1080956280485314600) (lf 1107999865461932040) (lf 783713206178758790)) (node (lf 1107989974220161190) (lf 1080963973643681808) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 827459) (lf 94564443078700) (lf 827459) (lf 827459)) (node (lf 3326211) (lf 1144046255204073568) (lf 3326211) (lf 3326211))) (node (node (lf 88255274414891845003001860) (lf 98962489376803) (lf 792724803412082702) (lf 88255274414891845003001860)) (node (lf 12819292335) (lf 774706002963824670) (lf 12819292335) (lf 12819292335)) (node (lf 13282128667113555558440) (lf 1135002771931119662) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3424567) (lf 936833944174329870) (lf 3424567) (lf 3424567))) (node (node (lf 11745468587) (lf 112156629106755) (lf 7674728330355460833316) (lf 11745468587)) (node (lf 100344827885064449117683724) (lf 1144001175227105310) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 140203907735783) (lf 100062001168438) (lf 140203907735783) (lf 140203907735783)) (node (lf 3309923) (lf 138001864065092) (lf 3309923) (lf 3309923)))) (node (node (node (lf 9740061023700435124228) (lf 139651063988240) (lf 882783596853706760) (lf 9740061023700435124228)) (node (lf 16308936883) (lf 92364211552272) (lf 16308936883) (lf 16308936883)) (node (lf 778323) (lf 783720898397323308) (lf 778323) (lf 778323)) (node (lf 2056315) (lf 112156629123148) (lf 2056315) (lf 2056315))) (node (node (lf 3422740499) (lf 94568939372588) (lf 76969572204556) (lf 3422740499)) (node (lf 1548467) (lf 138546787188752) (lf 1548467) (lf 1548467)) (node (lf 1990851) (lf 9298239971626505338924) (lf 1990851) (lf 1990851)) (node (lf 3244303) (lf 16844783624) (lf 3244303) (lf 3244303))) (node (node (lf 30239321546759) (lf 107214598225974) (lf 1062927584633225230) (lf 30239321546759)) (node (lf 1614019) (lf 9297942726354516951070) (lf 1614019) (lf 1614019)) (node (lf 9224444023324234301610) (lf 9372080992216517935150) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473729) (lf 127553751547924) (lf 3473729) (lf 3473729))) (node (node (lf 97318390292621) (lf 131954482479182) (lf 1098975077242667046) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 7084333443002902364200) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856913489) (lf 100062001283126) (lf 62129856913489) (lf 62129856913489)) (node (lf 3252619) (lf 138001997414456) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 3342721) (lf 1130534361507938372) (lf 1138823)) (node (lf 61027123585063) (lf 138551552344150) (lf 936856486444400708) (lf 61027123585063)) (node (lf 53331750412365) (lf 864783492264230952) (lf 53331750412365) (lf 53331750412365)) (node (lf 1085498367919390896) (lf 8855355995265201438784) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 42334217707533) (lf 86867861594142) (lf 936839987327189000) (lf 42334217707533)) (node (lf 134702859460773) (lf 819750793317302288) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510321741) (lf 819749695953223724) (lf 6510321741) (lf 6510321741)) (node (lf 115457101795695841518534718) (lf 138546787287118) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 156136825651220) (lf 864786796906020910) (lf 936845488912203788) (lf 156136825651220)) (node (lf 4094074925) (lf 6443155472) (lf 4094074925) (lf 4094074925)) (node (lf 16443547845) (lf 9297978763947629002798) (lf 16443547845) (lf 16443547845)) (node (lf 3490079) (lf 1130494775330652172) (lf 3490079) (lf 3490079))) (node (node (lf 31338833174565) (lf 107215269396544) (lf 114361021104150) (lf 31338833174565)) (node (lf 13356253318) (lf 7527136360068471586846) (lf 13356253318) (lf 13356253318)) (node (lf 139104396091621) (lf 8855355988668131672116) (lf 139104396091621) (lf 139104396091621)) (node (lf 3457359) (lf 96768030367780) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2483134469) (lf 100060054863888) (lf 1130537660848177232) (lf 2483134469)) (node (lf 8781505959783715651750) (lf 1135039060579942512) (lf 8560181070686570725444) (lf 8781505959783715651750)) (node (lf 62127843385361) (lf 918826688732299304) (lf 62127843385361) (lf 62127843385361)) (node (lf 16980549875) (lf 1144019866924793920) (lf 16980549875) (lf 16980549875))) (node (node (lf 43431850270727) (lf 878307491728326696) (lf 129749620293640) (lf 43431850270727)) (node (lf 65424633159703) (lf 98961818288144) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376054863) (lf 1080958476085690412) (lf 6376054863) (lf 6376054863)) (node (lf 7584096321) (lf 138546787385428) (lf 7584096321) (lf 7584096321))) (node (node (lf 417827) (lf 1144009971319988270) (lf 96766552883214) (lf 417827)) (node (lf 4362592287) (lf 756691604588527646) (lf 4362592287) (lf 4362592287)) (node (lf 15638257831) (lf 1144009971320029230) (lf 15638257831) (lf 15638257831)) (node (lf 3457325) (lf 1130533258238197772) (lf 3457325) (lf 3457325))) (node (node (lf 128104984289445) (lf 13087014984) (lf 9002758795676143108132) (lf 128104984289445)) (node (lf 5302214667) (lf 918821191845249054) (lf 5302214667) (lf 5302214667)) (node (lf 1957999) (lf 1144013269855109172) (lf 1957999) (lf 1957999)) (node (lf 3473755) (lf 1130517866820010022) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4764852231) (lf 13086933008) (lf 1130538762373087342) (lf 4764852231)) (node (lf 1080961229026328744) (lf 86867055984656) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 65426781003799) (lf 1080956277062549544) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577880247) (lf 139646433083464) (lf 16577880247) (lf 16577880247))) (node (node (lf 95668115988614) (lf 1144021519011135528) (lf 1108013059601661960) (lf 95668115988614)) (node (lf 35737953542185) (lf 918839882200645648) (lf 35737953542185) (lf 35737953542185)) (node (lf 1892581) (lf 94563772039212) (lf 1892581) (lf 1892581)) (node (lf 3514795) (lf 85221546491912) (lf 3514795) (lf 3514795))) (node (node (lf 99517145063557) (lf 1080962874132160564) (lf 8707610878401625505806) (lf 99517145063557)) (node (lf 17114325167) (lf 9297933719155262193694) (lf 17114325167) (lf 17114325167)) (node (lf 15638257833) (lf 1080959575597416494) (lf 15638257833) (lf 15638257833)) (node (lf 3277113) (lf 1062934733740933134) (lf 3277113) (lf 3277113))) (node (node (lf 15772016811) (lf 1080976073842098252) (lf 8707800041680603316260) (lf 15772016811)) (node (lf 130306155323595) (lf 1144001175227121694) (lf 130306155323595) (lf 130306155323595)) (node (lf 140203773452463) (lf 918834384776822838) (lf 140203773452463) (lf 140203773452463)) (node (lf 3228009) (lf 138002669371472) (lf 3228009) (lf 3228009)))) (node (node (node (lf 9740205152083120300038) (lf 878296495940796446) (lf 1071934784021839880) (lf 9740205152083120300038)) (node (lf 8929043885775664726162) (lf 1080956277062172688) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12765696389844770111562) (lf 8855220876281263800364) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 1007723) (lf 112155958083660) (lf 1007723) (lf 1007723))) (node (node (lf 5704425491) (lf 107213927137324) (lf 936825693675896844) (lf 5704425491)) (node (lf 1564851) (lf 112155958018064) (lf 1564851) (lf 1564851)) (node (lf 7315726437) (lf 7084360467899201519662) (lf 7315726437) (lf 7315726437)) (node (lf 3490065) (lf 114359611817992) (lf 3490065) (lf 3490065))) (node (node (lf 88858040197222780681601030) (lf 1080963973643788342) (lf 7674737325460087685134) (lf 88858040197222780681601030)) (node (lf 1613893) (lf 810734799580200990) (lf 1613893) (lf 1613893)) (node (lf 68727060930637) (lf 9297978767246163886132) (lf 68727060930637) (lf 68727060930637)) (node (lf 3178821) (lf 138005084798996) (lf 3178821) (lf 3178821))) (node (node (lf 130304007577765) (lf 139648916504654) (lf 1044926379994841126) (lf 130304007577765)) (node (lf 61028331806795) (lf 783718699910938664) (lf 61028331806795) (lf 61028331806795)) (node (lf 7584194641) (lf 1080963973644025910) (lf 7584194641) (lf 7584194641)) (node (lf 3449251) (lf 127553751547960) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204363) (lf 107212987154448) (lf 1044943973456347206) (lf 1204363)) (node (lf 11142328842320922066958) (lf 131948912312387) (lf 1044949474571255888) (lf 11142328842320922066958)) (node (lf 62127843434569) (lf 864783493874843688) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577896691) (lf 105558888267840) (lf 16577896691) (lf 16577896691))) (node (node (lf 112711552835717) (lf 1134996726899245086) (lf 11811618824) (lf 112711552835717)) (node (lf 134152566751396) (lf 95662746484752) (lf 134152566751396) (lf 134152566751396)) (node (lf 8389369941) (lf 864785691287486508) (lf 8389369941) (lf 8389369941)) (node (lf 1148555360443547838) (lf 138546787303502) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1288063580368977934) (lf 107214061289518) (lf 1107982274752593932) (lf 1288063580368977934)) (node (lf 8389107757) (lf 131948912312336) (lf 8389107757) (lf 8389107757)) (node (lf 7449944167) (lf 864786791201767470) (lf 7449944167) (lf 7449944167)) (node (lf 3309861) (lf 85221546852364) (lf 3309861) (lf 3309861))) (node (node (lf 57728185999399) (lf 1135012670153392192) (lf 891820483057057814) (lf 57728185999399)) (node (lf 44535120453701) (lf 864777996316704798) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104396091565) (lf 98962489589812) (lf 139104396091565) (lf 139104396091565)) (node (lf 3244369) (lf 1130517866685792292) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630814725) (lf 4832124944) (lf 1071984265065775208) (lf 4630814725)) (node (lf 8781505959233624260750) (lf 1144052854756982908) (lf 8781695121958818873412) (lf 8781505959233624260750)) (node (lf 16107839692) (lf 9371864816135868874792) (lf 16107839692) (lf 16107839692)) (node (lf 16980549813) (lf 9298239982621621616704) (lf 16980549813) (lf 16980549813))) (node (node (lf 25840603750411) (lf 918826693899681832) (lf 1071964470836232200) (lf 25840603750411)) (node (lf 93696104730988573316399126) (lf 1144013269854748688) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6375989279) (lf 918828887621337132) (lf 6375989279) (lf 6375989279)) (node (lf 1729450434148171840) (lf 1144052852273938516) (lf 1729450434148171840) (lf 1729450434148171840))) (node (node (lf 1466531) (lf 864790095440904244) (lf 1044913185855029262) (lf 1466531)) (node (lf 8523341879) (lf 9371702681051725103134) (lf 8523341879) (lf 8523341879)) (node (lf 16577781959) (lf 918829987938271278) (lf 16577781959) (lf 16577781959)) (node (lf 3440943) (lf 738675560569667598) (lf 3440943) (lf 3440943))) (node (node (lf 127554691580068) (lf 139651063988296) (lf 1062946280089419812) (lf 127554691580068)) (node (lf 1679437) (lf 86867190595614) (lf 1679437) (lf 1679437)) (node (lf 69826438324271) (lf 864791188845625398) (lf 69826438324271) (lf 69826438324271)) (node (lf 3408225) (lf 1130533259983028262) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11208351879) (lf 131952334995472) (lf 747674506507681800) (lf 11208351879)) (node (lf 1466419) (lf 1134993975837704208) (lf 1466419) (lf 1466419)) (node (lf 12617996332616565440534) (lf 1134999473396383784) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140204310421687) (lf 139646433149000) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 44531361898505) (lf 810742495423397932) (lf 6124958620587021942796) (lf 44531361898505)) (node (lf 499763) (lf 105559559241744) (lf 499763) (lf 499763)) (node (lf 1876131) (lf 1144008871808499756) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 16844488712) (lf 3211529) (lf 3211529))) (node (node (lf 6641602578041397330052) (lf 864791194952532022) (lf 882802293517877262) (lf 6641602578041397330052)) (node (lf 12953575601) (lf 7084333437505344225310) (lf 12953575601) (lf 12953575601)) (node (lf 16175145129) (lf 1080959575597432878) (lf 16175145129) (lf 16175145129)) (node (lf 3440955) (lf 137999849668628) (lf 3440955) (lf 3440955))) (node (node (lf 59926403915789) (lf 1144026468625399884) (lf 8707908128071660404772) (lf 59926403915789)) (node (lf 130306960662733) (lf 9298239963929923944478) (lf 130306960662733) (lf 130306960662733)) (node (lf 1144046262788374702) (lf 9298077847537477845046) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3195245) (lf 138004548419692) (lf 3195245) (lf 3195245)))) (node (node (node (lf 5033271307) (lf 810734798842003486) (lf 108856348950536) (lf 5033271307)) (node (lf 64325255864371) (lf 819749693805658128) (lf 64325255864371) (lf 64325255864371)) (node (lf 2056413) (lf 7084360466799689891884) (lf 2056413) (lf 2056413)) (node (lf 2056427) (lf 1144026463994544204) (lf 2056427) (lf 2056427))) (node (node (lf 30238650327059) (lf 107213927219244) (lf 7305649320498383061004) (lf 30238650327059)) (node (lf 1466539) (lf 1144026463994478608) (lf 1466539) (lf 1466539)) (node (lf 7315693637) (lf 810743596881182766) (lf 7315693637) (lf 7315693637)) (node (lf 3277079) (lf 129752774836232) (lf 3277079) (lf 3277079))) (node (node (lf 100617059377319) (lf 107215269199936) (lf 936838887815544852) (lf 100617059377319)) (node (lf 97926681079912863791333380) (lf 8855247890182446678046) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930162339885) (lf 864790090944610356) (lf 59930162339885) (lf 59930162339885)) (node (lf 3162439) (lf 16845766678) (lf 3162439) (lf 3162439))) (node (node (lf 103915460010125) (lf 6443139139) (lf 8707908129171172032550) (lf 103915460010125)) (node (lf 61028331806735) (lf 7084360464600666636328) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192107217) (lf 9372026953419035902006) (lf 132507192107217) (lf 132507192107217)) (node (lf 3391869) (lf 130852286480440) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 548871) (lf 3383707) (lf 1130512371275055172) (lf 548871)) (node (lf 8707655931444491223180) (lf 139651063988308) (lf 114361021104184) (lf 8707655931444491223180)) (node (lf 100949364644900102929465414) (lf 9371756729744811786280) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057856721) (lf 1080969471201968192) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7453250302387237781643) (lf 89620801503262) (lf 936838887815544840) (lf 7453250302387237781643)) (node (lf 64325255864341) (lf 94563637493776) (lf 64325255864341) (lf 64325255864341)) (node (lf 1826971) (lf 8855247897879028072492) (lf 1826971) (lf 1826971)) (node (lf 1139548161054703804) (lf 1080976068271931468) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10256632915856606773254) (lf 1135001672419401772) (lf 747674507715854348) (lf 10256632915856606773254)) (node (lf 2056347) (lf 138546787237904) (lf 2056347) (lf 2056347)) (node (lf 15906709733) (lf 819750794525327406) (lf 15906709733) (lf 15906709733)) (node (lf 3473693) (lf 138005219033096) (lf 3473693) (lf 3473693))) (node (node (lf 127005875364007) (lf 107215269249088) (lf 891802890870751254) (lf 127005875364007)) (node (lf 1026932878448541828) (lf 819741998834958366) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 110016824881924623227781164) (lf 98961684234292) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3244363) (lf 138004279394326) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7158066364012550996100) (lf 107213926793232) (lf 1130537660177088582) (lf 7158066364012550996100)) (node (lf 105015240155303) (lf 138551552344160) (lf 1108015262517346412) (lf 105015240155303)) (node (lf 53331750395977) (lf 92364614467624) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224480056519836713138) (lf 105559559405632) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 918828891447050372) (lf 1144021518340046878) (lf 129754184122376) (lf 918828891447050372)) (node (lf 31339772796951) (lf 1135002771930857488) (lf 31339772796951) (lf 31339772796951)) (node (lf 16980353229) (lf 864785692898099244) (lf 16980353229) (lf 16980353229)) (node (lf 8523849793) (lf 1135039055815114830) (lf 8523849793) (lf 8523849793))) (node (node (lf 14966579343) (lf 107214061436974) (lf 1107962482066391052) (lf 14966579343)) (node (lf 12685058221) (lf 1144052852273938448) (lf 12685058221) (lf 12685058221)) (node (lf 7449927719) (lf 9298023799943902789678) (lf 7449927719) (lf 7449927719)) (node (lf 3309863) (lf 936833944040112140) (lf 3309863) (lf 3309863))) (node (node (lf 57728185999369) (lf 1144021520621748288) (lf 1107994367903711254) (lf 57728185999369)) (node (lf 57729259986953) (lf 86866653675550) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104127393965) (lf 1144013269855010868) (lf 139104127393965) (lf 139104127393965)) (node (lf 3359063) (lf 138000521805862) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1105927) (lf 10939383824) (lf 1130534364192292972) (lf 1105927)) (node (lf 132503030849705) (lf 783713199668314128) (lf 9076843028238220197958) (lf 132503030849705)) (node (lf 133055068520594) (lf 1134999473396236328) (lf 133055068520594) (lf 133055068520594)) (node (lf 69826975260727) (lf 112156629106760) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 81605370723237347941498886) (lf 92369916264488) (lf 1107994367903711240) (lf 81605370723237347941498886)) (node (lf 135252682399922) (lf 100061195714576) (lf 135252682399922) (lf 135252682399922)) (node (lf 843877) (lf 9371864818334892130348) (lf 843877) (lf 843877)) (node (lf 3227907) (lf 1144046255204073558) (lf 3227907) (lf 3227907))) (node (node (lf 55528894341157) (lf 107214463942708) (lf 8560027918612425900046) (lf 55528894341157)) (node (lf 12953575599) (lf 774706002158518302) (lf 12953575599) (lf 12953575599)) (node (lf 13282160193960349040712) (lf 95663283617838) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424565) (lf 96766553710606) (lf 3424565) (lf 3424565))) (node (node (lf 3154468875) (lf 112155823800387) (lf 1062939679261130788) (lf 3154468875)) (node (lf 59928551661581) (lf 86867861733406) (lf 59928551661581) (lf 59928551661581)) (node (lf 110620845065368920025317422) (lf 8855301946572114755638) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3162467) (lf 11812167736) (lf 3162467) (lf 3162467)))) (node (node (node (lf 40133315338247) (lf 138551552344080) (lf 747675606019325960) (lf 40133315338247)) (node (lf 7717969971) (lf 864783491727163408) (lf 7717969971) (lf 7717969971)) (node (lf 761939) (lf 6715398563727063498796) (lf 761939) (lf 761939)) (node (lf 2023657) (lf 1144046255204073544) (lf 2023657) (lf 2023657))) (node (node (lf 1225023080250834952) (lf 918828892922937388) (lf 9076437672385918910476) (lf 1225023080250834952)) (node (lf 417835) (lf 5235081232) (lf 417835) (lf 417835)) (node (lf 1990891) (lf 1080958476085887020) (lf 1990891) (lf 1990891)) (node (lf 3195149) (lf 11812429832) (lf 3195149) (lf 3195149))) (node (node (lf 1368103) (lf 107214598160438) (lf 882783596854050830) (lf 1368103)) (node (lf 581699) (lf 783713202352799774) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 1144009971320225838) (lf 16040960235) (lf 16040960235)) (node (lf 3375425) (lf 16844783636) (lf 3375425) (lf 3375425))) (node (node (lf 90673421238057828838834188) (lf 6443089987) (lf 936845490657034278) (lf 90673421238057828838834188)) (node (lf 8707854109071898132676) (lf 774711500119310376) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584211053) (lf 100062001266742) (lf 7584211053) (lf 7584211053)) (node (lf 3457393) (lf 135251742646390) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1130531062973005892) (lf 1204357)) (node (lf 1433647) (lf 131948912230467) (lf 134152230699064) (lf 1433647)) (node (lf 100949364644899552838074382) (lf 819747497601056808) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1085498367919587536) (lf 918839882737614912) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1140957189) (lf 86867190505502) (lf 96768163627016) (lf 1140957189)) (node (lf 93091568025198314593337364) (lf 1135001672419213328) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956932425629850) (lf 7527091331768779194412) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089087) (lf 9372081008709192351820) (lf 2089087) (lf 2089087))) (node (node (lf 1269899) (lf 1144021519279570988) (lf 96766418944012) (lf 1269899)) (node (lf 4362575917) (lf 131948912214032) (lf 4362575917) (lf 4362575917)) (node (lf 16443613413) (lf 819750795464851502) (lf 16443613413) (lf 16443613413)) (node (lf 3408159) (lf 137998104690700) (lf 3408159) (lf 3408159))) (node (node (lf 8486322021408760414342) (lf 107215269314624) (lf 936839987327189014) (lf 8486322021408760414342)) (node (lf 98531217785703672605851654) (lf 9297978755151535980574) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104127639757) (lf 1144013269854912564) (lf 139104127639757) (lf 139104127639757)) (node (lf 3457357) (lf 138005219033110) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483101701) (lf 107214463729680) (lf 1062963871671484496) (lf 2483101701)) (node (lf 131403384971407) (lf 139651063988320) (lf 1062977062656868408) (lf 131403384971407)) (node (lf 62127843418129) (lf 1144006672785145896) (lf 62127843418129) (lf 62127843418129)) (node (lf 68727329300533) (lf 105559559422016) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 25839664226315) (lf 878297596123529256) (lf 108856349229064) (lf 25839664226315)) (node (lf 65424767508503) (lf 98960878764048) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510338127) (lf 918828887084433452) (lf 6510338127) (lf 6510338127)) (node (lf 8389533793) (lf 138546787303508) (lf 8389533793) (lf 8389533793))) (node (node (lf 303139) (lf 1135002771931029550) (lf 9076861010750892507148) (lf 303139)) (node (lf 1564735) (lf 7084306415907579953182) (lf 1564735) (lf 1564735)) (node (lf 16040927463) (lf 95663954657326) (lf 16040927463) (lf 16040927463)) (node (lf 3326251) (lf 1044912087619141644) (lf 3326251) (lf 3326251))) (node (node (lf 97318121824421) (lf 13086867528) (lf 7674593222366639472676) (lf 97318121824421)) (node (lf 57729796874249) (lf 918821190637289502) (lf 57729796874249) (lf 57729796874249)) (node (lf 9298240007368015970476) (lf 1144013269855027252) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3359067) (lf 1130511269750145062) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4764803079) (lf 13086916624) (lf 1108015258960576620) (lf 4764803079)) (node (lf 132504104607917) (lf 86866250678288) (lf 9076861061328427384936) (lf 132504104607917)) (node (lf 12544200348022960848916) (lf 1134999473396285480) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 13798732086116386390070) (lf 6443089992) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 86871016292486) (lf 1134999476013858856) (lf 1062977062656868360) (lf 86871016292486)) (node (lf 35737953558581) (lf 1135007169977434128) (lf 35737953558581) (lf 35737953558581)) (node (lf 843843) (lf 1080958476085739564) (lf 843843) (lf 843843)) (node (lf 3350935) (lf 1144052852273938528) (lf 3350935) (lf 3350935))) (node (node (lf 99517413531813) (lf 98966986031156) (lf 747675607227482126) (lf 99517413531813)) (node (lf 12819292319) (lf 774706003098042398) (lf 12819292319) (lf 12819292319)) (node (lf 13282160193960348811304) (lf 1144009971320078382) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3473719) (lf 936826796073680910) (lf 3473719) (lf 3473719))) (node (node (lf 11611234443) (lf 112163273048140) (lf 7674737337554715590692) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 86867861749790) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192058031) (lf 1080963973643829302) (lf 132507192058031) (lf 132507192058031)) (node (lf 3342691) (lf 108863463579718) (lf 3342691) (lf 3342691)))) (node (node (node (lf 9740205138888510980100) (lf 756694358199435294) (lf 936826793187459080) (lf 9740205138888510980100)) (node (lf 12282388627) (lf 92364614205456) (lf 12282388627) (lf 12282388627)) (node (lf 778315) (lf 783720898799976492) (lf 778315) (lf 778315)) (node (lf 1024123) (lf 1080976068271784012) (lf 1024123) (lf 1024123))) (node (node (lf 14161436819) (lf 107213927071788) (lf 936825693675880460) (lf 14161436819)) (node (lf 1548459) (lf 139646433034256) (lf 1548459) (lf 1548459)) (node (lf 1990819) (lf 9372026947921477763116) (lf 1990819) (lf 1990819)) (node (lf 3375377) (lf 107762541953032) (lf 3375377) (lf 3375377))) (node (node (lf 56628540153895) (lf 100066497658934) (lf 1071934784022183950) (lf 56628540153895)) (node (lf 1630403) (lf 9371729702649489375262) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 7084369478396991160372) (lf 1941613) (lf 1941613)) (node (lf 3506497) (lf 138004279394324) (lf 3506497) (lf 3506497))) (node (node (lf 130304007577771) (lf 138549404860494) (lf 1107982276497424422) (lf 130304007577771)) (node (lf 8707854107422429315212) (lf 783718698971414568) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211025) (lf 1080963973643943990) (lf 7584211025) (lf 7584211025)) (node (lf 3277175) (lf 114359611818040) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 1204359) (lf 13087014947) (lf 1130537660042870852) (lf 1204359)) (node (lf 61026049777679) (lf 139651063988310) (lf 1044942877501489220) (lf 61026049777679)) (node (lf 62127843434573) (lf 7527136365566029725736) (lf 62127843434573) (lf 62127843434573)) (node (lf 1085498367650955440) (lf 9298077853035035983936) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5167751181) (lf 107212987695134) (lf 1044926379994693640) (lf 5167751181)) (node (lf 103366241173668) (lf 864786790262095888) (lf 103366241173668) (lf 103366241173668)) (node (lf 8389402717) (lf 819749696624312364) (lf 8389402717) (lf 8389402717)) (node (lf 140204310388959) (lf 139646433132622) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 156136825651212) (lf 878307492130979886) (lf 1044931879969292300) (lf 156136825651212)) (node (lf 499765) (lf 131948912230416) (lf 499765) (lf 499765)) (node (lf 16443547813) (lf 9371765740242601426990) (lf 16443547813) (lf 16443547813)) (node (lf 3522847) (lf 96767426265100) (lf 3522847) (lf 3522847))) (node (node (lf 22542605918217) (lf 1080969474624847936) (lf 135251742343190) (lf 22542605918217)) (node (lf 126457193447558) (lf 864777995108745246) (lf 126457193447558) (lf 126457193447558)) (node (lf 132507057823949) (lf 9298077846437966217268) (lf 132507057823949) (lf 132507057823949)) (node (lf 3539279) (lf 90170355810340) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4630618117) (lf 107214597963792) (lf 1130538760359821392) (lf 4630618117)) (node (lf 8781442908838841073806) (lf 1144046257687216240) (lf 8781541999571487998020) (lf 8781442908838841073806)) (node (lf 62128917192721) (lf 918826689403387944) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662517) (lf 1080969471202164800) (lf 16443662517) (lf 16443662517))) (node (node (lf 25840603766799) (lf 92369916067880) (lf 891820483057057800) (lf 25840603766799)) (node (lf 93694038668630720082395158) (lf 98962489376784) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8523604055) (lf 1135001672419442732) (lf 8523604055) (lf 8523604055)) (node (lf 1729451534465237088) (lf 139646433230932) (lf 1729451534465237088) (lf 1729451534465237088))) (node (node (lf 1351843) (lf 1144021519413788718) (lf 78069083848718) (lf 1351843)) (node (lf 8523358271) (lf 756691605259616286) (lf 8523358271) (lf 8523358271)) (node (lf 16577847527) (lf 918829986730311726) (lf 16577847527) (lf 16577847527)) (node (lf 3506477) (lf 1130534357749841932) (lf 3506477) (lf 3506477))) (node (node (lf 96768366002340) (lf 131954482479176) (lf 96768029556772) (lf 96768366002340)) (node (lf 99740291179273090748661770) (lf 8855355976573503766558) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574799) (lf 9298239976024551850036) (lf 69826572574799) (lf 69826572574799)) (node (lf 3539291) (lf 1044926383417786406) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2617434119) (lf 10939531280) (lf 1130538762775740532) (lf 2617434119)) (node (lf 1080969475564880044) (lf 86867190202384) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 65427317907479) (lf 1134999473396301864) (lf 65427317907479) (lf 65427317907479)) (node (lf 17114783975) (lf 6443139144) (lf 17114783975) (lf 17114783975))) (node (node (lf 783713206178758790) (lf 783720904101576748) (lf 1108015258624950280) (lf 783713206178758790)) (node (lf 1405154423445291048) (lf 105558351282192) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1925349) (lf 94564443127852) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 137998104625160) (lf 3547567) (lf 3547567))) (node (node (lf 125906229469349) (lf 1144013272338382900) (lf 8781397854696597929998) (lf 125906229469349)) (node (lf 17114325151) (lf 9371720695450234617886) (lf 17114325151) (lf 17114325151)) (node (lf 16175145189) (lf 1135002771931168814) (lf 16175145189) (lf 16175145189)) (node (lf 3326265) (lf 1130533258372415502) (lf 3326265) (lf 3326265))) (node (node (lf 8633859947400709554314) (lf 1135019269370642508) (lf 8781587017975575740452) (lf 8633859947400709554314)) (node (lf 114912724082829) (lf 1080950779504492574) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144046262788374758) (lf 918834385179476022) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3260777) (lf 127555161251944) (lf 3260777) (lf 3260777)))) (node (node (node (lf 9740205152083120300036) (lf 783715955963707422) (lf 1098956382188716040) (lf 9740205152083120300036)) (node (lf 1482805) (lf 1134999473395925008) (lf 1482805) (lf 1482805)) (node (lf 1827037) (lf 9297942734051098345516) (lf 1827037) (lf 1827037)) (node (lf 2072827) (lf 112156629172300) (lf 2072827) (lf 2072827))) (node (node (lf 46732801122323) (lf 94564442800163) (lf 6125057699778824273932) (lf 46732801122323)) (node (lf 1564843) (lf 112156629106704) (lf 1564843) (lf 1564843)) (node (lf 7852597349) (lf 7527082325669036064814) (lf 7852597349) (lf 7852597349)) (node (lf 3522833) (lf 138002668584968) (lf 3522833) (lf 3522833))) (node (node (lf 88859811084653856798556166) (lf 1135007172595253302) (lf 8781587005880947834894) (lf 88859811084653856798556166)) (node (lf 46734412161093) (lf 810734799982854174) (lf 46734412161093) (lf 46734412161093)) (node (lf 68727060930605) (lf 7527136372163099492404) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195205) (lf 138005219033108) (lf 3195205) (lf 3195205))) (node (node (lf 103915728511117) (lf 139651063988302) (lf 1062940778772758566) (lf 103915728511117)) (node (lf 44535523139599) (lf 783718700582027304) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584161873) (lf 1135007169977778230) (lf 7584161873) (lf 7584161873)) (node (lf 3187075) (lf 138004279394360) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335435) (lf 92369915805712) (lf 1130531063107223622) (lf 1335435)) (node (lf 11142328850567594852366) (lf 131954482479200) (lf 1062963873080770640) (lf 11142328850567594852366)) (node (lf 44535523123217) (lf 9298023796645367906344) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662515) (lf 105559559356480) (lf 16443662515) (lf 16443662515))) (node (node (lf 94567463469188) (lf 1134993975838007326) (lf 107763951239176) (lf 94567463469188)) (node (lf 1098981675319574692) (lf 95663149137936) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 761941) (lf 7527136367765052981292) (lf 761941) (lf 761941)) (node (lf 1148555359906676926) (lf 139646433149006) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1288081174635470870) (lf 95668451049518) (lf 882782497342423052) (lf 1288081174635470870)) (node (lf 1024061) (lf 138546787385360) (lf 1024061) (lf 1024061)) (node (lf 7986815079) (lf 864786791604420654) (lf 7986815079) (lf 7986815079)) (node (lf 3326245) (lf 76974068793356) (lf 3326245) (lf 3326245))) (node (node (lf 57727112241161) (lf 1135012667535679552) (lf 936857579513495574) (lf 57727112241161)) (node (lf 57729259987013) (lf 8855301933377975222302) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507057627309) (lf 1080962874132250676) (lf 132507057627309) (lf 132507057627309)) (node (lf 3375445) (lf 1044925283906158628) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074117765) (lf 10939334672) (lf 1130534363923857512) (lf 11074117765)) (node (lf 97318524526761) (lf 1144052852273938499) (lf 9076861041537218084932) (lf 97318524526761)) (node (lf 1966289) (lf 92364614516776) (lf 1966289) (lf 1966289)) (node (lf 16443547829) (lf 9372026958916594040896) (lf 16443547829) (lf 16443547829))) (node (node (lf 25840603750407) (lf 918841537642201128) (lf 1107993268392067080) (lf 25840603750407)) (node (lf 135801968418983) (lf 864791188308672528) (lf 135801968418983) (lf 135801968418983)) (node (lf 8523603999) (lf 918828887755554860) (lf 8523603999) (lf 8523603999)) (node (lf 3162371) (lf 131948912312406) (lf 3162371) (lf 3162371))) (node (node (lf 1351717) (lf 864790088998453300) (lf 6125057700878335901710) (lf 1351717)) (node (lf 4228243487) (lf 6420241643651337650206) (lf 4228243487) (lf 4228243487)) (node (lf 16577781927) (lf 8855355985369596788782) (lf 16577781927) (lf 16577781927)) (node (lf 3457327) (lf 747682759824424974) (lf 3457327) (lf 3457327))) (node (node (lf 127555161366694) (lf 112155421147171) (lf 1098975077108449316) (lf 127555161366694)) (node (lf 44535388921925) (lf 86867861684254) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076637231) (lf 7527136373262611120182) (lf 61030076637231) (lf 61030076637231)) (node (lf 3473761) (lf 1130534359494672422) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13355835527) (lf 131948912074768) (lf 96766418583560) (lf 13355835527)) (node (lf 3691421747) (lf 1144001175226662928) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248672278) (lf 1144006672785342504) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204310323383) (lf 131948912312392) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 44531361882121) (lf 819749701120606252) (lf 792711609138135052) (lf 44531361882121)) (node (lf 499755) (lf 1080969471201902608) (lf 499755) (lf 499755)) (node (lf 1925351) (lf 94564443144236) (lf 1925351) (lf 1925351)) (node (lf 3260681) (lf 16844505096) (lf 3260681) (lf 3260681))) (node (node (lf 8412526040113757855906) (lf 864791188510081078) (lf 891809492772634638) (lf 8412526040113757855906)) (node (lf 12953559217) (lf 783713201413275678) (lf 12953559217) (lf 12953559217)) (node (lf 1080992019110461608) (lf 1135002771931185198) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3473723) (lf 11812429844) (lf 3473723) (lf 3473723))) (node (node (lf 11068316684945203691532) (lf 5637783619) (lf 9003056033251550101540) (lf 11068316684945203691532)) (node (lf 121510062301325) (lf 9372026940224896368670) (lf 121510062301325) (lf 121510062301325)) (node (lf 1144046262788341934) (lf 9371864823832450269238) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3244397) (lf 130853696135278) (lf 3244397) (lf 3244397)))) (node (node (node (lf 5033517067) (lf 819744752982736926) (lf 114354578178056) (lf 5033517067)) (node (lf 29140480991253) (lf 864785690750451728) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810587) (lf 7527082324569524437036) (lf 1810587) (lf 1810587)) (node (lf 2072701) (lf 112156629188684) (lf 2072701) (lf 2072701))) (node (node (lf 47830836371475) (lf 1080958479508570156) (lf 8560027917512914272268) (lf 47830836371475)) (node (lf 1466523) (lf 5637783568) (lf 1466523) (lf 1466523)) (node (lf 7315693605) (lf 8855247898978539700270) (lf 7315693605) (lf 7315693605)) (node (lf 3326231) (lf 138004547862536) (lf 3326231) (lf 3326231))) (node (node (lf 96218610196615) (lf 918839888039215168) (lf 91263223513108) (lf 96218610196615)) (node (lf 97926681115941660810297348) (lf 9297969747952281223198) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68726792233005) (lf 8855301945472603127860) (lf 68726792233005) (lf 68726792233005)) (node (lf 3211591) (lf 16844783638) (lf 3211591) (lf 3211591))) (node (node (lf 130304812884133) (lf 13087014996) (lf 9003056034351061729318) (lf 130304812884133)) (node (lf 61028197556295) (lf 810740296735686696) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192107185) (lf 9372080996614564446262) (lf 132507192107185) (lf 132507192107185)) (node (lf 3416479) (lf 138004682096696) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 936856485035114564) (lf 77978150488493595035746308)) (node (lf 8707709976289488486540) (lf 6443155491) (lf 127555160834104) (lf 8707709976289488486540)) (node (lf 100948774286038799349235726) (lf 819747495990444072) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057856689) (lf 1135012667535720512) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1155085) (lf 86866653634590) (lf 1044925280483049480) (lf 1155085)) (node (lf 64324987297813) (lf 94563771711504) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728667) (lf 9297969755648862617644) (lf 1728667) (lf 1728667)) (node (lf 1139548161054572732) (lf 1135019264605683788) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10256777044238822162438) (lf 1135014320024813612) (lf 7305658327697637818380) (lf 10256777044238822162438)) (node (lf 9224227824150015983770) (lf 139646433083408) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443580645) (lf 7527091332868290822190) (lf 16443580645) (lf 16443580645)) (node (lf 3490077) (lf 698136016963354636) (lf 3490077) (lf 3490077))) (node (node (lf 6715398561535624495238) (lf 105558753960000) (lf 936838887815544854) (lf 6715398561535624495238)) (node (lf 47834058006599) (lf 819741999371829278) (lf 47834058006599) (lf 47834058006599)) (node (lf 139104396091627) (lf 98961818452020) (lf 139104396091627) (lf 139104396091627)) (node (lf 3293515) (lf 129752774836246) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1089541) (lf 95668450738192) (lf 1130538759688732742) (lf 1089541)) (node (lf 97318524477583) (lf 139646433230883) (lf 891820483057057848) (lf 97318524477583)) (node (lf 44535388905489) (lf 92365419773992) (lf 44535388905489) (lf 44535388905489)) (node (lf 2007157) (lf 1080969471202066496) (lf 2007157) (lf 2007157))) (node (node (lf 112161729912964) (lf 774711505823563816) (lf 130853695766536) (lf 112161729912964)) (node (lf 65424767508531) (lf 1144009971319816208) (lf 65424767508531) (lf 65424767508531)) (node (lf 16913244364) (lf 8855301941074556616748) (lf 16913244364) (lf 16913244364)) (node (lf 8523751521) (lf 1144046255204073550) (lf 8523751521) (lf 8523751521))) (node (node (lf 999903581552459918) (lf 1080959575597277230) (lf 7674728317161321299980) (lf 999903581552459918)) (node (lf 16980091061) (lf 6346436652957855711262) (lf 16980091061) (lf 16980091061)) (node (lf 7986798663) (lf 9371810776238875213870) (lf 7986798663) (lf 7986798663)) (node (lf 3326247) (lf 936825696562053132) (lf 3326247) (lf 3326247))) (node (node (lf 10920724715757726105608) (lf 112161125400648) (lf 1108015258624950294) (lf 10920724715757726105608)) (node (lf 57729796874309) (lf 86867861635102) (lf 57729796874309) (lf 57729796874309)) (node (lf 9298240007368016167116) (lf 98962489655348) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3408215) (lf 91269867438118) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1006706695) (lf 13086867472) (lf 1099008061853302892) (lf 1006706695)) (node (lf 132504104607919) (lf 810734797835190288) (lf 9076861042636729712710) (lf 132504104607919)) (node (lf 64327135158341) (lf 1144006672785195048) (lf 64327135158341) (lf 64327135158341)) (node (lf 65428660084791) (lf 1080976068271767624) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 96217938911371) (lf 92365419733032) (lf 1044949469739221000) (lf 96217938911371)) (node (lf 135252212596902) (lf 100061329932304) (lf 135252212596902) (lf 135252212596902)) (node (lf 876645) (lf 94563637772332) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 1144052852273938518) (lf 3285391) (lf 3285391))) (node (node (lf 88253503491431971867082756) (lf 98961684193332) (lf 8707601871202370748430) (lf 88253503491431971867082756)) (node (lf 12953575583) (lf 7527046288075924013086) (lf 12953575583) (lf 12953575583)) (node (lf 13282160193960349040680) (lf 95663954706478) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3473717) (lf 85221681070094) (lf 3473717) (lf 3473717))) (node (node (lf 7181033515) (lf 112163272966220) (lf 1071946878650089508) (lf 7181033515)) (node (lf 100344827939109294114947140) (lf 1080950779504394270) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203907735787) (lf 9298023804341949300790) (lf 140203907735787) (lf 140203907735787)) (node (lf 3195235) (lf 16845766712) (lf 3195235) (lf 3195235)))) (node (node (node (lf 22541129293829) (lf 139648916504592) (lf 96766552817672) (lf 22541129293829)) (node (lf 12282405043) (lf 92363808899088) (lf 12282405043) (lf 12282405043)) (node (lf 761931) (lf 7084333445201925619756) (lf 761931) (lf 761931)) (node (lf 2007273) (lf 1144052852273938504) (lf 2007273) (lf 2007273))) (node (node (lf 1543675923) (lf 918828887084392492) (lf 738667307118788620) (lf 1543675923)) (node (lf 11585104751533025017898) (lf 6443040784) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1925315) (lf 1135001672419639340) (lf 1925315) (lf 1925315)) (node (lf 3162383) (lf 16845766664) (lf 3162383) (lf 3162383))) (node (node (lf 30239724216359) (lf 100061195821110) (lf 936826793187803150) (lf 30239724216359)) (node (lf 614467) (lf 783713203023888414) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 9298239972726016966702) (lf 16040943819) (lf 16040943819)) (node (lf 3408193) (lf 138001863180308) (lf 3408193) (lf 3408193))) (node (node (lf 11068532865973856010252) (lf 13087014990) (lf 1044931881714122790) (lf 11068532865973856010252)) (node (lf 8117504253868195217548) (lf 774711501327269928) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856946257) (lf 1080963973643927606) (lf 62129856946257) (lf 62129856946257)) (node (lf 3482023) (lf 138005219508342) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3211649) (lf 1062957274601717828) (lf 1335429)) (node (lf 61026049810471) (lf 131954482479190) (lf 135251742343224) (lf 61026049810471)) (node (lf 1712209) (lf 9297978760649094119464) (lf 1712209) (lf 1712209)) (node (lf 1085498367919587504) (lf 918839882871832640) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3020038157) (lf 107212987613214) (lf 91263223513096) (lf 3020038157)) (node (lf 93091568025196665124454420) (lf 1144008871808172048) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1810525) (lf 819749695416352812) (lf 1810525) (lf 1810525)) (node (lf 8523800687) (lf 6443139150) (lf 8523800687) (lf 8523800687))) (node (node (lf 156134677839884) (lf 810743601377476654) (lf 882802293383659532) (lf 156134677839884)) (node (lf 532541) (lf 138546787287056) (lf 532541) (lf 532541)) (node (lf 15906676933) (lf 819750796135940142) (lf 15906676933) (lf 15906676933)) (node (lf 3440927) (lf 137998104707084) (lf 3440927) (lf 3440927))) (node (node (lf 8486322024707295297670) (lf 105564055797824) (lf 11811618838) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 9371765731446508404766) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104127639725) (lf 918833285265195060) (lf 139104127639725) (lf 139104127639725)) (node (lf 3359055) (lf 747687708499165220) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630585349) (lf 100059182293008) (lf 1130533262801600592) (lf 4630585349)) (node (lf 131403384938639) (lf 1135039058432458864) (lf 1108015258624950328) (lf 131403384938639)) (node (lf 62128917192777) (lf 918826688195428392) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727329169461) (lf 1080969471202082880) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 43431850270731) (lf 810740302842593320) (lf 114354578456584) (lf 43431850270731)) (node (lf 30239992635415) (lf 918833285130780688) (lf 30239992635415) (lf 30239992635415)) (node (lf 8523620447) (lf 94563771940908) (lf 8523620447) (lf 8523620447)) (node (lf 8389533761) (lf 139646433149012) (lf 8389533761) (lf 8389533761))) (node (node (lf 319523) (lf 1135014320159031342) (lf 96766552866830) (lf 319523)) (node (lf 4362592311) (lf 7527028273677414498334) (lf 4362592311) (lf 4362592311)) (node (lf 16577798375) (lf 1080959575597318190) (lf 16577798375) (lf 16577798375)) (node (lf 3375405) (lf 1130531059214909452) (lf 3375405) (lf 3375405))) (node (node (lf 128104447402149) (lf 13086916680) (lf 8560036937906308562980) (lf 128104447402149)) (node (lf 5302231115) (lf 918821191039942686) (lf 5302231115) (lf 5302231115)) (node (lf 9298226494919463764140) (lf 1080962874132398132) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3391835) (lf 891803993939427366) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1543626759) (lf 5771649040) (lf 1130538762238869612) (lf 1543626759)) (node (lf 132504104607913) (lf 918821190502694928) (lf 9076870070726705397868) (lf 132504104607913)) (node (lf 12544308438262509879316) (lf 1144006672785244200) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13798700558169410289718) (lf 131948912164936) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 95667109314694) (lf 1135014319756378152) (lf 1071984262045827080) (lf 95667109314694)) (node (lf 31339772813353) (lf 1144014369366392848) (lf 31339772813353) (lf 31339772813353)) (node (lf 843811) (lf 1135001672419491884) (lf 843811) (lf 843811)) (node (lf 3449251) (lf 9372081028500401651824) (lf 3449251) (lf 3449251))) (node (node (lf 95119098552453) (lf 98962489499700) (lf 7674593210272011567118) (lf 95119098552453)) (node (lf 17114325175) (lf 774706003769131038) (lf 17114325175) (lf 17114325175)) (node (lf 13282160193960214593576) (lf 95663283666990) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3178809) (lf 1044920335231418382) (lf 3178809) (lf 3178809))) (node (node (lf 15772000427) (lf 1080976071694614604) (lf 9002902910864219226148) (lf 15772000427)) (node (lf 100344827939107644646129676) (lf 1080950779504410654) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140203907735727) (lf 1135007169977581622) (lf 140203907735727) (lf 140203907735727)) (node (lf 3178857) (lf 138001998282822) (lf 3178857) (lf 3178857)))) (node (node (node (lf 79791760605864921497911300) (lf 878294296917508126) (lf 1044913185854963720) (lf 79791760605864921497911300)) (node (lf 16308953267) (lf 92364748423184) (lf 16308953267) (lf 16308953267)) (node (lf 1007711) (lf 783720898934194220) (lf 1007711) (lf 1007711)) (node (lf 1040507) (lf 1135019264605536332) (lf 1040507) (lf 1040507))) (node (node (lf 115460667555987) (lf 94568939421740) (lf 1044912086343385100) (lf 115460667555987)) (node (lf 1548443) (lf 112155421147152) (lf 1548443) (lf 1548443)) (node (lf 8929278100447367282850) (lf 9372080991117006307372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408145) (lf 138001863180296) (lf 3408145) (lf 3408145))) (node (node (lf 30239724199943) (lf 100062001127478) (lf 1098956382189060110) (lf 30239724199943)) (node (lf 1663171) (lf 7084360459103108497438) (lf 1663171) (lf 1663171)) (node (lf 68727060930667) (lf 819754093999734836) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522881) (lf 129752774836244) (lf 3522881) (lf 3522881))) (node (node (lf 103915728511141) (lf 138546787237955) (lf 882796790993584166) (lf 103915728511141)) (node (lf 8707854109071898083468) (lf 7527055300772736909352) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194665) (lf 1135007169977696310) (lf 7584194665) (lf 7584194665)) (node (lf 3309943) (lf 114357464334392) (lf 3309943) (lf 3309943))))) (node (node (node (node (lf 1335431) (lf 89620801110032) (lf 1130538759554515012) (lf 1335431)) (node (lf 11142112669538808283150) (lf 131948912312355) (lf 936857585956028486) (lf 11142112669538808283150)) (node (lf 44535523155985) (lf 864783492666884136) (lf 44535523155985) (lf 44535523155985)) (node (lf 1085497268139327664) (lf 9371864829330008408128) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 81000834017446539126980612) (lf 1080950779504255006) (lf 1062940778772611080) (lf 81000834017446539126980612)) (node (lf 1098981675319574692) (lf 95662343831568) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 794717) (lf 8855256905078282829868) (lf 794717) (lf 794717)) (node (lf 1148555360443678942) (lf 6443155534) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1279072875734794252) (lf 918829992434565166) (lf 1062946278478807052) (lf 1279072875734794252)) (node (lf 8389107765) (lf 138546787303440) (lf 8389107765) (lf 8389107765)) (node (lf 15369543845) (lf 864786790799114286) (lf 15369543845) (lf 15369543845)) (node (lf 3178789) (lf 96766419492876) (lf 3178789) (lf 3178789))) (node (node (lf 57727112241189) (lf 1080969471201927232) (lf 108856349229078) (lf 57727112241189)) (node (lf 126457193447558) (lf 864777995511398430) (lf 126457193447558) (lf 126457193447558)) (node (lf 132507057823917) (lf 9371864822732938641460) (lf 132507057823917) (lf 132507057823917)) (node (lf 3178833) (lf 137999715598372) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483200005) (lf 105564055535632) (lf 1062977065811017832) (lf 2483200005)) (node (lf 8781505959783715651726) (lf 1144046255204073539) (lf 8560226106682844512324) (lf 8781505959783715651726)) (node (lf 101553901283135817486237712) (lf 8855355982071061905448) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 139104664576181) (lf 1135012667535917120) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 43432789811215) (lf 107213658587176) (lf 936856480001851400) (lf 43432789811215)) (node (lf 93696104730989123407855654) (lf 1080962874132037648) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6376054815) (lf 1144008871808401452) (lf 6376054815) (lf 6376054815)) (node (lf 1729451534465237056) (lf 1135039055815114836) (lf 1729451534465237056) (lf 1729451534465237056))) (node (node (lf 1368227) (lf 819754099167117364) (lf 891790796242731022) (lf 1368227)) (node (lf 4228309039) (lf 8855193846986918133790) (lf 4228309039) (lf 4228309039)) (node (lf 16040911047) (lf 918829987132964910) (lf 16040911047) (lf 16040911047)) (node (lf 3359023) (lf 1130537656284774412) (lf 3359023) (lf 3359023))) (node (node (lf 1044931881915957412) (lf 138546787188803) (lf 936845490522816548) (lf 1044931881915957412)) (node (lf 15772262603) (lf 9298077834343338311710) (lf 15772262603) (lf 15772262603)) (node (lf 69826572574767) (lf 9372026952319524274228) (lf 69826572574767) (lf 69826572574767)) (node (lf 3318163) (lf 1130531060959739942) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764917767) (lf 6442999824) (lf 639588113840177160) (lf 4764917767)) (node (lf 1080969475564880040) (lf 86867861291024) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 65426780905495) (lf 1144006672785260584) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783927) (lf 6443155528) (lf 17114783927) (lf 17114783927))) (node (node (lf 9346855575561) (lf 878297596391964716) (lf 639588114377064460) (lf 9346855575561)) (node (lf 1405158271937331240) (lf 105558753935376) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1990885) (lf 1080958476085788716) (lf 1990885) (lf 1990885)) (node (lf 3383707) (lf 85221680726024) (lf 3383707) (lf 3383707))) (node (node (lf 99517413499013) (lf 1144013269854871604) (lf 9002758783581515202574) (lf 99517413499013)) (node (lf 1581121) (lf 6641611579735509680158) (lf 1581121) (lf 1581121)) (node (lf 132506789388457) (lf 1144009971320127534) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359035) (lf 1130534357884059662) (lf 3359035) (lf 3359035))) (node (node (lf 1417261) (lf 1144026466477916236) (lf 9002947946860493013028) (lf 1417261)) (node (lf 130306155323589) (lf 1134993975838244894) (lf 130306155323589) (lf 130306155323589)) (node (lf 9372026984762366017710) (lf 918834385984782390) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3309929) (lf 138004279984232) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1138699) (lf 878297595452440606) (lf 3758260232) (lf 1138699)) (node (lf 31339638579237) (lf 783720896249823248) (lf 31339638579237) (lf 31339638579237)) (node (lf 1810643) (lf 9371729710346070769708) (lf 1810643) (lf 1810643)) (node (lf 2089211) (lf 1080976068271833164) (lf 2089211) (lf 2089211))) (node (node (lf 3556941829) (lf 94568939520044) (lf 792723703766220812) (lf 3556941829)) (node (lf 1564827) (lf 1080976068271767568) (lf 1564827) (lf 1564827)) (node (lf 7047258181) (lf 810743595673223214) (lf 7047258181) (lf 7047258181)) (node (lf 3162391) (lf 127553751547912) (lf 3162391) (lf 3162391))) (node (node (lf 88859811120682653817520134) (lf 1135007169977540662) (lf 9076861011850404134926) (lf 88859811120682653817520134)) (node (lf 46734412128261) (lf 810734800117071902) (lf 46734412128261) (lf 46734412128261)) (node (lf 62129722466349) (lf 864790089736650804) (lf 62129722466349) (lf 62129722466349)) (node (lf 3227973) (lf 137999849668630) (lf 3227973) (lf 3227973))) (node (node (lf 130304812916909) (lf 5772050499) (lf 1071947978161717286) (lf 130304812916909)) (node (lf 61028331806791) (lf 9297942731852075089960) (lf 61028331806791) (lf 61028331806791)) (node (lf 13577312605488510992464) (lf 1144014369366736950) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3219847) (lf 129752774836280) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597579) (lf 107213658325008) (lf 1062958374113345606) (lf 1597579)) (node (lf 11142328850567594819598) (lf 138546787385379) (lf 1098992670099800144) (lf 11142328850567594819598)) (node (lf 62128917192783) (lf 9371810772940340330536) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880275) (lf 1080969471202017344) (lf 16577880275) (lf 16577880275))) (node (node (lf 112159649513604) (lf 1135014319085289502) (lf 108863462883336) (lf 112159649513604)) (node (lf 134153036538020) (lf 95663283355664) (lf 134153036538020) (lf 134153036538020)) (node (lf 8389369933) (lf 864785691690139692) (lf 8389369933) (lf 8389369933)) (node (lf 9408965512754617893054) (lf 131948912312398) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1288081174635470862) (lf 95663149309998) (lf 936825693676175372) (lf 1288081174635470862)) (node (lf 12953559221) (lf 139646433230864) (lf 12953559221) (lf 12953559221)) (node (lf 7047274567) (lf 864786791738638382) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 137998104985612) (lf 3162407) (lf 3162407))) (node (node (lf 31338833158153) (lf 1135014321366990912) (lf 1044943972181000214) (lf 31338833158153)) (node (lf 40136939708425) (lf 9298023791147809767454) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127590605) (lf 1135006070466002996) (lf 139104127590605) (lf 139104127590605)) (node (lf 3391829) (lf 1062939682415673380) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221601413) (lf 13086818320) (lf 1130537662458789992) (lf 13221601413)) (node (lf 106114751783085) (lf 1144052856904466556) (lf 8560226107782356140102) (lf 106114751783085)) (node (lf 16107839692) (lf 92364748734504) (lf 16107839692) (lf 16107839692)) (node (lf 139104664461493) (lf 9372081002112122585152) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 43433863667727) (lf 92369916117032) (lf 936857579513495560) (lf 43433863667727)) (node (lf 135802505322663) (lf 100060390408208) (lf 135802505322663) (lf 135802505322663)) (node (lf 17114587295) (lf 918828888426643500) (lf 17114587295) (lf 17114587295)) (node (lf 3187075) (lf 138546787385430) (lf 3187075) (lf 3187075))) (node (node (lf 29140078370853) (lf 878307492533633076) (lf 792723703900438542) (lf 29140078370853)) (node (lf 8523341871) (lf 6641602572536254922782) (lf 8523341871) (lf 8523341871)) (node (lf 15503777959) (lf 9298077843139431333934) (lf 15503777959) (lf 15503777959)) (node (lf 3506479) (lf 747675611723776014) (lf 3506479) (lf 3506479))) (node (node (lf 127555161366692) (lf 112161125417036) (lf 891802890870915108) (lf 127555161366692)) (node (lf 59928820162629) (lf 1080950779504345118) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438291503) (lf 864791189248278582) (lf 69826438291503) (lf 69826438291503)) (node (lf 3490145) (lf 1130537658029604902) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13356032135) (lf 131954482479120) (lf 936825693675814920) (lf 13356032135)) (node (lf 3557187603) (lf 774711497837576208) (lf 3557187603) (lf 3557187603)) (node (lf 12618104422856248573974) (lf 9372026945722454507560) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1144050111280365750) (lf 138546787385416) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1224988445433233416) (lf 864785697394393132) (lf 639588116658765836) (lf 1224988445433233416)) (node (lf 516147) (lf 1135012667535654928) (lf 516147) (lf 516147)) (node (lf 1990887) (lf 1080958476085805100) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 90170355646472) (lf 3293449) (lf 3293449))) (node (node (lf 8412490009117514285188) (lf 878307492667850806) (lf 936845489046421518) (lf 8412490009117514285188)) (node (lf 106115624304816) (lf 7527055295275178770462) (lf 106115624304816) (lf 106115624304816)) (node (lf 7449976939) (lf 1144009971320143918) (lf 7449976939) (lf 7449976939)) (node (lf 3506491) (lf 11812167700) (lf 3506491) (lf 3506491))) (node (node (lf 11068532865973856059428) (lf 13086916686) (lf 9003074047650059616292) (lf 11068532865973856059428)) (node (lf 130306155323533) (lf 9372080983420424912926) (lf 130306155323533) (lf 130306155323533)) (node (lf 1144045712696983726) (lf 100062001217590) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3285391) (lf 138004682637422) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9814001136676590682123) (lf 864777994370547742) (lf 747687700647411720) (lf 9814001136676590682123)) (node (lf 64324987412517) (lf 94562832187408) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827027) (lf 810742496161595436) (lf 1827027) (lf 1827027)) (node (lf 8389566573) (lf 1080976068271849548) (lf 8389566573) (lf 8389566573))) (node (node (lf 47832446984211) (lf 1080958476085649452) (lf 8707601870102859120652) (lf 47832446984211)) (node (lf 2056371) (lf 5772001296) (lf 2056371) (lf 2056371)) (node (lf 7852564549) (lf 9297969756748374245422) (lf 7852564549) (lf 7852564549)) (node (lf 3375389) (lf 130852286480392) (lf 3375389) (lf 3375389))) (node (node (lf 127005338443943) (lf 918841539252813888) (lf 11811618836) (lf 127005338443943)) (node (lf 125358017388738) (lf 9371756724247253647390) (lf 125358017388738) (lf 125358017388738)) (node (lf 110016824881924623630630988) (lf 9298023803242437673012) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3227975) (lf 138001863180310) (lf 3227975) (lf 3227975))) (node (node (lf 130303739076749) (lf 131948912214083) (lf 9076861025044543668262) (lf 130303739076749)) (node (lf 61028197556239) (lf 7527082322370501181480) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192074449) (lf 918839882200711232) (lf 132507192074449) (lf 132507192074449)) (node (lf 3506557) (lf 138005084799032) (lf 3506557) (lf 3506557)))))))
set_option maxRecDepth 524288 in
private def p40476 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d6e3db8724a6b312041f2535789e6152a9aad2f70f9d4b3e02f92cea6a7186c28984eea6a30acc99f534f8ec61f642a3534d8a4e115c1c7534ba66201349a4c7d7268f01c4164c7b70dbd0b1e16382f305911d3e096874ea67f04bc99f5345825e0aac0cd8177260615329a1c69b0bbd1bae3f586eaa68304bc0cc8175260e01c299fc52100aa05da1c8c36d07214cf609780e7055205dc99dc1070e461bee3ef86fa853f01741ca429b853e0bac14d52a980be4aa299cd3390d621aac630533998b61a9462e533788f611d41a7869aa66b195c3635333826a00f40ad45b1816e02e459445ad8b6213542d647338fce1cca998c51f0a954cbe0e1821ca65b145c0b1532b81020272895c09322554ca61a582c09cd7108c21a842d1cd54c9e3b187d8a64b143c94a4149825a00cc0ed8148a64702040655321810202821e8c34507a11d8617387710ec11d2e3f9874aa63f080c10581cd013d4c76040809ea637043404f53198102033298bc139039a0092980c04d26014c561558176a627005c27753118a564c3e1b2838ca61b0d9402c838ea617099c1835309826e14e427753078bba1b62982c06f0e331c643fb86daa60717743e7530186ca0e3403792ff8ef61fd436c52fd875a0e8477852fb883e10d453547a18fe61e8230fc4ef0cf2187c24652f99d7a2c542108e9886f70d8c1bd52f78fea1dea97ac47d09160f9a979c12d02914bc61b184f7074e0dea3a7c28109f200dc0a5469d85aa1c7c3fa874e814f12fc1aa869c8147028c00580a6a5df10ac07052ed867a02fc08f52eb869219dc328869aa5d31efc3e0876c87a3072c11f823687970f2c23383d0a5cf19dc1a4869ca34b11748d1c6cf0e1d46865ec86a117a9467e8cf8e391c6a1a8471b519fa33e3b2c3528ec8a33f1aa43578ecc8d131294344519d8cea1a1c344861b0a1a13ba8cbc2470c1d1b0e36d86c1800e1b0c36051938cee194434d847f0c49464640187b8a30b0d4c1f051378a120dfa3a9c50b035e1572032c68f1859001627c81488007018c0249193009a0114025918b2322011c89b82272336467c09b8005234614e40c581ad230a13e4000800301ba467430185d90aca46840ed81490e321b0c3e880650bde153a002c04923260134022804b231646440239137044e466c8cf851b0b6604dc0318065000a062c0c3853d234a1a3c61686c7869e4a6a002c04923260134022804b231646440239137044e466c8cf80dd233a00140318065000600040d69185232e13e42a587d10faa1b0c36387190ea6052416b81d703b60d5c12a860923414b9629b8398a5c7180c069519b826e14cc0d8818a8fd3146c2f4854c8d7f1d3c3a986bf0d8e1fa43ea864f0992152a34fd18d0ea10f8633b869e831f1f7c3a940058542037403180650092012c0268047008a000c00080052326467489b919b2322462c1138137031e061c26984dd0a3214cc0d6919f230a13e42a587d10d861c640a481d703b60f848d052d186d604d4020802487c30f5c30485aa870b143c1f08384a273145c0208380800b44e4150806300ca0124025804d008a464c8c8918b026e063c0c385390a6606b48d1919f000a46128c9c045072546363fb87188e3b14c41cc40058a3613dc0018001000a152c04987d902921b36366871c810b0434042513981ba0124025804725a244e48c9439386da0e4a89cd139044e4632968c06300ca0124025804d008a10f496882450482023c5f052e18a6e14fc11952df8d4632d296ec6a70d4633aa96dd2971e854b6630e8640a5af053c01252d58946125c67352d3896212ec66552d1a3224624967c36d25814aee1a2835e8e174aec38552cd8da21c42935c34525651e4e9358792a597119c26152c98cee1a72963c5650ba94b163568b9ea58719dc0c785390a7a1a7a960c53f07294afe09b818ea57b0c84124835e8f1f1e3c95dc8050f714ae625f867702121a741158126a56f072c11b46d78f1e1b5c3dc84c287330db41cc52b582522d3a959c32106bd4ac60e5859b040d4abe2b681de800b146c00252ad900a1e3a3eec7eb0fb920463f58810a55719d434447758fee1dd2954c53f03194a9e3dc87a5900a1e92952c6f30f754a8e20586d18da21e4a398c7fd0e611b3e36787a8a543090c1af529f894a0fb294ec7450fe61c0a94dc6770d310016002800109ee0dec2a592998eea1fdc3e852978212043406652958aca16a2949c1cb04654a460e585a302a2080a947c4d309aa1752946d2590ffd1f9636887e4a51704e409d8306a513072c103528785da08ca942c67506521694345526d865e49b2941c6d10de20382380c7670de71ff438046d38da61bca940c14d064a080293fc7670e871ff43a1527d86de0dc4246483d907e20f401243d587aa123293dc31b0946495a93cc44108b949de2ba81e2a4eb099c939c1cb064a0c1a938c4a302254976231925ca4df0c941048207029a095a936c25d05711dbe38b85dd8fea1c7a2edc08701c1034e2ed84dd0bb90346068801301a51b5636a876e8e831b543a047c58d7e1f14268526b8fce2022934c21d24cf202439ec7e70e791cde40287368ff71ff43fd52658eca498e402870aa4c3202c389c7c10e25200e4028802a4bf0bac161525d88ce102292dc325040549663698706a4af023c08a925581c2494e38087fd0ddd) (ReplayFast.packedGroup 6 0x62a3f5c0bb0d811f9e29093448fbf012c9a047cd874a4d2a38fc1990e3d1f2e18c92568d7f148435f47c98a464cfa34cc04b0d31063602b818c8f8304dc96147bf863649da22ac36b08a90e5615583948f6f0dac9a947b586ca4d323d9c05926fd001609680048d0319b43404147825a051a0a5c12d02950de61b183788f5f0b349364179825e05e20b9c12f02e50e3e1b2838e82eb04bc0ba46938cde1a4a3b8c23d25210e2e1b2838a8e2b1dc438a47098ee21c2237ac7710de91d8e3e087be8d8b1d8c36246cb8ec61b2a3aac7630ea91b863b186e08eb31edc3ac46c98f6e1b223c0c7b70f011e363f3878c8e531f9c39446f18fce1bc23a2c7f30e891d6e3fe875a8dc71ff4371478b8ffa1e2a3aec8050eb901fe402807e8e9320143a447ad8fbe1fb21dac7eb076907263f581c88f371fac3cd46e58fee1b9235ec7f50d7913463e684d08f0f1f2c26847858f921342239c7b508e51d7e3d984728ebb1eb4239475b8f5e11ca1dac78507691d663c383b485cf1d7c173472d8eb60b9a395c75d05cd1b8e3ac82e683931cac0e446c58e5a072203fc6e300fd001e36280068d7b1af400346c98d92001a365c6cb000d476627285a8a39b14ac02c83f9261d472e29b8390a383014c9c551ad80b24db214fc36d053d461e09a932c829313f40a4517b80b24c42344c6750d1144de25d92ec8e9f06843a7438586d60e123a9c36b226d1a6e299875281df042c07746258cf218920eac13903a91a5e33b86968d0f19dc34d418b826e062a0c4c1370311058e09a816282c304d40b0415d826a05720afc13502bd061e09b81868ad719ec2b546858cea1a1a341c6750d09111633a868284e704ec139437186e211120adc13502b5049e08481268d1719d4345438186d60e021bfc36b06fd44e602d9380814f19dc053508586d644e2602c4a5250911561ec838084170094270818a82ef1484097845502ed081610282ed04151fc62f185448ef7143c3bd47ef869649d2383c70705ce1f043af47278ec61c9a3d8c19b0fdd193e30c84570566193a3d4d3030a911bf629a856509dd193e083864f0fe21bf236fc4730f52117235fc19b00e61156981854a88a7147c15684570d7e0b5a1cbd3550a91018e031908526ca42149c286df00c642141d291cd238245ec1d591cb230e1ec41b58543072e146429d853f23b20b1c8d681bb055a301499e845308aa303460584910986112c9b1c7bb0f3f1ff43cf535d805e01c29adc11902554c56380835886fb0d8c1be52c18bd2152236fc6df270a421236fd1c10dbe4c5484246dfa10a4e1436f47d9825e05da36fc6df0f6e1c943ec836d00c6461c3f791ad00be4b023f7c12f0a421fba99fc12f271608549b447d98fb2473299dc53526ed475e06b806e8fb342140269315210a461c031804d06ca1b843b187830fb24d348ec933109ea198c8eb5327805601c23d8c06300be4d8c8d6933f23ad1ea63d487f30f61475627a9330a3a34a6499851b78dc24c9c2a44f9ba60e01aa294c0552679018e8e880630a620e421cac199009614a49bd43838a6208961b6805f0729018e8428225001200648e6806323a20e7c8e585090705301614286988fb71fdc3ed4225a39a47443328667210a475c8ec91c1009a45ec14d8285236e1a6411291ac8d330664155869d00e508968ec806323a23e6c9b3919b03624754112868f0d3230140348aba8dcf1fd43734d87809a039c159845726764db23abc8050eae0b9a031d1d100c6361c02f91ad210a01148e0819926ba199403891d90dbe4d6c0394d879b0e47429c7c11901a11bae20186eb27154e3628285650bf216aa9c5c52308064c3a9c4c4e50bb14e0e19382949b0f461c8e691c10cce475c8bd829b050a19948ec84571b0d4dfe154936c80c7018c84252a9826e4aa29bdc0730c32193c3f88726a2870c84100477f86d60e0a375c0c50dd61dfa37bc4d50bb10e363fa86f680c74744031838c8fdf0aa40bb477b86d64dfa0c6c4cb0992131422b934d055a1e049bd864e80c71dec8e091b7033246b40c88063270614cc09b818d05424d9c8ea919b2286148c3c087b70fde199433391d923ae1a3c30c864c80e704bc039477ba70619943bd53878abe16029c2c049230d4e0e38e91cca703089c8cd536b89c2138c012477ba3b201349b5877b0fea1b649ae804d00e14dae1b2936aa6ff00fc1f18380a6fb0db42978396a62b4d740385143a6ce450c8ea8523261d0afe32884ee857b0af415f8306871b474498a838d238214140c88199235a46dc29986070ab91fc63b187f08f8f1fdc3e384d0a6f71edc3f75373826e06328e9c6db00d90e3638e91d3071a47023f0c081019d0e368e6804d06ca06440cc91ad236e04dc299818b26ce450c10691d50abe148c1c687810f6e1f842f285c4a62b474438e937280eb04bc02580738a524c52000c073000201d29bcc363005e0df29bbc5650bb14dd62fc852d0bb14dce8e891cd009a0d949ae866500de476437087630f064daa9b8c6f30e194dbe0e98306a2874d9c11391d50806450a9b6c12f0a5605da9b5d34d230d1c7e09782a902ee1c7c3fa86d900e54da63c0935b02e94d9e114919aa6cb06948e0534fa69e1c9a99fc2a9050a1a7499f5363801200642898382a6c31dec3fa935f8db201c29aec02b22f507ae0fa81eb060d)) (q (ReplayFast.packedGroup 6 0x240c4819121aa025c827904b245e067c8f0815f02c207bc0f48267060e0d3c06940c3a61e0e2c06184cf2679089604b82290a7245dc112924d26ce06c4300805f0312491c1ee86e50dba063c91782a105ae0d5c12b43dda1aa0e7c8cd855c844b025c29c917721aa0f7437283a5044a491a372d0d5008e475c89686e523c200b403846e5a1aa06b40f8803d02be145c9ae923c87bb025c114853921aa45dc023904f20961b6497b83dd23c206b40c581890012017c92383a50a3e4c3c1fc924b0c064b8c2ec834f09aa15a40af816103de4c2a1eec6db231a48bc3a79182812f1b949d883dd225a025c86a87d70592000486a809707ba44b49d893c28dcb493c04b93b10dca49349db91e109f2146c96051d78052011c8eb53b7a49e1b9492685e9278a0b243eb93b6a78b4ec41ee912d012e43549e28001800600029e2d3b121aa0f748968029012e01c29dbd3b1249e1b94926851b012e152492b84f1276d4f0e0149348a36f00a428d80dd0bd646dc03753bda5320dea9d8d0d5234e01241ee912d0dca49341d29247276200a404b806b07261b642ee86e5249a493c86a805f00ba47fc9e09176a763435406b9177080301741c943dd8dca493486a83dd075a0eac92593b124790f7686a93a70dca49341ee91e109f24d84927851b012e435403882c90fae4b021eed361012e43541ee9177008e01c41ee9177277a48921eed3610802491c372924d012e435404093bf00e21b642ee83dca77f4e9c86a43dd80ba43540678399041a14fc9df43d587ba0f529ded0d5008e00f4372924d249e1b6416485dd0fae4ef48ff93c1842a0fba9dfc3ef23fd4ef692786e5249a146c04b81f1035a057c278854aa6c33e6c86a4401a1aa3e6c200923d26c24ec49255361a1aa013492786e5249a146c04b83f726c24c3a9d8c3d908710e5e28d85eb07ee0e5a200d24f0dca493428d809709ee1004826c7750fa24b02200c6e5249a13dc86a804d010e493c28d8097209a01c436c92f7261e0e3c1fe840107ee4ec2372c6e524494eee01f8454a7630df41bd8499275b11041e6878d0ebd4e9e02491a6a71706bc9c5539f8db201aa7cdc02b2305140614185008dcb025c92790d527624e7c89680290dca06c48ff8525275a4e9c8bb80d7042a3e6c0ba53a7a7764e9c92353bba1aa0e8c9d0924aa75b493c9d686e4a4a3140c1bd43838a4a00a406b83828dcb025c9cf93a1225a435492580dd0dca478401493b1230648bc140806b0cce1b6c928918d0a0314040a553b98dc201c2948c50325211b96372850b273e44b404b90d527724dec92580dd14cd4ee637280970a664e8c8ff46e58a161b949dbd23d276b01043bf43b7876e15aa372d0d507520e7c37253b384ce0b1234fc69f05a94ec686a804b008e47fc89c9176a73f4e7c9d0c60b08794e7e86a924b273e493c9d093ad836247fc29290d5009606cc8f0802d245e025c9d653a1a49643549d891ff227245dc06d93a1012e299a9d8c09727424e8a9d6c0710db24ea62ee9399234d1fd610687f4a74f017438e53a382ca48bc8d382c70552301a9d0d0d5273f0ea491e803f25ff14243bf519b8a1248f2375c5250096036c1c1c21500de4c1c0ba4097a49e435404b8383249a466c375912d007a4e8a8cdc009001a002c86a922525fe48f41d4919b0c16492a97fd0d525a24e8a8cdc19121aa0e7c92385310aba48bc285819f23c11bae9128383249a002486a93a721aa44e48cd9177041a011c03c80d70dd61c749234383a75a435204bd24f21aa4e7c8968097275e0e0c8f0819121aa413c825922f033248948ff938b0d36017c30592470746492a372d247249614c49bd4383a742435204bd0d500524bfc92393a922ee011c06b806d0db61b949d790d501ae01e404b91e1032a0e0c8ff40978a62435401481910a16057c0eb809707760e0491e83c1249615743059224a75343549d893a924994ec602e819121aa06748ff9225044e4eae29f818aa5ff435497f917727564ebe92693ad834a48ba9d5d0d52753489489c93a7a3fe4e960cc922ea5ff00a406b92fea73f43549cf93a3a3c24e860cf922ea5ff011c97f539fa45e064486a81a5244a49340f89390a5ff470497f806c872f0e5c987539d80720a040a5539b806e052a9ccc05505521f629cbc51502c14e562698398a7270c9494453918a16057a9c5c5330a164e169b9818b02c21fbc0af53818a2e05829bfc2f5040d4dee305855ca6db145c0af536983e2057a9b2c3c114d10fbe290819d02e90fa61f4847907dd474627b91d10ff94d561178539257d1fb611787eca4eb49d43fe410581ce04129a9c63309dd4a161a1835e8f2f00d41e087968f331ccc3954797886e1e643cb877525ee4a129a6c26705294d2e0e984eea5f310d497c5345877e4bc22a7d2f10a9e10da9a0c4f30be215123d8c0550f614cfe3ae86fea67b03f4360532d89ea152a3fec0350ff913fe27f837c9b0b0a142248d84a6232b2c0808b148a9f1e6c3bb454d8e2a11ca262c54f098a1532981ca6b083229c2976c4bf024d4b0e3648724a5230f041bd528586f6131498752778d7a1dca93ad29924ad49b692b84f700721f443ba837ca4bf147c987525789ee1522402d25f06bd1ff61e092f08feb1fd48bd47f78ab21994333862509dd1fd63c1872702e91fce11487ed8a72) (q (ReplayFast.packedGroup 6 0x4ebc0a454379e2a3f6447584fb078a50dc7728027287e0eac1cf943d1fa950fe1bd87790dc2023c03680491ef150de23e848b06e60fb478a8fd9078a23ac1778301040e50fc77294371f86510463e815317c606943338fd4a8833d7407c8cbaa86f3d74a1b8fe0a87f0dcc02188eaa87b1c747e6543b809201aaa1bc449197550ce0668236a5833bb40208ede91d750dc47582ef0602081c245810b05ee11f408681091fb23c547ee8f932866076c1f6836b004a04dc1198fa325820854a1cc0d51e8523ae1778301040e122c085847d021a04247ec8f15286e3e4c0ed943307d60fb41b58025026e138c4388fa3287206441cc81491f9a1c5c29580590bba05d410680d511d602fc7a15439826e3e8c27184db114e065c9d18fd4a8673e4c0ed810b021a50cc1e28fc906d6009426d8380a86f3c547ec82ef0602081c245810b08fa043409a92d1004a0fb47e483c511d2023c4215435873e3b92a19c10b021a23944748024a583042c08688d711aa0092158c1c30cde078c960872f10061cdc34982b1043150c604a8114a85f05ec0de45958b121654277542d8826124c04a811520f6508aa15c74b0ed1159e33d8567091950a609c81370461509e257866f092e1d6aa12c1d1046d508e24993daa843164c2c384ee8c6f18dc31f84eea83f12ac2578e32a83b16641f6541b892e506237ac6f50f85079e03480e483c3079c16e81e0a8330c640478114a46f10f41f450c7a46e431c1cf923ea82f05ec11a5415861a4f8aa09d08923b606748d854118a2a058aa07c2e5051d08e623883bd089908d611c82f5046950362cc83e4a81711043ae540982f60b1aa03c5cf280b0d4c96454038b860872934c5c324d21a4aa00c13d03b94ffe29e8188a7fb18bc14653fb86464aaa090c4bd0682192c09053f980b6061a9fbc74505154f86288815e8e8308743a08408a4c30c6486a862f0e1220049f0412182021a4c9308120a7eb1d5c39781dea7e74fb410e53f18a2205729f7c6570d0d4fb6389873ea7d7059c10b53e985ca0a2a9f3c17b04654f9639a9259022d4f8e0e181e2a7c315f424f8680a7bf173c99a53dd8ab606fa9edc3af07994f6631d8684a7af059432182c6a7ab1b243c353d38cb619749e8c5970b1613ba9e7c13d0ada08229e6c7ed058d4f2e0a68294a793099c14c53c789020faa9e2c50f0efd4f0e0c082c0a77f059415b53b78e961c3a9dac53903114e9e2e783530466016c11b538f832a479a3d1c7090f454d9e0a68296a6c3059c15b5355875e102299ec05b00494bbe10f873d0e994b8e2cd92aaa49b4b34204524b84ba059c39592478e7a0862917c53b0721489617a8202a3ff11b41e651e1868a08da8d3c4b9070e192c2208458a3174a74147518384ba1d5a86ac31309320254848c0f9022d1e560b282328e831d043ca507b8f1a1c1283cc51502b93e6e0bd82308dbb142c0ae469f8d3e06940d0819b20c61404832469fa0d2068c0ce9141229a14060ae815b09a600240c543dd812602d408f92ef071b1bc43884225844a0e3402c805720f10e36112909100aa41ea112c049009601348c541478a12157204bc50105061a7a03bd183245e3e6c1ee9361012e08948969247277e4b8c86a828100e21b6c36c86dd231a17740c78147071a075c16c835700ee0954912407780ee4cf404b4f9b812e0894896924700ee43541d1924b0bfe10f21eec07707ba47840d99224871b4efc9718225012e083411791ff044314ac0ba4077a1aa4e9c03b9247012e14dc14f822480ef43547cd90d5249a0e94112809726ce1b642ee838d234e01dc1f791ff045e03f4150822523064e3c0824077a1aa49341d293670db2469c2ee92e3044a025c03b82a101fa47fc3d9922e81fb016c9aa4077a1aa49341d293670db24bdc28f91a70bba0e3c987838d0db60d949718225012e16cc8d691ff00b601dc082918280ef08340548119226e03f419e80d50e2201dc39e86c1026208829d8c44108954d9e971807121a9001627c802d0db61b648c685dd000a052c1f7831303864d9a9d7c71b059200060008070a6cf148402583ef26ce1f629d4c73904394d9e12e833726bf087434ec73d0e550f7604b8225225a0f7486a869d23c200b404b82250fda47fc02592e326ce4d7a9d2c355097e1a1a9b3d247012e08943f691ff0a564b8c9d4922e87bb089404b90d5225a491c1d283dd249944b602e92e487bb025c29690d5074644b41ee469d812e435434e936725ca491c1d283a3249a492c296850b274717fc2ae44ff889213fa34ec22500ba491c86a869d249a0e949b353998da21d7a9c4c51727754d9e04b82250fda47fc97193a28d3b025c11287ed23fe017492391a700124b8c285816104ea48bc3d982a90d394cf63009224a5c7089404b81910fda4b8c8ff47ed80b61fb2971d3a521a94b063ab872f03c548f626f9388a2ef00f40af4225a2ee4354023822523fe460c015922f033248f492580db00d6469c3f5c6d9071a177436d812f27320aa407384cd02e61fac082524f89ee152a22ac51708a9051e1408146a47b10f404b86032449466e28b93b4a25b17fc925504f80120582825c61d04e51bde3d38458844b089491246e585d60b121c5c1d5060d089604b90d5044a0e2c30093ae899f15a40ea438b812e08a429c86f7012e08a429c81910316) (ReplayFast.packedGroup 6 0x3cc406281d71df6036c1d4804709f21b9e0cf8ff689f3140c01d930525e505260618f9f000a3cc4207810d02123f6406281d709f201740a480cb201e083411582270076140c8218fb90a4a3bec0ca804b0d7b1dbc97944f981863e7c94b8efb00b63ee40ca8fd9021213e411580d089f3407c29580591df60e8c084904307ee1fd40684149800a3cc401f836b081e3f6406280c31f3e042c086810900ba032c01284870456089c120823d20863ee40a39037032e17ac46540c5891611f408680a3013a00fc1f240c3800a3cc401e810d1fb207c404e4005810e030c7a98005018a1af47dc4005800a3bec207848b08fa021c1f583a9185d031677d9307000a3bec06e80c31ea6103c245847d010e0fac085810d018a40dc27c814925a206cc9b2900e89f3012c0b2805d0e3d031677d80dd0052012c03786db0eea0014207848b08fa021c1f587fd185d001677d802901ba030c7688f9f018a40dc1d681a309f21b9c7dc804b236e001403746e781863d4c04386bd821a042402d8149044e032a1bcc2271fc903167cf80c5201e103c245847d010e50f2062cefb005203740618f5307524a447ec877922721b847dc804b032a01ba061cefb01b2103c245847d010e0fac18082ef0d7a030c021820700be4bd480f40c38d7a00a402380d900f2103c245847d010e0fac7fb80c320860fec37380c50dd24214807836307820ea44de83791edd30be842900e8dd3021c18082ef04123e7c0cf8c2f012a2f92373c1ad03623e7c7e8903681873fdc35e802901b201e4043936b00da06440d681b123ae3e7c81b86db231a1d3c7b7406d8452011c7ea901f1f0e0d941fc806d0db61b6497b86e7018503163be86e9008e0fec062820d1faa407c1d191c08d7b3ee435e930783323fda35ec08726d6475c98386bca6d7103c245847d07d60eb41d490370ea6403a35ec079008e3ee47c3812f0052475c36d86bd0fb2133436080e71edd1af61548ff6818304bc37385dd02ea05cc06084cd01f61af297ac3f91e954b6e25e811ea3a73ee40ce9036a00f13cc0ce85489fcb0434084805b01a93f862a292990ff93f7699c8c1a9fab017c9d54fd1875a13e40d191b69e972a0c04a8aee9e4b3d2c79280d701b23bca792ced301b63c927a5ced71e0e03747a54fcd821204aa7e4c35702551c7e7dc8f87203e3fdc816852b07461c7a7e1c5050ab93e4e5b280b917753de62b293749ebb2b8c04a8a7e9e87474c1bcc7750d8203cc1bc4f158c661892776c6330d093b9617782fd035e1b7431d82988edf1dbc0ba4da58a5a17526c3cd8707560eb48034d879de60e9c77649bf812a29da3fbc2ef05ee04241af812a800300a4000438f809a0e3a1c1c56526110a762b292c880870a747ea80431b0e3b92021c29d1faa010c0a483831dca0eac1d68fc91fa20f5c1bf4383853a3f541c180271e2a3b940008fc305921f5c36d918d0fee3f2427b854b0a36147c7ee92e51f991fde0208f930e9e3d72021c3830292143c288804287070e0c14e8149021a042c3fb89bf0049361e0d28fc28fef0a7478a830105de04d41008fd5026a3e4c09b8fa3032e06e43fb49bf9faa23ac7e4836d1f9a13dc78a80351dca3f0c0d287cc91d7143c1eb838087070a747ea81490602042c177810d0706009409a813709b613a41008f931f4614840cb93c51fa23c54245847d1f920f9c1d392750bc216aa1c1cfd1053a3f5478a848b08fa0dac7e483e7074e0f044d4429d9e2a0524245810b08fa043414e88eb004a0dac1b68fc91f9a26fc7e883e707363b9406e804d1b0e17e41c18fdc9b0f139c28282ef08fa245c2d349bf821a042c14e88eb004a0524302836d1f9a0dac7e484e70a0a0c0417782f708fa0bf433386650d0a3f947e185a904021a6ca1a8fa305860aac4b048eb8292141418082ef08fa04d4274820111d618142d489178cce1a12475c2ef060204d410084e9026e0a740a485051e2a122c24282f708fa3f443bf8fc907ce0f042d585f91fba08cc964891713ae170c4df47f7914e023c40e4487821604349b5438387ee17b43cb429d9dca0a747e481490706121c7e883a91e2a0f0406e92f515c51c763478e4a890f064428286050aba3f0c29981991f450e0e14e8fc91e2a0c0417b84870a5a14cc2988fdd1f4608cc7e68ee500b20434084839f070650e2243c149090e0a747ee8f5d1f920bbc24282f705fa199c3328fe125923f947e1829908921a3c1428da4853b009c0a48f1506020bbc02082011f263b947a188eb1b0e3f4406e871d1f46121c14e86670ab63f849b98fc30542025a14ecfdd1eba3e4c177848505ee0bf43338fe1053a199414392c91fca17b43478db6890f003c008850505fa121c2fc85650fee157238ec71d1f9a14ac1d1930107f24b6a6c3c2ef08fa18141eb86670d0a16b2475cf5d1dca14cc298852f1f46361c7e6414991d650dc7e480411f263b940a48f43833e3f0a0a4c8eb1fb23c54a1b8fc90082009c7bc8fd51f26052438d82c91dca50ec7a18fcd074a4eba7a1c29f1e8550ee7ea8f93029246343e884fd1dca1464a1d83a51f9a4b947ee943f8bc6151aa1dcf93275e3b927bcc0411e2a0bbc18082072875361e7f28d871ef150f61f58752a8773e4c7ec81db1eba0bbc23e82fd0cce1a2c7f0829d050e19fc6434f439ef23d0c06b943aa75f)))) (q (q (ReplayFast.packedGroup 6 0x1bf61a492e70dfa1a1a7a9c3530ba605fc9494f4fa7d207727a5c4a128613d0e250931528611dee842877b04013cc60bd93289e570c341ac4f1b893a50623f5c4a10fd53bfe77d84ef0cf209ac9394d8784d2361a77dc17f0b9a4a4a77bc2671da21dbc11780a69de7173c0534ee9a34a0472772c4bf06aa0f849e6876e871b047c1c680e29dc3091c943835e9dbf0d2c7cd4ed3875e12642394ed1869a0b026ffc63b0d05372617d82eb029a080a6c3c233046e020499e4cb389460452617c2f505d2092c4dec59d040d20f60488dfe907710b407047f581c21bb437792630f1647fc08f47f18b4a1a223f5c09102291f261a985cf25350afe32a82be8f530d5425f80a70d0e172c15f476f86aa4bb23a7c32f03860d64173871f8546085a38dc03d03fe058a38cc50d07050fbe02583ee8dd313cc3f846e7a27e452c0ca90668db314dc2ea410d821a04240658f24872f01641cb41758f5205d2366c2a902ed1af61eb85a68a9f01643e444f98216043445588ad004911562ce809e86f3016c98c42f780324c4a177c17d0461051e0a393470e35051e281939c81f713dc1bd40c387ae4212023c0470fed01b601e806c808f011c00240c18c6e0a6204bc5fd05ed011e0c882ef05fa025c28881f302ba0a6433380c106f2011a060c0fb1dee3b840cd8ee8808f122c0a3847d012e06440198041007a0f9c013800903e604f43f980c1018611540238fed034a40a222acffb034a40ea023c07907f6011a03ccf4f034a3d1a023cf25091611f41f3804708aa3cac8058f6b00f20f041b183a9137a3d0a22acf25091611f41f381a51e963c6a061cf25004e3bcc9608ed71da63bfc1e083fb1dee17ac6c3854e818307cc3038ee50b59025e0c881b101823ba406180971ded06c60d88edf1dc2064c774437d8bd6393a17bc53904524dda0a3c609087903ee07d8146818306440608097036306c40cf81991f1d06c67d381951f2903060608ff303463e52060c1a50181051e7f9819d1f4d03ee0d281991f69030e0d081a51dbd030677b819f1f39025e30385331f8501b628881ff02bd018630385050b5500fe29a85d8806707cc9f0400580660024036900f012e00147a9805d203e3bec1d292ff206d00167c3806d201e00cc0048005205a00fc77d802d00523e7c22a8f30807f01b48078005205a018401f84f91e610186002902d00da403c01f8f3100f201840c880c31f7200cc0228efb1fb203ec36c80c1042a410c301843c81f700cc022806a80c33bec036900f000a40b403080d7007e3cc2030c0c3006602a4030806d201e00148168fd901f6474c298860b028d03ee06180331f7201b48078045000a40b401f8f3100f203ec060939e81f7042452080bf14d5030e04b806d201e00cc002902d00be407c77d83a5206e142429980c326f63f62061c1b11fb1025e019809700be407c1b28f8700b63d4c77d80c300da403c0228005205a042401f8f310052035c8eb8079149a20ec53386db03021b0407d8abe812f3bec036900f000a40b47dc803f1e6200a404b87f681873bec0c8806d201e001481682f705fa030c81b85091fb24dec29985310a5e3ee480f807705963e1c22b82b31b91030e0d28ff680db1fdc77d8ff706fa3ee4002902d00da06940cf90371f3e182c34d406d80660df47dc805f203e016c7a9802f000a40b40368373008a002408680710db61b648c692f72382410c301843f246e027406181f11f3d0df6017806d012f059400281090066011417782f708fa0bf40958ff705823e1c95581990552373c6e58097180e2afc93d86ad0492093c659409780e23fdc3f58f6e80db00cc00480191df60eac1cf802f206e407c3738fb91f0e01b47cf81950cce3fdc82382a9012d01b62988005205a3f64028c50b0c1606cc2ae403380da40dc019900f0d9a0144798806d206e00cc80786bd252e3d4c03c84f7006a0d8c23e848b07da0c041778efb01ae3d7441d820902ae3dbc55680f901e20df402392768d7b4a5c019900f00da40dc7a986bd0d9b0eac77d46bd80a23cc4085810d107a13e606b8efa890f023c46a403380a23cc4086810b25a23e7c019806d206e3bec7b792971ea6035c02381a31fee01ac38c874e8293144c1bf405180da40dc002902d021200fc80784f709f2407c972904300a2009c01e8efb1f3e0eac0d1848706f60eec0518149087e093409544878a360014816803f201e13dc826405180da40dc002902d09f2407c97290430a360db401f900f09ee042c0868487013a1b9c012829f03ae3ee409a8f531f3e014410a803b032e1af227cc06d206e0014816803f201e13dc0868fd90dd213e41dd871f013a075c0f88f9f007649443bc86cd25e6068c77d471f8dd20014816803f201e13dc013803d06f63bec7cf8779009a068c9dc44f9800a10e4816403f807e13e2374c3a51df513e61ec931a82930c04177810d013e028c01e8202818b0e7c98740c38a064e747b7406d9fb200149d0902c800b3fdc062836b000a3cc401f806d0dce3ee477d84f902923d4c02380db01863e7c0168f871ede1fac035406d9fee3bec80f83a302923d4c1fc8fd901b6030c7cf802d0212067c980851f0a4614ac81b90431f7206c41148b3117e202ec03646e78216043409b805f004913e606186e71f3d0316207900f02923d4c0618f9f000a) (q (ReplayFast.packedGroup 6 0x2f54a34945ea9532f543df8b4ea8bb03f4a36945d0d5e35846f98ce528d2529c188866d0dfe1bcc92c87370ece1d3aa2ec0fd28da1abca2e80a6a94f4134672546d81fa52a4a53933b294e51b4133834f0d5e4cd46b08bd51d7a195c2d992c105861c440b294b98e7a087aa34d4691ac152a609580fd295252dc05c86af1d3d52a607e94a9296f1abc6b054a981fa029c9bd831129520d6435793a51be60b4462c814d295b198c14d54a98b664dec19287650ece1cdc379821d03821abc9d28df30c8600fca3b8cb30aca3164043814d041103f607e9459869e4fa613381cd8cae0b1207ec12b097e0d54a5881cd01fa52a29d3c41d24f503f69f48355097e03f49bd81cd0b96171c2d9944728b24e9ca255459a6f60c4431e8555295a0d6414d851102aa0944a2c8617081e52dc93d8c94a96f0b445f388c7118601faa56c7650ece1cdc379821f043a52640b381c317ce05540dd41cd864a52b413381cd025552b6a56812aa96b059c8a654ada7d251e4a56892506aa0c9433b8109251612fc2e585c7268652ac15f54b3897e52c60548126a95f05340da54ad86aa0c9433b8109251612fc07e937b0b96171c18894ad0eca0d64a239491288652baa56c355064a19dc084928b097e03f49bd85cb0b8e16cc39b821d03820c1c13593432922190ca5694afa95613baa56c97128ee2322a55c1590c7a0a6aa54cc711a5a128c3e5841d1a8d529e192826703994a0e9418710a94b15b434054a3a58244dc74b54a1974e2ef41c38bcca93f413466e549da09a2d3aa4dd04d18e152668268c94a92f10741c38406a92b183c30a859d0871524e20e838ca00f156c80354778e921cdc0b382d128ed52462ad824b029a06daa47cb3525823142a46c33d023d522e05c8e1ca913099c71684b7069e348405a833d023e1c4439e86570586059410f85b91c39042e085826924e55216a428e1ca90f085c17282baa90b02d419c8325084616e489b94390e220704378873d0fca038410f808702ca059c60d814d041206ec2b685430bed51460649450a907055c14d5481a2b24fe48f1547f842e0594160452584b6098e09e829480ff02e419b81c3063619b4251808f0f96413437f87050e6e1d5c3788733042e0874131826501be078c0ee852502de16f41f98579005a01fc9ea52c1816a0cf496054679da2519c0c541cd869e19dc0848ed1060e1dbc0e6805b019d5056a0a947d8e661c12a3dc59d0c1951e6054876ea8ef4d841728216a8eb1fac6eb54738fd634eaa38c157263951bea2584ef03862492a2dd2090cfe4832a11d4230e1950be067876ea74f070ca2d539f9712377c25d8b892772047a95bc245285d4a5e13385cf06a619dc12081cb24e64adc9d39296a5eb2d3c9cf8cca893f127c2be92f4a8db0cc41998b66a8d715941015469816a2f523e0c7c128cf016c3b7536b9ac22f546f98ebd016a4daaa32c5b9177903f607e8126a8c7059c8f15461810e32caa2fd4391d3d51769bd85b319ca35840e18e9f0172516e10e94230e7151666ef82d11881515e0b382d123c54f1664a8cdd278a2d3aa2ac2fb05da0c049a554538846038aa28c0c70049513e66580b7169d51361358624a89723dc47d84eea893286450e84eea88f09ac31a9192a4a33a7c9288bd485fb0c941a9867728760afc17e8135052d51161348024a88725c416888c8a8831abc62c543d8c7a19a2a1dc32524e64a2c13584eea87344dc19e93f28237085c157811aa86f1fec34054358f1a4bcc70e5431a4c6047aa16c76728471bcc826541d8b9e185297fc65d25fd4fa6053812aa79b08cc9ce8236a78b040408e53c186a619dc32e865b26974a2c9a58306a773377c05b8b88a75f00f49c853ab9bbe02e4687537b86624dea9cfc33324a14e7602d9372a6f70cbc68752b786a64ada9bac26b060d4db605a811ea6d7040408d53698fd639d29b3cbf5188244dc59a5365860e4a2c0e784eea6774cec6a380b716cd4d1e3f58c34a67b279c05c8924a67702d405c8bbc8b6316c46205329a4ca0d6298dc087027a082298cd3a52676029a989c0b70976047a987d3a5007e029a983c5b3260b12fc1aa83e0a603174c27752ff8cb613ba97ac09325e7105c9ed50298afa40a2972c09301c14b466bd86af1b5d4b0625b811ea5231d9c37987eaa50f174415f52778172366a93ac5d1076d48de91b80a6a4a302dc08f52378b6646946cd51ff8b9e090430751d786620ccc67d8ef316f1474e1a68306a3a3073c2b551b7807a4da28d2c0b90439461e08084b7023941362519418a08f09147f2860ea08713bc816903b830a0b0a81bc2fb041140b6329865909dd3e3e1208f8f05e63bfa814c09303c5407e10e900f8e6e1d92805c6270d02126c75a5007849605340df4ffb9fda085a7fbc325048205647f9c1cb04053fb605c8ea29fcb17242e684ee87bb0cf41ee479787361e5a770c3451dc10e5e1d083969fb31484803423988ce08e27e8c31928593ee61d091d09f6b0e9c93a4efb84823bea7cfc4ab24f11ba628d86e8818b01340624f9d8826508a7cdc4a528393e3e19293669f0f012c9e046c582621b120e4c13103910ed61b383b48eb30d9c3ac4f53847a3d4a7b7c3191e9537fe1938dfe99670c74659422180b2088227fc03909fd1ed602b87b48e37144438d4f6b80824db27aec041230d) (ReplayFast.packedGroup 6 0xd648cf82d1200e316a9f4c0fd03fe4fa4a37c6a91d914fa618787670de61fac743859d27d2045424e8eb2a7d31dac39487650e6e37d46b18335010e0bf462d859105a240dc09e81a701ae087c3479476a06f0c9481b82948f0b01a472f42fd829a092c10241ff8f0a4fa417e81fea67f15b434141ff8c7607fc674808f064e37fc342856d091e1294a6f8e890e0a1e349798ea285fb1e149f481ff0c763014744830f0fd61c143c680911bfe3ad42b6859b1d9610b41e583751cc107fe193863b1bfe1a1423a84a5280a173c14e863b064e1a142528475280a173c21d83530d0e17442e9848f288e37fca4185a103fe0bf4a2489fd141627344f3830f0846110404887eb075e12cc793933ea7d31e1407e8ecd06a64fa407e8df5065e1e147668a2514420c3ca3795190e1a1d9c1ac82d118b63a849898bd72a37029c9d285d102aa0afaa8ccce72a2f1bcca8acf1b1d6551be07e87851d9a2894a6c812b28c752ac1a98109014e4c662e985d128751e1607e878504ce4c64a21c63b27370c9c14c533d8cae4cdc34253199d9a0d3c0e6518d8b664cd2807c72f01c217cc9f14785a6f61e1431d8327201e37dc6b2918d19d2023c6ff86850ada5054a6f526f8ada078a8c6c30f0c76301474487eb0de61d9c1ac82d118ba053414d500f8f0a37fc807931902550a7614d82990a220bcc14e85aaa01f1e1431d83270d0a403c9bd94df0dfe1cdc6ff85870b2618ec193868508ea0a6c14c813505e609ac34392c90caa0afc2d9946f124a4cf410e500fa01e1e120ffc1ff013e0a5c00e801f05e60afc343500f9bfe163c2d0863b064e1a1423a829b053204d40a681f305e61a1c15f93ff124a25c4a21946311911e169bd80fd1d9a37d493787851d9203f49378ce7011e04ac6b1830f2a2d1e166b18ce70386023c1878ecd04ea178480786b505a2203c8c687850dfe1cbc08781e303ba13f49cd47859ac6339c0e1873708de2f5c05385b30f09055631e8155053549be07e8d63061e49bc04395151d9204aca8bc0a70b663afc75080b9084612cc07086ed0dde4ab4379840908ce0452a8ac0fd144a28840959513a9561ea2937c0fd144a2884a5595130256029c9d282bf039e15949375513944a288409587a9814e171c3d4551188463a82a87d3132946351aa32cb6728ca2f52a83c4232a0d543620b8e9eaa1710b473e53c599ba12dc9e25509852a0c1c09e81c103b9541e9899505816e4a0aa81c44102023ba2a80c42703cd1fd621684990fe953fe0689158a9fb05942d9821ea9f74cec07054f9a4c653de9898d4688df498c05a811b08de047aa7ac0b70f9553ce9b887eaa9e3523c5fa54efa4fa4672a76d371262553ae21187ca82a7054c14d530586a6174c119853d260953a61878df31d0a539e19794e5a62a1faaa71c087041153866728f1b1d61537e25293ba8f830d5425f87c0a9bb108c07054db80d2037aa6cc6770cea3b32a6bc17b1da153561878f42a99f3bcc095500f8256534c05385b3201e0c9c8d294cea9a70c3c1ac54cf8ece1bcc9ddc30f26d21fac78d8cbea34b1664344500f99ce1e148078f2a9def0c3c3f547859ac6339c75081c32349164662d81671ac50ed61da878481fb533c9dd859101fa19f4357919f294e3bdc37f8bd51d3e498ca68c3332625533e2c893bb0cfa1abc8cf94a719ca37cc72e86ff09460cbc74f9263083a4c4c3e5947917a9533621383750795532e2ca8438a9272f9c6588b4f199601a405b9492a9931d94a63d263298b4c4c7514d8785e60bec6c354c3883a079a97acb4f25a64bd29ddc59101fa1a940958ef327763a8c730945d19d2317420e808f0e0a1bc40f353bb848a3bcca2e8ce90e0a156c378808f1cc23a8c20e80e5037a06fc76092cf02aa0e1c90b921922220eac9dd9210a9833b4409553a78ab6183a94bc1dd250304f414d500b97ce309c9d38c408b231abc33e92971cba03f48cf8e9f083a10f41a98677143a072c19284a3201637cca60823d029a4a047a98203010e15b465987f70e0a1e349798e850ee21644a1d54c198b201a416890aea78f09040e594c0a52f03f43529297278e04ac12081cb064a053410187f70b2e162c1a88ef3145228b477f5297864a099c94b8a29145a52eea3694bb02554f1e12081cb278e53061a985cf0f924f3429e9292a78f0c4462e8df705a24f1c1979314a78f090465987eb010e3a242ce9392a0173bdc0954ffb88ea4f1a0d5c6771f9a1fba07ec67d01fa467c07e81ab04ce402c3528d6519d20cc40e18ffb297b1bfca2e4ffb9aca498c39b94bd17b23b440b28ffaa01703f480594bf8d4a3592805c3250356099c07e83110cfa1a945148a2d1cc251b4a5d8bd9016a52f438687110de61fec3788cb30fd6021c7448295201616740ab93390efe01a41f4840f01c552f69608ec0a97704241a682c5205a51ee33d81cf060d51b619281590c7a0a5a0d5c0fd03561a946b2946d1bed046e931873702361d5aa36cce91456289c03f8ea2a8bf4cec96d536d897a4db2a2ed04d19d106ae07e86a51cc21a9433e9007267235946fb937b06223fb40d5500b864a092c0a6829b052a402c2b68dc883570b440b3806906b21d943b3876b0e6e1bcc3788729043e1fac07181ab0b663a24207854328f503f607e946d28ba1abc6b08ce50cae4cd40e193a50b66))) (q (ReplayFast.packedGroup 6 0x5532018c785006144d62dc821e8063554ca89824d0b0600c489a91551ac2343c6ac8b67096e0ce46a3933b08460e340348d2ca2ab45548b78df3171237ac19e80b525821c4439e821f0b72377a8b7c33722de55640808ebd016a543c74b87110b7252e2aacd33b17aa03445de84232aaf10f48a7516f81a24cec89851558cee0c940b38df3171237ac05a92c10e221bc43f280d11bbe16e4a1c84230382038c0ce8199032a17dc7a391410cfe0c1c148916ea26b03a43a88167226a2f6405a8ecb01a6034475185b922a9553e659925301bd44d619b86a128d22f5496d87110e7a51bc74f50758ea203a419b8167226a1a8483a936b80d2398289ac33728d24dac7658ebd17aa1c44387864b02021cf43a59486a0eb1a847608bd9258212dc05a8711071a1cf42f6821e8ea341d46b042d99e823cf418340e9aa9e37ca018c583290a554ca9482751186231c5fa85b1181a2cd419b831d29e2314438681010de632cc938803101120344898913502de040425b82d905561d4436080e91dd15536aa68c58aaab1a8451655538252544aaa8c5b91d4541d63508d64a0e341d433f9070aa9f1a846fb554d8d423172830d061226a069489d554b8f0a370aa89d513025555260348e02aa2754a469094852a26099c76882c502ca190c29e94671c720cfcaa3d2671c39544ea949485183634846e182572a52059ca898e392a5254de70e833724ce192c7165513aa52263c4c99512a4cf170c25c946f24ce1a4a042c0850902049aa6cc601014d5226a36902ca90b54a4124824b1a4238d4a6c81652a6e2e6c19e95431c725224a425537a9b20924125919f274a195c3e054d9aa5209241258e351a42467ca6c8b9b2a625216a428dc2aa63099c32b82c2a9b30924125919f029a4e9433281ba8acf16cc964437186e2159aa48c4231c39160ea948e37064a54dc5eb858304ce0d0c1af823f049a358c764833d292212f49b695430b6e1c4c0b2880b0586190c3495491aa6e2f5ca948e37064a160c1a1835f047e358c05a833d049a3b24133953118b6536475f92c10e221cf4a4881650f09524610f82170bca070402383068f0b099c1604583aa6e2f5ca988c5b2a5238dc19281d71bea0ce4aa3835f06920d147668d630b224db405a870d0e22550c379873d1d921aeca488217101e0b743ed87eb1d0e160c3c2859d2149551ea9b95312a5238dc11f824d2a8b16447648bd71bea54b46b15543816a4db42db94b90e2154b605a83392a821c4439e952d043d55069608ebeaa7f03448a6553d8fee1fbaa9dc485060d54e69da93ff253554dea9481291c6d50ee7fb85c90b9a3f9433c943aaa6b02dc7505533a76e0aeaa98c14d2a5238dc124832506be0bcc14a552f84060c1c33c93d09dff3fdc2c58efeaa5b16e4750552ba8f613bc8168183058554a61ab80fca6330d4c98c55278cae4e927fbc5971fed54961a885cf260a4f32a91c7650e6e51bc75054b1aa460b94a588216aa470adc34781270152087aa37c5c328dd548605c8ea0a923071c2dd8218a8df02e410f42a384ce51b43f7867905454fce9b68bd68b2316446fa53bb8b6e4fca0ffcb4f26da31c207ed49101fa07fc9dd95210d524f646ff8ce51d0a123c2b6808f28de5382a90c0fd2a2f12949ecc32727b14eee07e94912a3a4eec38287330f1a18ec6ff856d2a2e023ca8fd28103c1547619391a4aa2f32fc66a8cb101225332a84c267288552ee5a78f1b1789524607e832703fe18ec60293e90d5237fc3428e850ada123c18780910fd651be382878d25e63a7a9f4c59b1bfd361e19387f08b0b4dc49b644c78b0a131c2c14691861e51d2151c2670fde0d2c33d904285270b741ac40fd83fe03f4a3782a30526099c07e8d8719ce0c3c0ff83350cde0a9c37f870510061bc4399869105da3cc41a5826719ce023c5128a2118b63e3c31e86351fca410c72f95011d0e16262c483b6a4f310e43064f8f98b6339c14d813d1ed607842b68f8f2722397c01e950103ce3a1c20783e89f1f19a43218e5f1d7e079c25a840f0d2616cc30646918696099c0478a2514423e3c14c8295038218f431a813d1fca410c0f0867b0ada5424245856a854f54546734293854603f46c381ff28de37d4673808f066a0a9c34882450ab6545437f870510061ccc93c8293037d49e614d8669027a190c0f08ebf0ada12d49f4860e8d2337d4673808f144a288415382450ab60554a8a87050e661a4431a90470ada0784803c13d037d1a4614d8299027a09ac0f0856d208d0a9e6738c5b05a23caca8b8766854703f46c38ce703fe0cd46b181c30546099c80382a5a4c61cdc9b68bd71da2059410c85c31d410a8e0ff80fd1b0e358c6fa8eb319ce070c18783350cde3c6c37f86f30e6e1e943ab876729a60a8c15282a704323afc34892789f1f023c7c781dd027a0a5412d8757200f3acc37f8f1a9f1f1cd492c95149b0f03f45128a21064a52ec07e81ff28de401c12080fd1bea0c3c5128a2103fe0cd46c3859d0b161fdc74387eb0de61d9c1ac82d118b652440bf8f8e9b0f37d40e58325144a28843468203251205340ab8c5b05a23f347e3812b1d7e0d443259273241e09ac6c395198a6a197a7c7c59727a218d47c75007864a03f45128a21200e52ee13394baa9bf190c9f4c5b30d25401e07e8df5061e07fc19a868d27d2) (q (ReplayFast.packedGroup 6 0xcfcab3d26326d9558e19b95632acb316c5f38b35189219b418e8f1b0386046c37f556382ce45440d29064aac302d45eb949d169e0c74aafc705011e070c39981dca0d7061c8aa82530c160fa499d95590b22402c0cc816720ae41b483583c11bad556686d914f01ba4192aa3cd0f1aca0cec157553d86860d1c0c380cb06b64556a42915517ea31c4047910d033241728aad48522aa059c5f385b12a6f023c86e5155981a2e2405a9154855f358c6b28b67055e526aa81c4bf24f9016e378805a87c314b41f054af882e525605c80e0a71f14f4334536788823ba625b8ee8a60b072c11e820280b7522c070403180b60534018863b053549ce92980e4a373034c2a04f599eb246e49c790a2a443103c09380a901c13d669b3819d034646a22c1c1952211158619c838c80b73d6402d80310cea54f42c180fd00b600c42b08dc3131e264c33a810b039618ec9f48c05290638d4708812b28a210b40848237046249cc98285391c5a09ac21d8e390cbe192c910456180b6160c2b0548985f60a44101543b8cea4e9405384bf0a6a53ba02dd43b0b0600c407e8c1b1a42016c3c28dc302ce18ec9f48c051c6a3844216843b23c9518e06b909aa8bf02d4a40543b80620bcc31d832505314f2e2cd9225a44a0d7a9b3d081032e4232911c345229708fc1af513189c2139c2ea50a78a72175a837d26326cd418e8828fa703d5160e2c18f59806218ec6ff81f305351f8e0c493b50a66429c90581a524451b1621692828b8b166c307458380620c9431d835f02230bcc14c40ab81220442018c03101560d142b0c3510255032618e87ea818f02dc70e40ab806202ac1a48355025502ae05595291a42031c0b28e39006203241a695371b8506ae18e9270818f031c05581ab0547092c8cf41abaa5202ac71c8d2100620cb460d80c9069a048c6e181671c3a02e4933914d055a44c2064c0ab0255031e05595290062031c1a68dc302463d6469040c7aa5202ac690803105e60c945cd80b5052a053460d80d122a902ae01882f3064a4f2c0648031068602ac0b280c7068e160caa6818927f214cc8d081ab0ea1032601882f3064a4f2c0188343015605940638583064a06249fc853306860d1c19682f5019106ae05a94888193158499d948920c502ae06394af0356031c018834706860cb417a8583064a02ac6878b891bee4db438686f3063a32cc1519474815706ac0188347018e452c05580c920dd15866b28b6726320abe37f926328bd05b60e480068157031c0188347065a0bd42c1832502ce05b46b28b67097a178433681d726320c7437f925924c6200c96d9313023a02ac15982af0d260b9c2b085c50d8a1f8a98cc31d19660a8ca39514b80620d1c06381ab065a0bd42c1832517ea418e59a8eff98ba4db46e4c70d0de626f618e8cb3268e0a8e04389bc8357031ca57858300620d0c1a380e9018e553406491a10ea2059c05a914a819300c41a380d0818f0d6c018d5472a5200c406381ab019204ac33b899302124c14939826b1b92029ca558382819306ac06395292a8e263c4c9803101920614aac8ff7233d0326a9495471b8638e40648b9b097a0d047168e250c96540a064d5472a52263c4c9803102120a8c08495472a5206ac063898f132600c40e580c91dfe50ec9e6853329290326aa3919e818f551c0958031039606ac11892932a52551c4c78993064a042406480c728c619dc98c8159040614348315463aa52551c4c9898f006206ac94981092876467a0d5d547006254a412094631b8606ac8cf5463aa8e54a4a318b9b0062090471a823d18360ce4aaf5463806254a4aa395611326518aab0d547006209048cf555faaba1c4437895491c3a514e05b9452aabb4c4c70e54638cee518a77fc1cb064a053410187f71dfd5566a9e86790cf613ba982c109039619dc98287ef273b4e743b75553873a42faaa3c031047e551a837d33b22953e8e05a906e8b032004340445588aa0802018d5290062554c2c0805b029a0a6c33381be80b73e8c09582671a420594aac805b0ede0b1470e8e390c86556e19f9266aab3099caa5c18b0a7a0b127d1cd21183606249fc8533291645822c0d5292aa6552c01894af2a52554c60d8d2102ce00c48f18fa3066e263c4c983252ab6190caac947b28da0afc2c0555ba3da0ab48c45559aa52306c4c789930b0609ac8f386610a5e47ac33f91e927a23f0a8f3d1e323ce06948464f599c3a02e47ac55538062551e192835eaa77419c86e80dd22bd4586833916122b1544e7738fc7034a3f5aa7fd06720ba03648505489a0ce52048b0c1a522c15216846914b01ae440aa22cfc71f4a0664773516fa67653fa1f0c52f07c145568a5906703324562837c0d12295418e192829b0532055ca224f59a2b244cc154914a8b03551c71c40798fba1602018c583290a544c1268031026e4554133916f2aa60b1429e818b0032016c32b80789daf418c83481a120dd01e603c8267064a3b5c330947b008e1d448d0867f016a3d6203cc267064a01e4a3d8ed784ce522203cc751234202d403c8ed6aa1f14f402d818aa2df099c0b2824d064a2fd462c916f0b622cd419e86a118ba19dca7887110e7a087c10b85b3038254ec973516f849a31643508c5d014e1fb43b75155a90a00c4a89824d0b064ed49ff955322aa4a6c83a5155a536) (ReplayFast.packedGroup 6 0x4ad60e19570a547105c97252978b72332a7c7c0b51f1d49a62118ccaa0c346845eb4f8fa7764db23fac71305cd1c5ea018ea0853b12e4934417182ca06f2079d061053a05c419380f30d061a142b684a5252e1c5a14ec0311f1e41840b8832701e61a0c342856d08ea129494b8ce5197e1fd414e8ce88feb02440188cd5067e4ad405a87f4a0c300c4638808f02e20c9c07986831aa215b478d87050e66547a7c7c171064e03cc3418685234a15b423a8f8f252e4184ab785fd25cd4a5e18c808f038653f48aad47d03c541867c780f302e20c9c342848f0d0615b48d2803119d20cfc830870d025207fa830c031197e02443c592f319953e3e0798171064e1a1424786830ada46940188c711a76023ca7e87050f1a4bcc6a34f3f82ca0b0a132c33f0e6e1d24a584171aa5209920b7c17102de4f52406c08f0ec3070c0ee426581e600c41328e371a42329418d904d011e070c3828733252d11c625992ad0f4a1024238845c89fb02d42b3426584ca0c7c0798031025220343b0831903860a6427e825b04ce3cfc19b833d17113cfe93187570cda55045eb476199ca2d3c66e8cb1016a528c25b843319961c442dc83872545099618f8265069255bc127812901a21d82406c0f300624f248b24761a67603cc018829904b6099c8b290692a720cdcab281671e7e1d3c18c81c30eae13f23a7cb4f25a6524a27ec08f06321cbc94b446f83860c6433787570dc61bfc386904d27e50996132831f01e600c409482992a7a455412d82f304ce0d7cab6824f2a96059c27e831903861d3c766945d17b211bc37f474f811e0c64018866f0eae1d8437f872f101a41347c744fd99ce33a48308b4e84cb00c409482ae81e703cc132871701fa38d407e8d211c4a1274a4594910f950996132832701e6469427e87170632023c0e194fd0e0a1ccc0f1856d01fa0c9c955848f234a3844a4587cb082e387238bc03101fa329227ec0fd1a410996079958482970024995402d867e19bc0e186ff0e0a1bcc92c87370eae1bc43998767043a085c09980df03c607742df85bb0096065427e802d02961c5c2ee87d904ca1d3c4c887c4aa2b4134a8a54bf9a4252fc6b15585806203f471b8d21194a128c701948b0f96107470e55838386560670e9403867e02e4a01471f8cde1c7aabec337067e37da079c63b01e555c62dc9438aa2315b43444567867a498c39b811f043a12a42b3446fa4c611bc9b68df6a9fb0c6478d9368a5ab4ceca6e8d4685230d6c88640f3825203ca131d259101503ce14886270062098cab880f303864b545eb94ed293a51f4a5452d58062189cab880b5054a3b24a4f900fa01e498caa0500f8dda544407042a58386023c82686ff0e0a498c39992c10f7e3af2079c2a5069200c46738b4f25aa02d419e80f319ba4b043889531266a1cf4a7e40f3806233940c88031169e0cf405a831d0cda23d447c8cd519ba4f1466592d308821c3438884230b721bcc3ad86f10da2038407192710766102c046800301e60e1c361c6c300e10a96018953d2af655f48aa81c32ada099cabf8ecd17ae0a94764949f063202d4807557faaf654f48d081c3011e413437f870524c61ccc9b687bf1d9555f6abd953d22aa55f47668bd71d92527c18c85b7097a02d407085f3056155f6abd81c32a7a0c6c8d0846f0dfe529c350945caaf7339cab9cce90d423392131c291063e093cab792850522093cab9831f0c4e0d7c0688262aaf311bc37f54bd82ca06d2131c31f049e0bcc13194bcaaeb156c30b54bd806255b4a9e95612aea070c8ac8f45297a3b345eb83190e3f1c7c9b654bd838654f418d871f297a53b4a4e9577a8fa0772a5ec31b038611bc9b694bc8e3f1c3438886e30e7a1c7aabac03119ce33a45a792d503fe0c7438687fb0d0215b42ad860f0b66048466e5573863e00c41af834322c955c66b18c711ac2526c251831d0aea16063848580aadf0d241af55638ea2358a148c12905210e2e047954e85230a4418f934d071555668339159033e44faaa5d53d18b62f9c62e8b352a8f1614826553d867a0cfc5ec438b852200c41c583492a724cec068916520d20cdc8329564871703441c554db9cbe536ca4fc08f19cd42560478ce8a0c30cdc9b690610e1a192c379949ea0ff423c83f81a1212953b60478b4ea0c30cdc9b6870d0e1e1bcc3a5949f02020aea1c5c29100624cec1c5956d066e559483281890a663b5c83080691cae04045d3506582ce44f483254318b964a6a2c4c5c70b1145966b18d0f16ce526c6a3833929d944f60b3914d033e44f28aac6ed24c645549f98ecca2ab1bbc37986ed24c652749b6945c8717343c6b2833b1ac635945b3949b26e24b6a148c12907161454018815f0016002401e953d0522552c3c242af9aca2d9c1a082aea0d337d4a4c8b891bbe1bfc19e84bb28610e2e018851502be00f400580090196061c8aa82532a7a009c1488f6b027a0c7c83486770cc61a1c94d84850b8e0e2a834c18722aa094c2f090690ada182430393bd2ac255b4aac956302e2059c8b490df22ca3ed48b353bd9ac631c4a4d916b811e41ae382873303c141a60c3915504a61784aa395612ada41acab1916b22d2437c8349165229a13cc29083ab0a8a0f149de506b830e4554129860b20d6437c8b380dd20d155b66fa94991bee2e24ab5c6ff2ad3))))) (q (q (q (ReplayFast.packedGroup 6 0x453418380cb0036412a83ac031091736cc3508dae85b300c400a904b060e19e432041eb8c4e021c0f58c5b18b216c42c09463196507ae08682d92a72021c01881eb091652149919074a90b37d42c88bd72a5a3b2283ac2d92a72021c3139075171237cc2c08cb3016a518e38286f126df17cc070507582ce199c83f933b2279122e6878b671ac256346a341eb8cee005482581b103d50b6693490752601043601881f1272e01040f9800b001a00240c380cb2096043416c8677060e11f424583ec821b061c16c8677060e10ec08642d9a4d20b64980cd631d9a0cfc98042d981d21d440b382d9016a46823bdc62700620bd41968349068e0d6c3bd9269250215b498080e926de0804043858189460c742c08cb2a6df01b49cb800b0012061c065948501e6059c1678cfaa603358c2c88ecd17ae550c7645281840e080c01e9396a4d3553462d4785816a2f5a3bdc0310ef61674103820301364e5a3bdc0310ef608041039397001600240c380cb290a03cca7f86050f0a066c0cc90a28ef71dec004803d030e199c934477b80624c7404f93970026061c3bd92699eb21e123bdc2030c0a1dec99d955920ce456c8af83a9184d372600e800f013d1e16a788dc918b50fd69348ce484d3023c65241d1ab4652ea07ed11f215e035c8b340f3a21a518c8ac40c18ba24c02018d28101fa03cc095803113260d441fa83270cea042494595a10d0a054c14c847504d251440934031a50203f44c980f302560d441fa83270cea042494580c1250200c43c280fd01e60fd412c8ca5011e04ac1a883270c761a140e884a52a191e1694094fc8183099c3c2936f018153f607e8c1b0062329404783f5064e469470894fd0e0a1bc4a808e02ab4b10ec73580a3099e444a3c2c1850f09543621d91131cd739aca868e84ab475384ac69419093a3a3aad0c63b07e94a861a292a0ab27007c008809ca80312f41a0811ca5b70d0496d528180620fd4193863b0d0a1294267829904ce123c6ff856d280204a4ac9928103c21cd4acbd2592831564e0188b4f19ca3254ac68ccaa80303cc1a283f5064e091c1af525da4ba1bb288cc6ff209910ce2198e34a1e30ce4acd4433811e563470e43f587ea565c09483f52b2e0fd45eb83f521e203cc1238ec908660c7c0188ce704ce527c18c8ea1016e108c07086ed0dde498c3989313052a0b84a0043f5ab42564c33680f3086643c40189527233e547c1228fdd01fa38b471c959f096a023c82684a30e0a1c2488c86f107e956860949593825603cc8788243048e10cc18f834b04ce0a64ad080f30696099c01891a12ae6564c9b795a30aea1a840238c5cab4700c4765834124a1564e31a863d0696099cad186a1145228b4ac955a38696287450c9042ab4354c4ac8c229266955263548eccaa3710b404980e4a9270cbc1ac4433a92603f4018898f132610cc87880f32b22552412c951b233d5646a49812aaa930914aa48c1aa92710cc87880f3048e090c09480312b22524cad08df32772377c25194eaab43568459a8069174d524e0188b4f192a4b4c19c94928ac3158484a8ea32b1a3b2a2b0c33924a110cead180fd1b8638dc0188ca501e6569470185611c6a10cc04792732099158677985cf173650142548e1d083a02dc2b055a5ab4603f46e18e371c72387401880fd194a12e419d808f209a553c37f870510061bc40728e2d07f64aa2ad1c12921e203cc12380312b4656466fa949f2b222f5aad1d4a7293a56849dc838aab430ce4ad0549da9da2ef4a4e8bd5084649caad0d4232b3754ec8c38e96a94f2d3c64a8ce525a6566c6655251897a1a84a53937124a1567e70e86a51d45567625d959b816e108c2b05599816e3a8a92ed2ad24b94e3e2a8938eab2f03f471b5595931e1a94514558793261a945165585827204dc1195429a76e0ad21bcc23706f208caa12c0cd28514bb628885a8a1e3561407e8e3700623294826870501e604ac8788e1d04ce3b440bd8c1b0e121bc4251808f0cda38b4259911907eb3894220847307ea079c7015119811e5524aa750f1ab0a03f46e18031194a38dc82686ff100603cc09583512b0e446471690f10b665094976919ea84b3bcc71c8e1d067612e4954c64b0d2543c6079812b06a243c411b924585da0a6288cc03101fa329471b84a301521f2c70e841d1c0543c607e8dc3094600c4652808f131e264c079835105f609a4119823701525144aa787cb1c3a50940a98423223244348788c1b279a4aa471a83f7055a06942a8853d2489561eac2803101fa329471b904d0e12200437f87a509460c6c09580f30c4e1a042ba95871c69564e133863d0c6a410a9b7c67b26dd5646764958f9d42563605b8423250654eaac5c4dd0b510746a1281d0ab1354ec66555879de638e47018e251c5a469c70e558581e6559618f92baaa770ce498953758cf24dd2a12c03d05351f863f0823683a34cac04e801303a250943f0c2310a724dca0a5c14b0fc1133e0478091197d020e04184cea9ff53fca9d80d701b6444aa1dc4a50d121634a1d55419b8654a63528df6aa3f33a43528ca4a9631aa46b0547f8e6e51faa48c9c9139a00928bbd3c922ee0a529f9c6af19c94fbe1a793eea7930a5428a82988e830cfc05c85c30972105c1d78740a7870d349e151d384ce474a9ddc7f526d94b966f995711bbd) (ReplayFast.packedGroup 6 0x4a467d8b79066e059c05a81e70e3e09346d78da725821c4439e91351b351c7e0188cfb06be0d2433f8db320ea4db43868d890de601a406490a50b3a36420f3c03119f62de405a81e7049a0d6c83a953901a2455a0f3d1eb27f2458a01bc627006e1c7c0f38be718b6023c2c0857518b21d1c0958ef31fb9079e38f80370c4e00c40f38d71192a37d4a4c8317027e023c38287030b021ccc3a285751e9e37cc3bd8747848e4aea0f3c031006e41e438f862703ce04ac3bd87471b62339c71b825d027e0c4c1978fa986b249fc145474780621dec313874725720b6418b825d1f52547a95cd1b5027e547c6528ef327e51d1e018872b1de64ae20f3c627068a0d7c12392b904ba0b3c96c8ce7293e3b2409f831305161d1c378873303c217cc0f38e5ea5b3189c1a2835f048e4ae410692d905b24b9618b82cf04ba3ea425183170cda097447c88f5169e339466594a706724c4cac6800300ce1c3404486f30ff61b8c938868101e215bc0b652d9a5720c5c167825d1f5255ca2b0c56123413ea609f8fa920994ae60188db11b5e320c04785750b011c7e01b8627006247dc38f82510ef6454c8f18591211e52646e186f326f61d9ca69508f8062059c67d825d211d47de0188c0117ce2fd462d8c0d1f4f09740e1831b209a0cdc33687068e3f00dc38f835b137a3e9c8f7d539025203448b2933b229a059c8344fa7806e1c7c1ad89bd02523e9a832c13f2abd252e673949f0b2204fc8829333235501fe0188db11296253c6b8807f19f53e9e01b803104ca454c50f825d1f4e339c6b18ecd2a7a11ba7d3c25d0c4e00c484781671f563e9c832904b060e0704a9e913d862e19b412e872d05ce492c3a5925926c21a3ca2e506582ce006c006801502b60274065910520ca02d4a76508f862e31c4a4d813f1f534fdc3814a1f806236c467d8b79190636cca9e9546937b00c40949165267641a41678db11296253c03fcc8300fe366a38fc03700620d7c1968349068e454c132810d23c6059c67d8c71027e023c8da933305210996ab68d0e821b00c41678cfb16f2320c6d98319016a070c38f4037821a04ac01b87b7006226f46008c0d18360b3413249bd80621dec13287b7848219268cf82d986a24ae2132c351039604249408fc70a1a4b6201bc10d0c4e00c416c8257006e300460d8c5b181a0c5c9bd82cd06b219b412e87650ece1d5c379874303824d1c659828b0b3a4c6a01bc031021a454c16c825702560424313877b006e049433b80a7274a4a2c2d985c70bfa180c30085cb0c86186c3db82651b62358c6fa85912a420cdc12e92ef056d0996018877b04ca0c5c3248dc326f60d643b386f328ea1da6659808707d1192618b80310ef60974324833702ce4d843a6874b0e7a1da410f83592915192633689251a4213bc9bd83590a2a1d943b387570de60704a718cb284cb00c43bd8d7119f6059c6c491f123e60e9c8f74125806e00c43bd8257024a36c46b185911d9a38dc18a957d2a460d62092c0310ef652fcabe954100621cac18b866d04ba04941ac87650ece1d5c37987430ff6128c0e08cb305161a0404393ce824b059c018872b04ba0c5c0958e390247048c8a6812504ca1bfc938814181f23892091c1670cda26f201bc0310ef6095c095832d06aa048c89e8db1143e288c6b18df50b223b3471b831504ba3ea48a68359016202b484787650ece492c3a48743038e4d84146828b0c8a192401b80f102824f5289ec12b06aa00c43bd872b297e550418b825d2279454e0c484df09a6190289ec1670cda04ac0918355065a45344ded08f137a47da847c2110e5a1b8c3a5876726c20d643478e38937b059c30191f101b6423a395cdb30d4a35ea16cc10d025600c439582d91802306c62d8c0d062e09749bd82cd06b219b43b287670d5e1d5c3798c59038226f216cc0310ef60b648cf9539274a478c33087ffa40e067484d42d9821200c43bd8fc725163f1431382d92a72029c9d291e30b8e172c30d85910ffe25c427785150a0e3d623ffc77b02ce33ec4928d21062e09749e8937b06b24a043b281c10ead0b66018877b297e0b648f1859102ce550216cd4bf2afa06249fc93b50a660b64307472b821a04ac313803105ea0cb41aa812325023f7416cc56d006252fc3bd919f1f8a167416c8db11bea38dc18a83590e561d923bdc77b1ae20b4c6e1477b859e0b446bd42d98cda128c16c83170d021fe43ff925928ea1cae0b382cf04ba45648f187e304221d5a16cc0311b2202442c0410da44604a408641eda53a0a320f5c01b002a50ba086c77b06be09343138031021a07040f58c0117ea316c59a8c0d18b216c4934831704ba19b419e856709461cac3fc873d0d02179410e41eb838209340f595392a8a070412682d903da2e2405a92e483db07b40f481c1049a03440b383370cda44f418b82cf229a492c05a9464a27b059c0188b791b5e02d42b3913d22a61bb434ec5f301c50b66336803119f6343c5b3831704ba0ce4173871329ed07ae01893010cda03a43a8953d02ce07ac5bc8bd917aa0c5c2db924a83d719b405a9075042e0c5c12e869c821b1dec1af824d0c4e00c408681eb041215b416c8c0118b60c5c251868120de1fe216cc50d0ada00c402382d90cee4b6696c830685b300c498080e905b2061c3a88167234202d483a82cf1f56)) (q (ReplayFast.packedGroup 6 0xd64098816502d6264470e8e351c5a08c421184b301fe02a420480e301c201ec2b1806702d90a3612e8309278e4724313828d019232cc89180871c4a0cbc1ac86a50ece3a243a1859d051604f4102428d8c4e097418487030de61d143b3828d01f2524c71245618246084401b8031065635ec39586af278e36ba108c03700620c841ae8561006e0c841848211137a3254a4c813f011e1bfc38292630e6607741708129273d26f609489bca26b33a466584b90d2526f601b832104220c844de9063a09a09924dec25d059e0c2437f870324c61d144de813f214a19fc14549bdab122d3a3f1c70d0b231bcc132d12319a908460188c83209a1bfc93180311ae204a45bc953b1b35048e01b830900620844095877b024636c46b18df50b2238dc19b825d06b21d9439b874926c2190c75080b928de087c9838ecc83cf50ac1ac4123806e00c4108877b02560c2413289bd006e0c24108812b05d200c419581e704ae099412e81f705e20bac3bd81232a72029c9d285b30c06190c3f1833702ce4d8483191f10e9a0364a5c47e39a424dec1ac87670de60a1e8918d508247095c018877b297e059c0919135050e1f8a091d4bf2afa00c43bd812306b21a948ccc76722fb1bcc8a9d1231d691f8e3bd87e2824738e4a5f81672afa097412b80310ef6454c091513dab3e423e321926684cb00c43bd8d7b1ae233ec9bd83590eca44f439b8749274a48dc32182e526c1079e018877b04ca079c4decdc326f60d643b386f3224637920f3c77b04ba079c313915323c6059ca5f8d21274a4dec1ac86610ece481c3a18197051509963bd8d7119f609943954211806e00c4190835d042215866d88df5059e3bfa108c129042109960b3953923c5084601b82e9064226f41ae807f0422343c64a949904ca2e2427ec1c309fa1bfa108c2110ac254e48f181672332423a108c2112a72478c0b39164842345f48cc8337042145f6018917d211e454c8f15187aa763102891c315093a03e40894fc7a8f2038277fcdb119ce527c3f0c13f0f6f443499991b48e3f04f42b682028b470ce48c342a7a4c64c4c6cd4037806200dc6008c5b181a0a9c2d18c1b059a0cbc38f94d3285a2f9a38fc03718b60a9c2d18c1b18b651049e38fdc8b470d143a3835f18b208fc5f3808f209a1bfc38292630e661efc62082e126260f560948b34854f00dc0188c01181a316c18b8bf5066e0f5460d82cd06b20a9c3b343d5825200dc5fa8c5b0062300418b948f0e1a0a9e379927101f23122086cb35181a2fd419b91f718b60d7c17a83491dfe49a201bc031021a1c7c095877b006e37d471b830f065e0d643b386f30fd63a1c15380310ef638dc6fa832f06b21dac37883d504820b64aa48ec887ab072c5128a2106a20424018877b1f8e0c1c75087b7278e12fc05393a51d92174431082bf084609cc2d1920501da0f5494447b7a33e16749448e5f010e530a01bc0310e3e1dec095810d006e1edc3f082d9227a00c4a8f813f011e429433f91228fc3516c9f892b91af61cac3578ef31b5d1ede38f812b021a00dc3db87e0a3df37cc3548df68fc3072c1a8810900621dec7e3945b25160c1c8e4919f014e4e942e8865104e6008c0068015057e1f842d18511263a08028e4d45b278e1674acf8439240a107420b8e448e3f04341a2874706be08fc38f8ec9293e04a46fa958f17ad448e891933323911c7e086834506be08fc3a381290e3d252e2118d9a8e3f252c106871f12964b94317867f19aa45ae09f90a5811e41ac8264f4f811e413433f906a8e3f00c438f494b806235c46f98c95293215d409f916a8e3f320c6d78b79011e0496ac68d9a821b00c4086812b0ef604946d88d631bea38dc12e8337061e0d643b2874926c2190c9d28ecd0c963afa092c031021a1dec0928d711b860c5c9bd83591e9e1d9a092c031021a1dec01b812504a2483433f871f0062429467d4125806204343bd812b006e079c12b894b02ce04943e080a723f217f4143c67f23e90496086825700621dec01b913d226a0a1c092513d80621caa4a5c03119f6348418b937b06b21d9c379927101f235423c2c0412701079e3bd945b03ce1c7e0b3871f23c5079e49089251a4252fc3578d610b2e1ea2086c031021a36c46b18df504ba0b3c19b831503ce0d6c3c2824d19ce527c4a5813f038654e40ee8ecd0e5e19bc3ab4785825255120f3c5911ac60d7ca4083470f09043601881e7021a35c464a8d0f29320c5c832410d83ce00dc086835b137a47bc4de812922794b663818745051144f650f825322fa46643178337227a070c66a51998cfe42928bed08f0fc744d48fc410d86be0cb41a48347021a287c906867f214a08460b3913d2902478c10887e2a14b31c409f93bc83cf079c0948d0f171200c46b883171bd64b043868f4f8de649c407c8de483cf00dc7a7812903ce4294317919906b609348be95391aa2059c99d953ea4ff040425b82b9276e04728bec75102ce1c7c143c67f23ea07cc8d5828722f946661af8349068e46643a891a102ce517a8cccd5102ce478c89ad38f031142960188cfb02ce4294126835b025244d28abc00d04e544d60188cfb02ce2de405a90752a7254fa852ccfb06be52041a380b516f13d3e01b81e71e9e04a45b38d59020246627a7c16723f21c7e9ff81890a6619a20f3c031059e) (q (ReplayFast.packedGroup 6 0x1ae471a422d857208b412e831d209a1c0c37987450ece05b47128e4d865e3caa15cc2b91b852e9ea5b8d20845b4fcc6524083845a020a50fd527233d286e37f87050eae1ccc13bc2e504ee077250bc1c3200e07724dec31b1a1e52640e1808f0e0a1ccc3df81dd1be604f42ad824f037d1f8618d866d0e0e4132365c643277d1ae62ba86b90b0103de07880f70d951d3e82687030e8a0c6c35c9007051d1ae61418f4e8d3f195c77245098a120a34095450998b604a460d86a518ba1dbc054900a851b06a401b8c5b051a0d0c28486b9048e3164350869f18b91ae659a8c5b17ce413437f8bf50b62552c0e185668a132cd45f3904d0e0a1e3439986ff24c6023c1a1835f05d60bb435c850918b21efc170874e8a132cd446488c506861ebc62e85cf0f924b9c1bc865d0cb6310423a8481093e30d42c4859507da4bfc28491968f5f0d043a7d31318811ae659a8be717ea16c419e81c328fd0a361468067049a3164350838baa4e3172146c0311802019c11f8bf5291e0a3438641a9825206a2108c03d039b142c0b041a983520844018838b1b623b245eb8315039a08fc673949f027e3a8405b842301c21bb437792630e624c4c34ec2e103b9073601b834306be0bac190949f0d3a0734766469d806236c4673813f2a6a4b6c38687110e621bc49b781e0871706a41088037071608fc34e869f8cae4cd411482c68d3b55cc82687030e8a1c14399808f063a00c4245813f214a07742ba867f05ca0a3c07c8eb0871706a41088037068600c41af82eb06420e2c35c869d0d3e456234ec031289e1a7404780db221a481499980a307be46d4904813f0aea36ba35cd5730916023c3f0438b806e07341c5469f8cae4cd411782c28d3b513c82687050de2023c018949d01ca02dc74f8d9b0be645aa1c5d1a10d3a0e2c0cf9573209a429437f857524c64b6c765438b871655ca34ec031016e55cc245813f214a15d474f41a9842200dc0d48bd7048e0d0c1af83212a6a1a7496d93df1d991a7638886f129b506a601b821127be00dc1088343048e0d7c19081a900d21a747308cb1174e508c96d469d854e035c659869d027e513a0d4c343048e0d7c19082ed03511a7603480310dfe498c34e80a9174e4b6c730469d80d21a7489f86dd22c11a7672680b7174d06a61539063054e1bfc38292630de21ca434e80a904620594a27813f011e039485281a9081e15b42a186168d3b1a7496d838b19d11a76a76954e854f00c46418b791b6641341a082a70dfd08460948210843f12d43494211806208446d88d6317ae3afc960870d02471bcc0914211806e08443a787af137a087c34683570cae4cd42d980d126761a7434f94a3143e2ef234fc7110e7a1a7c10d469d862e285c50d8bd51d3e1ae4a519439101e1c3438881c50de61cf4938821b01e203dc0b486c0843f419499a85b326761a742d98bbd0846087c8918bc4843f1bfc38287370de2038c0cc821b843e0b8410d469d89460c5c19e94a30e1a1c4437987fb0de21cf4938821f050a066434e8680a0cb1a3418b866d06860d5c50b8a1b17aa51a475e833d2582073499a870d0e22096c2d986f30dc61cf493881c5043e03c407b81690d82203c35c4a1f884610f48b349bd9ab235845b3874f266a16cc99d8d47050e108c25b86ff255a102c1c38d2c8f5f08443d78751137a1a848d080b501a2034c75185b922d926f6a348ecb01a2034c74f85c322d91ebe01b82110e9e1d443d7953d09460c5c35091a11d8202d496084b70e1a1c4437987fb0e7a49c414286810bca17cc10f819907191ebea9e8bd51d9651a49b687110e7a03440698e9f0b8651bc0cc90728e9f00c467d8b79016a0cf483a8da725821c4439e8657266a16cc10f869f82ca0b1a2b0c34306be0bac0e644fd840e070437142118062084412684fd1b62358c6738315027e0f54397873524c64964a0c846302522f5cab0948c89fb08441268037068604a401b80310e9e13f4068933b266a180434f916889fb13f418e82af0f5e54f418e8ce90ac209923a7c03700621d3c32b933501a24cec300866920f21a7c76b880d833e45123a7c4fd063a0abc3a787afa0ca41323a7d53d0e9d13f60188cfb1906287c5bc84fd209919262b386fe842300dc1a18031042219246d88d6319ce0c5409f81c307aa1cbc094835f17ae5584175833d28fd1926094916f042200dc1a1835f05d6073450f82af063a00c4a9e86490ac249c499d80d105020a1489f907922c51926a9e8ce928ba2f640e186ff016a51fa2b0c6ff0e0a498c39981ff07ab04fc4064211806e019e1a192b2806f00c401b830900ce3004606821118360b3419783590ece0a363799123189108460338c5b006e0c845f3904d0dfe498c606918707a9019e01b8309006208443bd80671c6e37d419783590ece1bcc0188db10247448c7594067806e00c4108832b0246019c6e1828d04820ae2146c21100ce370c14682b98d5e37ca146c06702460844095803705da370ca92952880cf00dc091821100ce00c419582410c9204aa0f3c1e70f5d05b607c93fc82d700c496840678ac200dc108812b024600c43bd825d0cda0cac0eb828d233e4e9405386430b6605ac19786af00ce448c758416b9c3a38d403dc423087a4812033c6f30ece1c1437886ff0e924ab410682ed06120ba43ab82b70572) (ReplayFast.packedGroup 6 0x1ad40a2855b101e1f6c3e3857f0776028c796851b0a420862158c12903860a9c21987392b0238e20a5c12904aa00c40a58c011b5e00c467d927700620ac413ecf1b1b45052e15d812904aa09f46908469011e052a237c35908d30b34a938d0e8867023c379807f08d2506213ec2bb0252095413e80028563070c04783190dfe1c1439b86f10e6603840ee81e30bce04f4a5e821a829744340a5876e821f023c18c9419021e11a41d8427d8386023c18c8109014e16cc13e8331066e263c71a8dc308661fac708943b05d63b443b781650152086c39c873f0e621b4c15844338386023c18c87050de21ccc158c1e30be63f1a13ec0a70b66070c047831904fa5064234807f0e7251e410e427d83861bfc382873303ba0ac4140827d1f8a1d5a15dc12900620aec1facd7b1b5e1aa46d942bb82520a961528d2129623592152c25503860a9c15d82a487bf0abc88642a59e360a921d8c28104f21e640ee42bb811e0c4c38286f30e661d9c0ee82b101f20a047958e24856345fc7af82af8626286a153c331067e38e2152ceb51c4a099635494e0845b4f8ca3e8f4a83ff55f4687833b1ac907260e1808f0632078c158873508c6565a0e2c56d0aee1a2469d41418ada15dc3448d9080ff0c643798731038a1b8a001c5090282000c03f812b006236c45eb8ce7293e093c0e4834504ca173c94d822d0c8637d475f833904ba43c4080870f0e9607fc15d426597ae3b34132953525b509963f0870c83ff059477041c999ce0c640188db117ae358c0e180b5067a072476683490ace3a8406886ff0e5e44dc7a2810f03ba1c3413e86e283930cf40e1831926da11bc38686f30e620716087827d03b901fe0a0812b00063b240a08bd7293e14240e2949f17ae01fc3658d62838b563c6fa40c780b24b0c110407f816a403a003c7651e55000e33681410a120c7403f8b4f018e32540e28003048a001c2e783530062320c12e83390f9243c4321870d0e1e3374371874b020207043ca82ba800f2d3c674803119063b9437f82648007071403f8141169e031c64a8ce5041a00c4641825d067223e447a831d0cda4b4ca278ccb278a337438687110de61b8c37886d1196649c4044808d01e2514c00186c1000e1b6c0e480010762525a0e2c14100fe2d3c0638c9518e202d40188c8306724b4c3f1811e818f05047e4807f0a123294063822d194a090c0bd95730686195c40240c78a12050403f80c7049e15845a78c71067a00c46418ce90fc607fa063c07f18e205045a780c72af503a689b8cca818f339419e80b506860a8447c88f50062320c18e8657252e1a1c66e84a92582332c1fa870d0e2255c41c686f30e7a1b440e28cb324e2086c205808d000603c496191ac80ff05047e4904d0dfe498c0a08509018e03a4152807f1736370ca9d8e1c80ff01fc12783490b9e56143e4855b0caa19448cb86150e8e3b84176817d046e033400f94ca80ff459499d90691f4e01fa152c2a5173610cc6e142a5854a090c82687050e661bfc931808f054e43c46f9939f05c21efa153d04d0e0a1e34047803116f22f545de8575055e108c24f9209221a48141ef8bb2854b413437f9263137a0a946ac85a316cd03a6074812b049e413438187450dfe0c742ad82a7142e3b946fb825d0e9e3ad2772d26325b60d04acd93b8942f156c82687030e8a0c745c4825d178a1d3e07c874f02d91ae62d18d5881d3468482686ff24c603a4a9d833924a23a8a157c08f0d71031e82686ff24c6050428480c7069e0abc38b8b9b2946348412285cf02f608cc17d8f308e2f093c2b042afa09a1c1439986ff24c6023c1578b9b1c6a1efc170955c855f0d3c2518657054a0abc0bd824310090abe99d8d6129d6351a152d04d0e0a1ccc04781c3054a52a2063d04d0dfe498c0a082af173638e406392da855f14240a0904d0e2e1c14399808f063a0aba116c24f068608b2157c509049e0d0c0a0855b142e0d7c1758f31055d1c5eabf9563233e1b2e1a58243045b0d7c1758f308283142401881290282527c6738db11c6e0c64116871706aa12fc7728df504ba0b341978e4d0eca1d9c3a486f3283211a43ab81c10386358c12285cf230a1b2c1194ee5a93e339ca9387179c6e00c46d88f4f1c6e3b3419a83190ab63b947958717256e358a38bc66f006236c40e187170e6209dc371471783861ce438b422d8282339c0948e37201608b2852c62122ad402e0188db12a4e3d3e6fa82cd1c9a3b963b387e18de65452116cec92a9238da0a0c1290a1208b401881411af6320c82686ff0e6e1a946d98ef323ae33ec0e1923682830c747728f4f20e6023c82687050e660504779900b26f609dc16687e10386343a0a0cee51e9e0504839cc95059a32920a0c1410d4a418e1668df68283370c805825d048a156c0a0874e9e9f3b9418e8f4f1de6418c64a8ca5065e41961ac85918b221d9a831d04d0de61d9c805937b1e55402e6e18fa71a413d3e772831d2a3e413438186f30e8a1d9c7a78dc304ba05b47124f4f8d4a39346fb4ee58ab6549c7a7951f209a1c14399808f063a4adc13b94bf1dca070c19887e09e9f549c2ad8f4e9dcb329471c8ee51a413d3ea8f904d0de61d9c95b94bf1e9e401e1988f2a9e9f38e4772d04d0dfe1cdcac1422d825208b250fc22b04a908b60b58a1f045a0ae41668ca504d2)))) (q (q (ReplayFast.packedGroup 6 0x36c22f6d587144915fe2c5859720591426094919e854704a41518002893f0ebc20b840883db03e40f64145829e026c102407b800601561248066805b033c093400380aa000c0168be70a1200c424f8ca5190601ec3f192f480f700c424f8ca519060c5447b88fb028a029c9d285d12a4e325419783590ece1bcc3f5807b197d142602a8be7005a14240188c8319d215fc83985ed194919ce2cc84448bdb0cd40188c83062a41922bfc17b194a1aa467282450b21142602a8be7005a000c24fc32325410e2e3548c5884c70cbc19a8df680ff1c143788fc680ab14240958055011e142460d8031180200b41a8807f18b2098c606832f059a3cac3b586f11882108c35480e129663172131c0550a1201fc62c8c1b0d520e2a03fc0550a12306c0188c0100fe30341668e4d0ece1bcc78d8c4880ff142402a8c1b0062300401680031de63174337833500fe07041a88319188212e41318c35268e12841d786ff0eba31442208c4884c712942cc8445234a0bac46488c5086618cc7f283b7208501ee21982be80ab1424016805500f604ac0518263093e3bcc047831900623c5c2bf85ed0ce60b346c88db31b363d2c25083af09721bfc3ae8da30882369a339c08f221917b60478dd71bbe105c21c91128aff0d4418c80311af638446e18e3904ba3d2c19d86ff0e0a200c3ab86f10382387425c92a3015208dc71685b32551127e051808f2a19098e12282d904c600c41fa849f065e0c641668f4329d21aa4744449f811e1a446f98dd70e0a15dc3c6849e84c7023c18c8e351c223d2c2508577286a1c1203dc5090256098c001802d0afe01ea2cfd3f70e5915fe0b984a50b3211142ad84330c66183c2e493090b2105ce1b5836f2b263e6a03dc26300060154284802d021212940478675006210cc2bf807b097e029c9d2927d0ba6174432884ef003a003c4a6896d013a0b34886407b806247bc0b98db31d963a8c166807a8aff10cc4c9898f02e638e405392872749098e2848263025504960188b79024a36ba131c509005a01542bf82d9048a023c01882631bee36cc7658e391d460b34211843d223d15fe0018433005a564c2bf80a7274a1944060801d001e0272219c4a5086515fe284802d00aa00c41318df71b6638e4166832f1e561d9c3798f1b1d69098e1228173806219c4131833504ca1bcc3b3817284c738d46e18e2d1c3a389419d864b096a16d478d82630d2505cea6986a9059a37ca087c08f021d0156016808f0afe0154082817b0b210416051950c80ab15fc051808f0a1200b4095824502f60a8410681191cd610ec88490f300aa05cc39186fb020a43b22bfc02d0a12000c2f6857f02550de617683788aff05ec2bf85918ab606f22bfc59f02f615fc2c845ed8a1204ac01680030bda167ea938a2d145205ec2cf45ed805a14242f680028b233b44a04813b0b2119c66bd86498d5236ba2f6c2450afe05ec2f682450afe05ec50c859e8bdb1aa44c7859f9da250242c8c2eb0b0b19641ff457f93261aa450e4531827a0a3a284c02d00060c8c3a38129005a000c19192a1166a023c18c8c590a120b8462080b708461f2c070848f0dde4fec398926e8a1300b4001832302524a8462c8b35011e541c620449f9bae377c25092f2829715b49fd40e9849e55ba016c14b18e200b45a7803119061f8c074446986461a120a5c02d029604aa03fc08f00fd10ce2cf84278c7211121ffc4a50d121a142c6859f26a501fe03f87671e56043e157810e856302d404781c300fe1bbc386936d056203842f68eca87bf2f545ec86a91735052e00183230296469405184cf005a0c641ef8bf516ce51cc12786ff24c64a14687953b1a8d0f7e18c803103860ffca9e83df16f236446d985851e950ffe1a4933b01a2437412793470c922cd21efc1c32a7a10cc377870d07be02d49b680e11d12109c73043df86322cd45ec8bb3049e19bc1ef8f4a8297023c18c8003064600b4018814b16f236bc67d80b5038607146d983490ace050439793e2838b0cf47c7414b82963584016808f0632000c19183ff05c207140f187350da64b521ffcb67011e541c6a342bb8a6213ba0a5c02d02964cec04782bb067a2f54a328bbd0846038492e87ca85774cec0e1843305621c342d9946525ce12a408f414b805a4ceca9e814b05625544765414b838600b4a9e84330e1a023c18c800326da2f54a5d83230e0a1ccc0f1856d0aee1a245d9402d825200b40a58c7084fb0bac76882c502ca423a0a5cca5066200c4641831502960d64839814519d2335489186ff10061cdc66585c328de4f5c89a414b806216446414145aa4e41ca016c14b0252000c0168d2104fa3594047876f0576051437742bb81520aea13ec03119f60cd413e82cd1a1e354478d8d51093a0d3433786ff0e12200c23480a9024e35642548d4708821d7476983ff1a761a4c8d286430dc911a604787050de20aee0708d47083a34b213ec3351e561d9c0a2c6f31e363542016c1290062070c0a28d7b066200b46d992370e721bcc13e402d8062023c18c82bb24ee00b215dc03104f905160948145014e16cc15d833128f20ac215dc0a70b66522c15883372a4e370a158c1c308664ea20a2c14b02520a9c15881c308661d9c39c808f06321784001867d06b2043c38282af0e6619bc338867303ba078c62e8a271456) (q (ReplayFast.packedGroup 6 0x4a2c1388287251208042cd83f50546192437f880302fd0a1e08483510396026433a83070fe2071401882870b360fd432487050f1a0b72138c4eb004609ca0bfc5a10b1e0cec1a8823d02fe4a4c2d9827d1c5a1aa475e417f82fe06bc277863304e10b760848351039619d418387f1010e0a1c2b682dd04e6006c006809e85bb18cc342848f05ba1aa470e92f31c210b7674f92f31d090a8e6e186a91be50a1e3f893050d06053c825801b013d02660e28351021208f40e5919f0bda1b2c77d855b01324a249e88679050e0c1a04cc55b047a072c1a88efb021200c404c93d10e3654bc143c6210c3a19a204cc55b01320d44084823d03964c143078151029e3f9404f867900360c1c82582718c4219a204cc351021208f40e587710b3a4a24823809b013219e4183827128a20bbc01241c586a2042411e81cb02f63b7c949810d0cea1fc4183928b04da06d40a79451263a4ac4898410d847a0d440bd9293233e17b4365855b0b9206dc0a8902d281101ee02a800300cf0c84950405b896a12e474b4055800600c402d8055180216c462e8b35062a4b6c38686f3268e019c37d8fdc80cf00c46008315166a16c496d870d0de64d1c00183210fe2000c1908c5b0d4231641268067021901560e2805b000601546b28bd92a7a00c46d983290fe201ec32441c580060154194805b00620a1c5bc8cfb067a4db438686f3038a35ec18787eb0fe236420e2c33d26da1c44368870d0de612f405a8031065209243f88d910fd60b740e28daf0ab617142d9849f1b350a1e001805500b60a8c5b38341050e53e437f42a3865254f4151936d0e1a1bcc3f88648854713f419483df0496166c2ad87f10c2e19245d9840f0e0a024415144fdaa7a0c541948249250a1fc432486ff0e06498c3a2936d17122f1427e825d01f24f2c2cd813d0d231a0c32cc627051d192618a864889fb0ca43f8831517aa2ecc04887eb085a1c14151c6f129f509f625a92a880ab016c7e4805b0006015471c8ecd1aca2f64a9e807b049200c46d9866d06423594a9e8bd9298a1c34151916e80f7531c37f405580b6000c01880551b6235ec5bc8cfb063a0c84124833d26da41d4386835f0de61fac6598d91010e30ba02ac05b000601546908d6316ce0c84124807b1a1e1d441af82f526321bfc93186b880ab015409583152a7a09f427e8649a2464da227ec24906420d7c17a83150dfe1c0c38492630e8a20049b68bd71712128c12e8bc50c5e03e4153c6810e3e0a3a13ec24906420d7c18a827d054e156c617859d0c2e183c043840f0b6632cc08a933b1d422f5c2338463249a4b6a153d53d20c24db4389880b054d0ef62b686270d010a9ea9e906126da1c3425e866f22de0a8c6fa8ec92a8616dc155869285471fec18a84a324e213f414294a484fb0924a9e86ff24c64ab49b68bd72342156c2ce86170c1e103c2d9933b177a12e4a50840a80ab0154095405b8252016c5fa8c1b18ba0a9c7ee800306520c3c0188c0104fa303416683590ece1bcc3f8934684fb0d3400183290cde0c3c0188c010d521fc462c8c35268e31242cd84a101221bfc382870301f21a0c95586f10f42189c23a8c51024e12d422080a90eba11441de80e080b704a4001805b04fa00c467d8d211a1e0b3412e8d650cde0c3c0ff94bf06521fc4a398d510dfe1c0c07c87570e8a0a240e094b1027a092c2cd820284fb016c0ff8129006209f46fb8db31c720c3c166919906b109f613e805b03fe000c15183290fe21924125859b0ab61a0c30785090c4e4c7c09e86910b6600c4187872b1b221fac6cd86f301721962395c25d059a3ea2348c5b30d221bcc9d586588c9300c432486a90d6b37cc16694e8854709f402d812900621ad418781ff0d4a37d4091c2cd024509f602d81291b8600c46bd8e031c3a389489186ff0f4a469c716405b8252000c1a6827d0652016c6b28e39061e1bec74480910fd60a8c3828ecb0de2092c2cd855b2556185c23a92208df70ca43f846d38e02448a151ce39061e02443f5842d0e0a1bc47f680e080b70d3413e8109000604a402d8d21061e24940188cfb0cea0ca494587f128e6354438180f90e8a52c4125859b0d06189c31986392a56096c17d828f027a080a02dc2a304fa000c19487f100b6166c2c5c55b0872185a02dc05b00050a8e001824b00b704a413e83290fe2016c01883f50d520c2c7428eb11d7a1fac384866f096a11047698e9e80b700c46bd8e351c220c5404887eb085a016c382427d8252000c151827d233e28a451680311b6635941a6855b0b16183c2d98ea3017245f432cc73902e305c410d4509829e06fa13ec2a30252000c284827d297d15fe09a8137036d09f6018834d0ab617b4365858b0c1e1b4c32185b3054e15fc13e86591d411b4e33482c7058a060c137864109aa177a32cc17124cd09f601886b5054e0d34acf84b904fa19bc27e88070d26190c33482c505f609bc10181510c8113f618b86f3196649c4043827909f9162e2c58597205a19a4162826f0c8115fe36580310d6a17b4153857f1c6e0c54091c35902461d9a2bfc55b0afe0a9c1a686a50cb20bac76882c502ca44f232cd18f1c5a12d432c864308ae0b1c96792028cb3482c90786930cb2194c40393d10de632cc0438207039e177a2bfc5b30d1e183c2bf920e8d97565451046b58e56) (ReplayFast.packedGroup 6 0x339c6b181c3067e043c77f446f800600c46d78ce51ac20c541ea873524b25382177c19100050b76185830d19050ae629d861e850f156c95b41b783860c4c37141238b86127a07fc3170d01031e28881be807f1cc4371827f03bd009638687110dc61cf412d8f3f042d000e14381231836031c59a8333061e23244628003007e072c0128c4126261c3437993470df6316c65980870d5e31643e482410b12167410291ff0a164bfc9e340c7824600fc0128c411de63164211828718360c3c46180311802231c10680a7274a549c2d98643181a3144197825d059a12cc0db835901fe1d943b5876f255a1d2437880a908160adc07180e1005202240634123850e048c09542a7a9e64c4a138c3291dd907de166932883cf007400b9424824700c40018025007e079c33b8353021207ec05385d1274a3d4c0e595270ca2048c0fb84ee83f74a2c1948a2083ef289413881f586520c1a0f3c025274a029c01f8ef30006079c0fa4123847a048a0f3c6af143228740f341f58006009401f80a7274a0a1c4c9898f03cf174411e82bf024705442ac81be807f0a1c0958025007e000c09183292a4e00da091c03f0062300418a828718362fd401280031882048c62d87f1186a4d1c048816ba4a652ba091c0311802549c606825d059a01ec624403f850e04ac012800302460ca41438031007e079c6d895270bda05aa0f3c03f02460ba4012800305d6079c2f684bf2592171c34393c305821dbca178137003e020497f93d303df054410241e7800600941438123007e079ca93937b06520c2415c82cd06b21d9c37991231d660ca415c86af04ba0b3403d8eb083cf549c0f38993131e17220f3c7c105d212fc9648687065214d401881e726ee194471a8e37040a054470e84231c4a1904317843d243d079e0fd81b4807f048c0018329050e00c412582ef0246000c0fb81ef03ea092c194828705ba00fc0f386b50b4a1abc6b141e79c6e38d470880910ae6160487f8283224100fe091800303ee07d4125802505d212fc34392c9007e135421e83e90efe002c004942e836f0b340f3417f82a206da091c28702560a9c18780250062048c237817f19f511be18786b928e61bcc3b3830f08dd1ae6198830f0c921c1437986f10ece0d6416695271bae0244a578dde88df549c9bd846e8bdb1f042c845a586620c3c15c86b5059a1abc1ac92911d0d048e01282a70246000c2d287f1006236c4084867706aa4a2c4a886af1b5e17262ad87a902a206fa2d2c02500060a9c16e8123050e1fc43e0859126f60c3c15c83df0ece1bcc8918eb10d5e3aca15cc2b91be90a9e143812b050e0a9c2d280248b6314442d345a5806235ec18a8e110fd61bfc9568d212916029c2d98e2d1c3a12cc24f42a7850e04ac1438123004a000c3f882a683db0c540f642a7806235eca938dc304ba348419b8e371c4a128c33683150c5e448c07c86ff0e061c243ab8745100207041534123850e048c09541ed83da448a27ed37125810e2e00e80170195048e0918003050e00c41c58cfb1af60c3c3f8817f854636440bf87ea87170094001824b0716549c27e86b526f60c5432487050de61bc43b38359059a375c04893ab107513f600187f10245111e825801b80360054067438b80060a1c09183151a421fc470880910fd61c1437894af1c39048e143812b0006092c143803105de009416e8003050e0c541c58d631c6e37d419881228717092c18a80310cda2e9c15c833704ba0e2c0e082e70eae49643b291231c4a0f7e166835887174e9432883550cee042418381eb04e50bbe9688db085bb549c012428780060a1c11f8025051b0d249594287804a0d24001832100620a1c3f88129257a300461a83150942024408a906f0dfd0a1e094828705190a2e126956e850f0094001826d86420924ab741fd866e460a0bfc7050de252bc6cd414f866e043612e870680cf34ec19e8bb280ab16cc10d4025800601540128c5d00ce043471c80311b6609b437f9263029e37dc13182cd02fd053e71c823d145228b40e58edf029e02a45ec833303f909b601891531b6505fe0188db3062a4c520a7c109065219d40e58351060e08f476f817f04da08040a79450821b043409541fd823e12dc760410d806236cc7668e39021a37dc0b6c2cd04ba3ad403dc31522464a740b64067804a0154001806718b900960018055039600c40128c01062a01ec1458b35050e07f49a386ff24c61eba143c02500aa01ec16e8c1b050e000a16ec0030652488a145cc410252306c33a835100060ca40e58109060e096c0188c01062a19bc25c828703fa30d49a384a101220ebc20b86ff0e0a1c0c3ae878d0e8a4bcc1e4856d0406312409e80f9088e0a3a143c241071507f619485a5250230120e2c59b25021a0a03dc055000601ec09580ef847e49aa03dc02502523f72012c07b004a04aa04cc26f0585021612e828a804b000c04c82dd03f6053c09a8055047a072c19482eb06a201ec0e2823102fa0d442f68085024e009423f80ee838b000c02a823d038a156c0de80550006026411e81c505ba156c0fe828685bb015400181c5047a4f72151c0911b210a1e117860e838b000c04c832900f6467a04cc05500f60264001417f839608f40bd8edf02fe1fc498e417f829e06d204cc1c506a2042411e81cb0062026433a87f1060e))) (q (ReplayFast.packedGroup 6 0x1414286866885ef141494a4147873e00bc0a341fb87160bdc27741e989de00440b141c9a2a20aa489d41258ef6303460082cd1835019e00d833a8007122c001812a806f4e5c0b085110d05000e03380a7274a14d41aa81090006064424581c90062049433b95270ef64e7401b867d0652108c0fd81e90763478c1d891b489170724092828d00cd07a624581e9057d002e00580090199122e26a947b214a05821fad1f3032a42c217bc2f7003e032a16cced7034a2032134d14122d2068c76b41e9802205820e4c067000606440e4825705b204aa0e4c129024a0c84033834900060644018867704d2072421183f503e607a40b093fb0d06003423e863308df09cc18343f5824a000c0c88269047e04a437d83f52676034421d8e6b00c6067c83643f581a20fd2211c5a10c721a0a1fad33b087639ac8b341c98df6019c11f8657266a4cdc9fd933b01a210ec735809703e6459c0318193229d0496092812b0006049401881c90ef6064412c8067274a029c29a939d000600c40c891e3076246d436e87fe8763065484d41c9824a072409541d1a20641740ce91148393019c9d2865d014e0d3c0928003032207240e882ef05d6519c768822f0edd0bbe0848677251650ea0e8c00303220964ad2412580ce0d240e4832306be000c1778129024a33945a78c95199656740348cb0824b019c1778129069204940e883f50d0d0746001812905de019c0c88253024a0d241fa92c90ba208ac03383490252000c177812507ea4b2429a813f006207241918191028219dc04781d10762129416780a327724362092c0311ae2023c09243f588ea0746001813f03924fec2b682ef0252023c0f0873524b2448c0e88de485df019c1a481c906460d7c03380030322094c01881c90646050409483490cee0bbc3638687266e174c11485d1045612149fd868505864a2c286861d2896030444a959312a2279c047813f016e43621d8cf9521f24a2c05184a529dd0bbe32b806683930724095803785de00dca9380668677188413942bd84ba0abe19c927e824712e405c812285470c5415142a5827e306a151c49d212109f615783b1022d019e01882ef00ce36cc62e827d17b20a8c71c830b06660b4ca6483588547019c13e8bd91d9600c46d9831503920a8c37d8e89085a1fac04887050de2566407042a385de019c01881c91b663174674813f212a3b2c2378eb50ada41ac78d427d8062019c6d982ef18ba04a471c830b04fa3b2c8cf86fb1d1210b43f580910e0a1bc49b580e484fb00c40338db305de3174674813f212a04a471c825905a61eda082c6270889019e01880671b5e04141fa848b1b621bec094803116f2364419082a304fa488c67d427d86824db405a86c480cf0bbc033833506161aa462c82d31d6206a6369835880cf06a4033919f020a1bec7088e25062a1fac384866f1c5a12d42208ed31c3907e619d827c821f02d41c64067820a07240fc83210fe2000c2f6812906be0d1403383150c920a9437f87050e061cdc3f28745021e45fa0fcc10503f20722087c2cf033e06640d2810f1a1d07e619087f1047e04a4033800303f2067c0cc81a50006019c03483150c920a9437f87050e061cdc3f28745021e34b2033c64908461bfc38292630de2039421680671a764db45d9410f8b6e0cfc10c821b05ca036c147810f0bed07e611f832102521fc415e82a50fe2000c0fc842321d507e60f881f922f21a0c0d186672301108e32480910dfe019c69d956717650af683b82a58c9203e437f8d512ad22f12148c33f26d907b631381ec835306a471a41ffa59a127a0d4c10506420c540d487f11d0a1fac37f926303fe04a45ea834117aa0414190936d257635820ffc315020a0c840d487f11d0a1fac38286f1012208fc6b094af1d3d06a617781a918b10416018810506ae07fc338426598b204fc67241ff820a0c2c19a82ef0d52316416983590ece1bcc1324141a0f24fc4341410f8c4e4cfa082c10f006207fc08283f5028200c46b88c83011e04a4092414180621a846d883230006320c0a0808f1b463c6c382873303c21bc4148819f12960392148c0310d4236c4641832302820c640478da31e361c1439981e3038207843f286f10006011c33a894d12a20a940518d912a3610b40d181950bee441434782bd224909a60d48002820b07fc00182ef00620a442678259194a09a4082813f0866057470e8423087a018a267c129099e33545a791230dfe498ca2792da854b0c8c15244cf800604fc0948031011e11bc2b681e10e6a496478d94bb0682541c747446f86461a2434180a320f243fc2f982b18876018a152c58507fe0614163429183fe1a8400182ef035238da0ffc003006236bc71a8ce5027e0724672808f006236bc18a83231d62538407c87050e061ccc3a281e103ba15b417286908393000c17781a8821f0bbc129803108de1a8408783f519f6320c6d883230bda16dc19f8141039235c2087c2ef08de1a8412980030cde043c152812b0bda07fc14882cf192a343c1588b8885230c8c1af800300620a4434484a527e21a148da8627027e1722148c4cf01460a422f6c32325090a96177825308de1a8408780030cde0a940ff8129194a34846e183150b6e070c92545c9992a33542d2c25d03d90a961a68559054a32922acc32306bd043e001866f0062) (q (ReplayFast.packedGroup 6 0x17740c782c900ea3ddc02482ad05aa0f6413a8f5d1f59009e0bb851d072a0e0417f82f9058206442a08027049607a47bb8fbd0092180c2fe8fb31f760eb427985490fae0b2414e41e98a82147402580750fce17741d583a50f9e151c27881e9098f09d434c41e98cf619e409a84c71eba07a429b9012804f150403986d909e6009c7dd46d98a3a151c3e785dd0a9e01d436c8fbc8a9f153c390c04b0d7d153e7bb82ad1b99150628e85e100e615047dd8f771f7a13cc36c854b0f9e4bdc3da854e8db30e942a7c54f1f6115062f0802680e719ec33a8540804f012c03985dd0f9e1c94164851d0d3209d436c86bf00e200049ab84f1004e058c0f981f11e651b6602580730e4a0b241ec83a5098e153c8cd90128a9f19ec33b86d8898f466c802438183663be47718edd0a42131c390854f1e0214dc778845707011c860c893510bba1f3c290854709ee1b368cd8eee8a9f19ec33a85e10bc63bf42a0c1f325d9131e0c893510bba1f3c290867b0cf219dc09a8f2d1dde13dc77685471de217841b684ef0a223bf42f185d51e0105de1ca81b305fe0be416081910cf219dc0bb84c70a523c12263c6790cee131c7e085298a76197a263c04b042614ec8208f8d0f621c9416483d92336405a1ecc3ab26b9084e025836d0cf619e433b81351e5a13bc278821307b2197c3668f8c87b319e433b83d8842719e433b821307b3197c82042138cf219dc1d584c682ef0e540d982ff05f20b040c886790cee084c79681770cbe3cfa112c3a5075640120bbc2250a820f6477c8ee31dde0aa427b817687b3150429483d88a8319e433b865f1f1914a629487b30f624072294c6790cee1c941648071005e131e32f901687b33edc7d88fad09ee00bc3e64213844a0e540d981910a32084c7db8ee31f623f041d283d905921f5c99686631f7d0f661d2829d80e200ac7ad4213844a0e540d98191042614d48208f051f1a409c1d287b10e4a0b24038802b1ee9084e112839503660bfc17c82c10322150410982a91dba3e147c08f8b074a153c79c829d0f9e1f5c2ee92f70592088492f83f70b723e0c2638f7f00820004787808103e20f6405044c7874a3b221c0c1911dba14a476d4213832214643ec85dd0f9e1c8c0c787210fb6134c0d9867b0cea0e04109820d047a09142d484c712d63be47808efd0aa713cca1f44c78a3206442638ef926ae3bf2263c4d30a321f7c2a982d48703134c0c8901d20460b5413a87e91de24bf41d59019200a01047ae88eb0702198c0eb9021077640942f1867f098d084e0c885190fb217743e7872505921c8c0c784d30366084c2f0824b12c225ac77c8eed0742151c7778ef509e601044758efc92d706441d282d51dfe09d47ae49618322131477c82d500e2154e13a802702c50a7676e8f851f160e943f442138cee19d42a982131e0240f41d282d71b9e1a946e842138cee19d410a820f04260a746fe8dfb0d5e0b5a14ec5b7053a37822a9c6770cea344468986a11a290e560de8553026a0bfc17c82c1037a142c332867b0cf23cb4277836d0cce25847988f3f1f9e25ac1cf8f7f1fd2405422b839492d73bac76e82ab08ae25aa79fcf05204e0e7c80b4f319dc63ec41cf8fac92c30bfc17c82c10cee25844d889bb0c9640047e082a91f193cb633d8679026a0dac28b84ee9dff4074806839f1df13bee27b84f520293bb627b839d26613b96290854a82bb142c0d981f302b905d629081749daf02fc95a4ecb86921a1a764c02f034a147c9a492569d6307c49d7452b8a564c3274fc13f0b0936be3558db684cb09946d74e8985d20bac742d2cf058139e68498193215d39ae3518eb89c9b0c849124e49a54a130a71ac3230d0534a619191a499cb0d4c94d4c598b1a0eda602c0bf24990b6618a811284d30b6413448f591ea0eac1d2921097ab06240c384d3209d056e0ad815d0012134c9b945c5849a1712055c4a10155108e194842280b712bc02d4bb383a649d2327c0590c9d2e9e19c83411a292e6e18c811494530ba4162420b826e082a513d0a1032a4792510c4af096212ac5e94a1da42642841cf9216943712bc2588a5c8e5b1cb45224a19816a523250bc0c919dd28060098009013926f629f84ee929742ac1ce90ac91eb48541cf9218918748a41cf922a9077428c84e839d213d1f9609a87e4901b0c941019471040d201608491d29003125c3e547ff884a20fa3f8c30f02291f9609c82028fc7124c2488d368fc312542488a008f8f14442d747bf95f6109457647b78926124457847afa10a0dfc289829a8f3312542488e288f2b385c0488ae08ef70c94a444771826a04dc0dd47518ea2290a0dac13503691d467b78a4e8e9f136c27485ae8e5b2a4c2d18a9e8e5734643f58a948e3f0c949b2471b8f3e112a369cdc70b4638c20dac13703691b163798f6e8d73143c1bf4099869e196c04c46b58e1604721fac3f50d721ad40cb81a320fd1ae61fa81a5033641fa35ad083033a46aa1fac6b507ea064c0cf907e8d6b470c8d78199210d1a4628d85488ce3479c33890a30336426a338c19d0332481a324c4311c911886218842b1a51187e19b93608bef125424984911cf117ce25584588b93448c2d0d3710b450bbe1aa82ee8b0b02542bb906b1edd08b604a85770459052e23e814b008d135607c92d92245133e12e81b68917) (ReplayFast.packedGroup 6 0x6341f78e670d4e397a1f7c051091211ec33b86a10aea15cc65b8e4b03e20fb20c6c0510cea19dc7328e630d463972020c051000219ec33a806d0a22169c79783bb006a0634020837a831b01447fa818d1f090106028877325ee01020d6c1ad07de404c278904500d63f7a278c4f70a4e01442f785450f9e4bdc3da8f8a898f19ec33b8229214d0fbe29380510cf619dc06985d5041a14e41f787cf098e3eb427b85450bde3eec0358fa4898f149c028829f0a8a4cc42f78401833a039e0738efc853f13dc279829e87df014497b87b507de13dc7bf43ef80a24bdc3da85dd1eee016435f83ef1dd506b60d685e900a219dc3478e64872f3fe40d28efc835b057434780510cee3f5c03590390bca399203ac19900e905761cb815d0002142c108805106060be433b81ad0d3608cca228c2d185216dc5f641ad8002142c028867b0cf204d40d684010a665112200c50b00a219ec33c82f105f219d433b813509de26e44dd835f0d4a25ea1cbc0010a1608440ae8fde835b22dc0bcc55109dd0576305815d087d039e0358ee680a300040bc83970a16039c84286651e7e06b4200821100a213c4780851d1dfa131c3338f028a3b19ec33a86050b4d131e34784c689e3039c84281ad072e05e420080510002142c10886651e7e19ec33a839f20261a3c27890150a3a169c80884c78bca131a28ec5e10c0a131c80844f18cce0e5a263c6750cee19fc2a88ece880310041d1839f2011100677a839b1ddd01460739085035a0e5c02884c71dcd06b6073908502f20e5c000850b0cca3cfc33d86790cea19dc09a8ef1200a0ea480c821120461a3c200853309de199c0d68a3f204a19fc810440181ce42140bc83970002142c3328f3f1de240141d490190422408c34786771e623f3c035860b20423fac2f2819918bd084629693a282bb1324000848908f601ac75883ec81cf0e5c0bc919b0002142c33286671e7e19ec244867905e211ec17f813505320734108801108020fb4277869b02ba14647988fcf098e3b6c76e8f0301ce193a264c001091211ec1f3806d07c9131e1cf8fca88030004244847b08023dac1f3860507d91006181848905e211ec2ce83eb0c16081a1cbc39702f2466c77f439782f2466c112c2251de20e7477741ad8c0a15720bcc1ad02f205441b680010cf61224182848308f604d41cb900d0a2e1e1416a82b91f6e410413a86991fe90e5e0bc83ad059606940ce8397026a145c16a8faa8597466c80482cb072f4b3c7d642cb82ca1484025817720260b2c3e785dd0fb20a840158f7f0566405a165c553053f40440358fca835b1b340bcc1ad075604d40bc82d51dc619e433d836d09de14dc780848308f6122418282b91e0a000417c82ff1dba0b2c159829f072b066c775429f8cee1a3c6084179835a0e9c1d58ef5008b145428884d309ee0d8c17c82ff053e4e54022805f1dba3b8c77e8f031db214840bb8f010abe08540bc8f05058200aa0bcc12f0c320acc268872702f106b60a880c31df1054609a850b02a105de33d86770a6e05dc30185d481873fd417c82ff1f0a4b3c7db82c1055200ac82080c3033219d40008c0f0d3209d460593970c5e40fa015c6790cee14a2000c001259e00aa024c04907b100ae0158001035a3f3a1c9c02f26890e062888fda85ab19ec33c836d13790aee4d484ee8057000401581ad1dcd0a763e8877509fe3b6a11ec7cf25ee1ed476e41afa08201063da8f84805700040d681af1fae00040d681910cf619e428f83a500560dac28b930900824d5c26285e1047a19ec33a8fdb0d7a3f4a11ec5eb1fbd0106000802b1e5a14f41d281ad0f9e4bdc7f387b51ef500ae01584f7005e06443e6402b874a01340c880410f061b84038802b1ecd01060209015074a3dfc3da8663202d010600081ad1f9606441d2804d008247520f4c39d09fd06ce94c8ee482ef19ec18182f90cee14dc89682310bbd01ce2fe807282a319ec33c836d0575035e01e81f1264101ae3048072804f4d3c03a400183220e540d980271dd63eac7fa804b0a4201ac80080d700023fa492780418fae0b241ec40019dd606cc7fa80d70096064433d8489060a120c23d813506d6145c79682b90a6a3fac7fe80410f9e1f5c97b82c924be0fdc0008ff127123c7a020cf2d0a6a3ff4241813506d611ec33d8489060a145c15c8feb00823bac0d98ff501ae06440a886631ffd054629084f5072e15247f885e311d63fe206bc3ab074a3fa47f5853b1e5901ae0138eeb1f56012c7be839503663fd40c893510e4a0b2406b83ab00d5035e9938f6480d7466c7f44029878a0dea013c3950366064433d8679026a05dc3218381004e3edc02580750e4a0b24035900d005e01c477f836d0d3209d406180d702a200a427740d782c6134c1c840c380120e4a035c19103663edc03a87250592190c7968029098e3d72014c1b31f6e012c0c88677049607c411e8f2f005201ac06b8f51080246e2013c39502ee0e0417f82f90582009c061807303d23eec27985e30a9e0eac8cd8fac83d3030c039851d0702064402580750e4a177416487cf0aa61a6413a81e907b240420f4c07303223d740f88f3300020eb421e902e818714741c081910bc2092c0f484c50a8e0eb41d584c909e6030c15580750e461eb4347864c81873ecc7d680c31f7507a63e787d50fae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3edc27d8051000219dc7a8928f239a46dc3be8f2f0eea00a20acc0530082132402885f51c8d03660d7867b06060be433b85d501a614e4118405380e600e402084c900a200042f0805301b201b40c68f2f02b23c240d7c0010fda3e9401a819d1dcd036602985e100e600e401a80410992014433d86770c2e07cc06c8159035e035c789819d1da906be7a0819d1db1056627b851f09e2039a06cc0010cea40e4797803d03e246dc99085151ea240fc1fc867f1cdd014e2f0807300720104028867b0cee014c0ac861701b240e47a884fb005208ac3b992f70bbe14d40d740d98072014406c41f3845214e42ef41598072178402084c900a206347eb80d98a3e13dc7f0405380a60fe406c879680e70104264807302b241140c68fde82b301cc0208039006a132402883bf1e02056472083f91eae3f7c89c8fbd03323ff20accf01207a06947fe40738082132401c815907ee07cc028807304420df481c42218cf619d42d841f383e600e4000806d008213240c68221047b0f0478c422187ee010426480511c8107ce02084c900720564306415d8782270a0acc3f700a219ec33c81350a1605644d684ee82b3142c1fb8051000219ec33a85510b4e01cc7ed91b71e660f047204073877e179c736403980821324028867b0cf219d433b813520120574806850b007240442d385f920260fdc4d684ef0a5e056480b403982ba403402090090cf619dc01c85e10bce369480940398082402401c901307ee01ca01cc56d02ba4034285804120121324000867b060619e417881350a5a13bc008815f00723c8410383c30c02274a01cc00102ba4034285803880e70574806850b008240242648051000201cc72041ad8786036421b418d8cf619d428881f30b5d057601a81ad1fd105663478e5281cf014c1fc925e806b010401a84c90cf619d407390110a2216bc0f98fca81cf010401a900909920144000867b0cf219d433b81350ada039c806851f09e617c42a487cf116e30ac6108c290afa0f0c5f08f2103e218440ac82212612405c0ae8fac82b3014400086750a2a056411e901482bb4bdc2ee8365025e46b429586470c961f1463085711875039e01a804100a2000409a850b201219ec33c88b709de14b480983f7184501ce1e18f21007346dc7e5403580821324028800100e6063401c8073008201440008667006a40ca01cc07301ce00e402084c900a2000433a815d0a2a0f6428f829f206611246268c310ae649b214fd34525320a7a1ecd02b207e0efc2248c3082bb01cc27d80e700720104264836500a2000433d86790cea19dc09a815d07b240ac1df8c39117a22e461d837b186e15bc27787730bce14642ee903d0f8a4c2429a8fb7208219148d643d982ba01cc02084c900020f641df85f1186d0f6603984fb0082014400081e9236e3ca401487750fa23bb20f4c0411fa505762f080730ada039c01c8041099201440008617236e0574815818d877e30820aec4fb0a3e15243e88775268a00a479440738082132433d867500e640bc28885af03e63f4a039c0e7008213240288001031a01cc0ae81e9089230920aec001078230c4224815d207d01ce02084c9031a039c000851f07b20f047da8c310bd611247f1905100e641221ecc0e7008213240c6851f00a200040f48449186249b42168a6c831b000428a866707b23ee427a818d1e6513d6000867b0cea01b42d781f31e310f6633d8675207216bc0f98fd6853f147c2f8925683d30004824806d1e6d06368db8fda806b19d433f8c2a805300d4014415d9ffe000445e867b0cf20be417f81350a1613bc299852f05863efc82a82ab1811039e02084c91ed2039c000815d0cce3db47dc8f0d236e3d820aec05100020bc433a82ff1ee60a6411e40e780020bc433a82ff0a2214549e48f711ee60efc6188c390c5e2ffa026d3390319010602880010cea19dc0208c2b0a3a30b2020c29f009a01040ae80e71fd213d428f80512a2601ac7fc85ef0a8a1f443ba81e91ec9039e27a851f00a2000433a8677034a066ca898ee301ce3c1433f85ef1cce398c72f85450c061aac3e78f011c0e4bdc8e082472a1e3b6214fc04d02ba0a7c806438fa54e130a14fc0511fea189c17882ff053236147b6404d809a057481f80410cc64102062c06b1fad013614f804100a219ac2a087d10f9e1f5c3ba92f7059201347ff90150a523c0c28f802f26f201241c780c506f6110425983af09321b7a026c04100a2153c1ec8f671dde01349934221a5ee177433d86790cee22dc61684ef0a7a14d47d6901322f6170c11043d98cc60f6478245418a3e01442a0854f0a950f6602683d88a9f01042a786632001153e0d286631e0915060288fff0a9614a60d28f028a4f3bec28f84f18f021f5c2a2423d985630943178bfc831b13c460f404182ba0634020823d1fae014400086770c06019481e423d82ba544c301903d02ba1a3c7fa864305f219dc17f8f85058a115c1568df0831b063402085e10a4e014427b8529047a15143e792f70f6a3df211ec5e10a4e01440d2823d0a8914a602880010cee30b402880010cea30ac28ec6a3184d13c660d86a318390636020815d031a1a3c80986031f9506368068fe9035a0144000818c835b0694777418d8cee30b2020c15d035a4034020818d1fad0fbe0cc8ff4831b40e402886750cee) (ReplayFast.packedGroup 6 0xfbc0374039805605440148027081e132406d80dd1ea2035c7974001806a00a4013840f09920144000867b0cee17c427980391f5a06747ec80490f9e08342ee804107863c848db80d709a63d247c385df20250106013840f099201440008c208073009c01a85f1005201441c987750fa23f6401c81a51f5500e60288029006a009c2f883930eea1f442624035805605441b68029004e103c26480510cf619e409a80350072404481c802f07823ccc02090450a6e13bc28a904900a63eec0ce804b1fb6035c7aa80db0089014e01c802b00824114000805f0fe63f6a022c06f0db61dd427f8f70808300e40158041259e3eea020c039004e00d480883c11e6600ac0a89039005200bc20784c900a206743758f5501ae3f6a01cc035004e103c264800100da063411e8027081e132401c4035804e103c2648035202200e60c68fca806b00ac0a88027081e132401c8029005e00ac013840f0992014427b92f10ef21dd437087d1006a010411080450bc21a42020c035008200a201ac029004e103c2648035034a06347fc40358056054401481351fae3f6c0ce851105aa3e92015c027081e132401a802b204206347e7402b806a4014015901d004e103c01484c900a200041df8c21034a3faa015c029006a40140178027081e132402881350a16014c81084fb077e0dec3bb87dd0056075c0358065204501ae2f39386805700d4802802700a640841df8029005e014427d837b0ee6177428580010cf619e409a9391002213bc2978533204e3ec403a8fea805300d4015802880cb19ec33c852d0575014e01a8151200a142c013840f09920144000867b0cf219dc09a806d01a63c8c81183c1135213bc297871d204d00a601a8ef1004e103c26480291dfa0634773404586da009c20784c90cf619e409a8511031a13bc29b8fde807340e40c68fd6805300a42b6836d004e103c2648051000219ec33c81351df23c0477785f10a6e0efc27785151e0600e414e934080733be42908ee300be1fcca898617186d00a601380510002179c77c8eef0a363b9c01c8ed51f6a1ff43bb879b00523b641ca8ee3044e3f52014c5e7005100e60138eef077e103c264805101ae3b641fd8e4080530fec0d64027806a00a40138ef90057054477840278052009c01a8039203a142c015803500a2000409a867b0cf219dc3328211204e408c34785e5137605e473240398052054406140298052009c02280351de200e478040458052009c0228053006a3fac0d2902300ca180c7e7406580a2000461440538bde00aa024c19d009605d2022c029004e00ac27980390a86014400082f905fe3ff40d28045259e0b047c58fbd180e0ab410940458a7e14ec7de872120a500a6013802b09e6150c02885e30a3600a47e58ee72a2615243eb82c900923dea014c02700ca146c01585e300a2000433a8677008a01ac3ba8029034a30ac6168c29059600bc07d857d17c209343528c12805300ac279805100020bc417f8fe90052014c78f406b8a36178c27980510fa215247ec81a5259e3eaa022c02b09e6014402287d10a890116777802b09e60144000877500523b5402291b680cb00ac01a90051f9e3bc428d85e309e6014400082f105fe3fac0d292570fa21dd40148f2300a707c48bb9332805700d4015902100d63f3a015c1510056031481c402b805600e696781768057014400082f905fe00e4035904500a6019403b8e850055019633b806480a701ac1cb4039826a00e4029838105a9014e2008fa4808301247c4403986da0144000867b09120c14241847b0cee04d47ef8fdb0a220ae40328fe6804f13240138073205d009e01c9009006a40640a8902b09ee014401390310dd21f443ba802901ce3ca2013cff1006a40640a8902b0072402427b80510cf619dc29b8079004e17842eb8fd303e208a47948fb3036600a2013c035203205448158ff100f2009c819900900a213143e8877509fe3da2013c03520320544815836d201219ec2448679060a120c23d81350a2a0b5415c84ef0a3214dc81885e3206a3ecc27b8ff10336009c77a4039a01200d480c8151205613dc2648051000219d409a80391e52010481783c500521dd43e880532066145406c82d518722f8c7d985751fb23bd2029d009078a3fc433f867500f230e2020c67b0cea1f1a01cc001007a057c99982f105fe4f2201ac041006a014c01c902b01b33fc403cc1a51de900e60298041099200e4039c18d1fa500e628580530072010402880010cf619e409a902f00e640c4291855f00f213bc2978533206a3ecc06c8f29275e039e0f88fd281b304bc27d836500521dcc3e286190cce40ca03cc053008240bc03990310abe00e427d850b09920144000867700224e440eb80d9236e3ca41e2802913b6270c3bb85b500f1036602981e880e7014c02080730c023f4a039c67b0a5a19dc2ea40538072010426480510cf619e433b813500e6014c285852d09de034c2ea80d9077e26a206cc6011fb5034e33d86750bf2169a029c0d30072014c1e0800101b201b478c40d981a600e402983bf1fb5034e039803900a60efc1e080d30bc2010426480510002063481c8f33236e035c28a8f550a4e039a069c0410992000433b822120723ccc06c928f236d014e03980390082132402981591fae088481c8677035e08ac06941af898e)) (q (ReplayFast.packedGroup 6 0x15c50789e310a6107c25681ad091e04a4261898d0f760c3c35887cb0de61fac50988f30df6271a01ac057087a0db400c836b003e033401a8a0f13c6214c44789b1083e02dc1cb4035871a007c00c80cd072a015c21e8677006a0f044f5884713be10d424884c30f721eec93186f30b464b04891941b12ca246c4a288ed27de12143f743c180ae0db41e0885f136a063405b838722e50f06356841f00ae0f044d7883f1372124422080b709863d343e587b911c61d7437d83af13510f0627084d906da0e1c8b980b7017e20e443283c1105100d61c6801f0032033402b843d09c213641b688811132206c01a888911060e1c8b986ad0172227c43b83c186464a842ae837a871b007c00c80cd00ae0e341e086b311310f0602b843d07821acc4f543c187821acc42f43c186da02dc21091730d660e1c4da438d8d66283a02bc3c11f92015a1bdc36d06d648c4029923e86031e343de42c9870e101211ec353047906b608482c88187498c2d14079872644da02bc37b09c2136400c8011003e06b403c83c1019a0c0402b888910de0e341fe818b10ee02e406181610dcd0e36126824710e621dc0a3c0b91001015e1ca801f0032033427084d90022015c126824702be062c0a388c1115a0fec4544147848e09340a380b70802038c1c686ef067a1bcca0d88d6880310048a7860b07e910060ca819d00c6182c8a24147923602d419e838d00d226b202bc01f003203341fe80571236230405a81472add015e00c801f019a02dc02b43fd869208f4176956e828f138400c818b09b20044190815f0dcd015e26c80112ade0c840af836d06d6456c8ae913f22b244bc89990672ab2015c0a3430187820e5400f8019019a01e40d6837b0cee138426c8011130a22cc44080b707fa24541a985cf080208dc11a8301270a5562200c8b309b20044120815f12f601a4836860b04d10ff605b833d071a01a44bd4079835a006400f8079049e09141258985019e245447083fb0ede22021fdd13707df1c341dac6f3283501e60d6837b0032007c03c8985095a0f0444080cd076a0f6693187b907ab125c26143c18032007c25f83551de600b21dad1372a7624544af85cf282d0e5e8b8906d073e45ca1cac4ad096222221bec0b9093d06b61bd8839035a219419180e9035a219400f80111a52027c4218323069219dc40f814b06fa0e06191956e86fb207c42384e709c213641b680190022007c126824702be209406788290316075404a830706fa059c41a8267105a04fc03190fb21b2180c201910086fb441c86d91090806180c88541ad90a60df440f883f092a211c2568387070204a43a381ad07271c2c2614381909a19f426c836d002213ac190831f02c620944168641027e18bc8e7437d849e01e62ad8079037d0dee1bd8847083220fa1bdc421086226b21b0c985084220e217fc2ff13860c16210884285ff10ac3ff42d58d4e24d2087c33d021d0b2e9318a18859319dca81429d8652166c341421186524b8a0b9c33106b1056637d8172821b12940ac4041808204344fe8a0b0882189c108829d03d3448c3d1844e821b27f40f4831504220a7408986f30ece1c0c3d086ff0f4a200c384810d13260b2440a836105960b4c16688c912e226cc2ad86691416190c32b8441145a113c226866f096a1a4c315863104f60dd423984590a461d5c2b1807d07fa0ed2165c10d06b2264a109c213118642c2164c331066a0ccc4928a2d1de6225215dc1c3057302fca1c429f882a4f6a14ec49d13f908ae9b891228443166c9fd410d83d2043414e8a25045624941108951062a0844127824d1a52232442c88fb139a0f5404784a127c9043614e8a25064608ac492822112a20c54108810d03d2166c9fd848f053e044a086c29d144a0c8c115892511f6043427584d909c2139ca24835f13ce0d1c76b8894821b08ac49281c3053a2894191822112a20c54694956f06be2734516832d06863dbc337810d12e10a7e37f92632ade0d7c5168347112a0a4442c429d93ce08ac492821103561bfc93191370252225211ec5cf046d08ae1a2822b042221641af832111f6564c04790e88457091c0f442278b363fca110c2750081084e4a583a50756489a108c9fd01f201020f9c9a9012a238a0f8c865084227c20f4c00310b106ce24f92ad0dfd06be21087ca835b206c42391371051063642f842113d505e61a7953082ef1a9c42f41758e123b4a0acc36f06d650320a8c899016a24a207dc0fb13a615f448040fb8ae615d447440e78d46267a06cc1db01b1036e4bf8375131103661e288e881af256407c82d880df01bc4cc86ab147101be359806e81a7198494d40c588ea4b9a061c31f2add01e626c801104da55bc18f816280eb139c27084d909d601cca249555144901ce03986a70d4628ca039ca390d5a28fa037c6a7134901b6191806b894a1a12032c09113b5017e127835e80a70eacaa9405184824e4a025c31f0e8d012605b92da808b1c0c3d0844c808321640188950807300e44e1842913d500e6209841f13a500d640d8421111100be26984dd0b5500ae47a883a805300c45384027988610845394001a33600ac96780011f96009c01a8051005200ac0a880011fae17c41c987750fa23f647d24001806a00ac0a88029004e0144000900d1f6e00bc27d83bf00960dec3bc86e10072) (q (ReplayFast.packedGroup 6 0x19d40a58306806b0044103820301024b5a019c5ad0a1e0f9a011c13f03c10066008809901810046020803500820064008401f825a140c01d93d480331aac02081f3092e0044435830f00321eec37987eb003e276a00cc86b09e2130a008c011003210044d2401980321a34020801f802201bc0ac80e6803300444c4849d0d1a010403780e70a3212bc26187bb0de6448c27593e9127d004606d80330032004402b886a80230104019801102ed0066008801f00320334019884701b6008c1e8851d0082063442f88290b7245d4224843a80af12fc97340338252008c02b8041006a004403a8041002206340088041006a00cc44c833d07f605441ec811e806701041fd80330d4e2292019c041086a0044011833d016a047c38886f101c200cc35386fb00c901d616a892880af036c00c801f01aa0f42008c0571a52008c2cd80db0b8a093419084d900224fa42ad8161263d015e02080570046093419084e109b20064008928500ea02941af92bf05e60be427a84f30ce210c4333829902c2393430284f680eb008c190928501b613841a281cb25424f32039c24f2509010e19180c5255500ce01a8072804704a4019840f0082008c26380410066103c09480230086125c01a86a7121a22943e580b713e9010e01a817710d5008e01181ff0065008e020803500221364050815f0066008c00c801f00ea035c02182470c16082c1fa84f481af00cc2078129008200d403a801109b202840af80db09c200649b98ee109ea1f840f983f50986199c3dc87bb0536498c37980d70781010e019812901b20d0c94282eb058a0064ac98043008200d403a80db098249f425383db0cca183a050c0330142093c21e41f3895e12ac50a40a18142138400c81f306920d0c95f823905f3164403a4239806610f40ffc159087107ce2ac8041006a1364008835f063e058c9ee807481f719bc1a093ba81ab04a406640a1868a090c06d8019003e4a841768129286501861a4929a8067018401989b500821a9c01a89ba806700cc0308041006a02842528072814300cc03080a109ce13641b7836b07ca16a4191891681430dec0208419085e27aa030c03306d6004400f809d07d2018402080571a520284052c51b10d50286020843106da0dac1bd8607143901860208057006634a4279403380820bfc07d803306da49041b5923921920e7c0ff40338066139c26c85ab0ab600cc27384d90b5601842d78011003e029419184e10032057c03185ed26e60d7c182834701aa53fc513881e8067139c26c80230032004400f85210b560be4127824700660284105806306f622dc0f982388a4303ec1b6836b248248e4924839d03ff26a44718011003e0284895883e81f7036c2b680fb0c1a0dec29040fb8ada036c0ff86130ada03ea0ffc56d03fe03ee11280fa83ff15b40ff82258cce38d20ffc01109b2093c0af80630032008c00f82470416010402b822503fe13cc0348e788a43238c4d4857713690c1612380db09ce13643098747064616ba17cc0db0c29089642188650afa209206cc6750cee036411282f900e908961b586750cee01041b6822509e50be617882f90c160d7a0aec19703463b8a06cc47b06d60dbc06c959307cd036606d836d0cea010427384d900220dac00f85af014203648109045202240bc79983f702b90366008801f0142000433a836b0a420c14031900901b23ca2182c413060914864f889c30afa23b21fec30307f90eb61d083ad2169147628e8829016e21da28ec0bf0172206a27bca2700c5036e06d8040886f0bc41af4239a212065c89441ff917a233c2be88a8821b08e43ae40db8a3a1aac08684f70a3a14840ff8437003e004404f836b12fe024406d9126886f1aac41c41ff8a3a10dc0ff851b8d46219221bc43709fe146a0ffc1290a3a04342d986a3095e27544f8889f068202dc0ff931281b7036c4bd4521821a0bfa28cc519085625fa28ec43700ae04344ed886b0022007c04f80910a39147e17a835e8a3b0dac27b843700ae04344ed842b224e28141ba89ba8a3710dc02b84e709c2177a28cc8390d5621aa27fc3230e8d13ee09f90f689ef043421c44f591a61a8c467410d886e015c1b6836b021a17fc3018159005613ca0f8c3210e8d043627a843700ae04340f884f309ee233c1b68a1310ca0dec0348665217e432c22b907c89ef10dc02b810d09e607c41b586a3092a285425584c306f61eec2fc86f30ed113d621b8057021a07c42ad837b09e5035e35180d7140913ce4dc86a3137507c621b840f021a13cc35181f089e710dc02b84f281cf039c51f86b11349039e35580e689e721ac278c42113e913ae4708f6f12fd132625684c281f703ec51989070aee2752263c9eb10be2264480849f816e20021e0c89f07822192241c4b1098511be3b7812a88931bec3568864886f44c4200c03500810ff60008202844b089477f422d863208b21fdc4af096222921e0ca13258224ba1cad283023d0e362bb8fd082a3054442f4361863e0d7a0eac1d508dd06360c6841f086a211a0d6ce49224500e60809366806b015c21e8035035a123c3b780a9071a12ac1ca8129078200e41b084a50d6207c21e0c4c30f761bcc1bd883f12f60c3c35887cb0fd626e447186fb13510dee1b6836b06f6431c1ce8397874a42da1cac66527490e3601a876f0152) (ReplayFast.packedGroup 6 0x108421889aa899308c4264838b002e007435589090ede033c77986b311f91326118838b10021aac054846f0ede27ca237d41b0de61eec24b84c8846308c44c788df092e506c37987bb08de13244c0446f931e10844c0438b825608c601086750646149c2b8835b0b6234a4945814b0462090c43688a71196125c21a87cb016e22fa118c0210ae234a41298323094a1a143338770804319d427484db04620084191852706b64a2c23e93fb0b561824123838b1e49008609585190566152c19380210b4a15fc07080a908dd15fe2158431134d14662c180210462160428c824509ef13dc4d086a7132914662ca842b0b5e146448988010172260228cc137027615fc355895529aa3b4428c4583804208c412c825102563bcc2d7854b0b0616562d3897c8b0709441a88259026e04e4249842b0b2a160c301823b01521f2a2c1c137026a417c2c18062804308c400780170042007401888f72922253404985b1131e04dc09d812b0baa23142ee94d5059a3b444b645dd82760cbc198896d29ae24822eacf6f0e0a1ccc189813f05a6077417094d48b6304e409d832306b60bfc127803b118916be46f86ab1211169e35589d68b4b152c37786f30b4e16944a6941b11b1169e4e488e5092e2e6a2d2c6ef0de614ba1eec4b107b914be18a87ea8a070d6c0a5928a87af140c49d82d1126d08c60da80cb026e04e409a854b025643a487b83d7118a22c445388bb0856200405485a505d20c9c11888af11560a0429745a58566165646288b10d5623422c0c13b026a4e0a2bfc335066224c22b9c13f21f115c609c8135064608040654527821219d4293456f810e157a2b1c42b086a273a2afc3830abb02d494145538e7a086a119c3530465153e09b813b1da1152e047809111c913f627e904c8a9311040f441d98eca1d9c3ab86f303b22e6a2a2c13702760d3c16142b382120aca2a1c6ab10cd150625286728a5f0cc4a6a42338b9e08ca294c6a3133513de35986ab14690c1635886ab14750ace33b835525150aae21084c8852b1ab44ca40d381a60a54155918e852b0acc18291e281a7483c18291948197032c06982e9027604d414a44378d462482065c0d3068e032c1a2887510e221e40e18313068621f4196825d06922284337881711221c1ca0d40cb81a60d141a183490196255448489791262079c0da88d083cf04dc09a8167027e46a2065c4f701a60d1400b801d068e032c1a1800f013a14a40f388dd086e20c2294c00f003a027446c882b086f02d4a9b41e78cde034c196825d03ce1c341488821086e21220f3c0d3065a06dc0f344f781a60d1400e800f11aa243c413891d013a023c07c90e88243170c05f8120886f0974189866f03861d5c37f912283cf034c1a28349068e242446c887111aa23bc89186ff24c60a4441041b991a21a8c46240d3886e034a06ec90311ee1ab447e40d3827204ec06983230a51034e0dc81b5026e003c09a801d03ce229c48188f71eb2027441083d70cfe1a8c35680dd0a5e242447e85ff01a5079e0da800f003a079c27b809d07ad13de09b813503b613da1ebc137026a440c82e819521ed079e46688c509462074a0c86ff24c604a443684b11432079c45541b98fee4a2c0dc83d68a5f46f48f5819521510f5e18f83d7105604d409b8821027e13de84091b5033246a21ebc81d10c215fc2ad88550d5a216a0dcc7f7251613a427184db002e14bc2d4874f09ee18141eb8399026e04d40dc8f59005622d227bc00f003a027418f8137026a06d406e90f7220644340c988af119a0a0c2c040dd836a04dc09a84f509ee037429fd09b2102064c846452f801e007404e8137026a445c8dd91e92412064c0da84f48a5704e409d83210a531fdc1834527868e0c8c94544558642003c09c8135003a093422a87e48a4702dca6e45218c960aba28ec25d00f5146e007801d013a1bec6e4451993420b344bc4503859e0b4c4ad42278482089a27ac08f114d0af616682bc89e7161c27992c908ea120495582ed0ad513ce17482f5255611e42b544f182c21b1a277c2cd0b49105620a935489d70c2c169835889cf10bc574841f15c910be218842f08322c0a270c4350842333226cc43508422efa263ca510826293a260c03115cd129e11b958503e5027e0098009013d1126336849b0eb510f66e286b11be506ce0d987ea881712cc20e8401870e102a1ffc1d318b10fee98984212a090f9632a85d319c90f6637a80e280eb01d434343d18eaa0b5a1e0c0d121b900fe01f80fe870712c450c437b811e4554a0d436f8882130c9b1844e86db301489b41e9893a03e40f4436ba7da086a182c2ad055247b2155d1950556462217fc00310a90be6342847508fa1a1c945815c85ab0ca413884232556163c03740758a6a4aac2b28074857f159429b806e8473037c9298114845f1104255845a841712c435a84c28023004438f41ff80220ffa060c011018107ce008945083c300449a5418d802251520bbc0110f51058600892fe82bf00449e0415d80220afa0acc01107050546008871881cf00449e840db8022410a06cc0111fc9035e008904681ab004481640c580221bf2052c0112841028600885948133004431b408180224c5a03ac011233901be00884ee80cb0004032815d1f2d019600081a103363e4202bc1b70ecd010611785de8077)))) (q (q (ReplayFast.packedGroup 6 0x40422d87ab0e2a168a13ec31f26150966193863b2679095612a80b9016a2efa12acd49016e2da2124c4ad0eca1db4956876325961022119c0dd024d08c657c8413160908560188b1c83ff192474341fb8122157450c41f384ce4e6a0f3c1cb048203349d3928083730d9c1b4875a836b31dc3558c66836312bc2588bca82ef070c3a0416189421f2a0aec59b0c2501d61a48323094a01d209dc4c11b11001600285ea80eb001403a4139800a13c209bc005057d04d600282d4806b001401a4019800a0062073c00503fd030600280c081bb00140f940db800a05da06cc00502c1035e002815c81ab001407340d3800a036a066c00501b1031600280d6814b001406a40a1800a031204ec0050149026600280a080df001404c402180de001604e80d30a060014069802110b50276069809d0a36033204ec09d01a5032e2e182ba813b008441b4005800a034c28c80cb013a04ec06e88df11ee1aac48483fd28860f5c30840dd813a001406985190196008409d883710aa1aac433823307fa510c413883103ce20aa069c0d3000a032c190809d0fca15b4023857108aa0372069c0d3013a04d409b80051eb1034e00281370cca0b1c069895b12ea1ac44b6409d800a06d404e802110390276295800501960c843fb857108aa0272066c005027204d48a180ca80cb504c03291fb032a4332032c1a3032e425a01dc30b0ac5007609f9576802f0b4ca6a400f812a50547b74005800a003c01d8139026e173c1a9823b002e007477980cc80770014007803b048e0192007c03b05fe06e417f803b036228bc4308435000a0d7411f8903001e0acc4f6849f113506c617f803b001e07ec17f86ad000a04dc09a899506ba090c2b881b1119507ee35882fe813b233446886a11195001604e82ff013a001401d800e800b001404e803b05fe06e60dc86b1052906e64cd86b3145d001604e8005007604dc09a835d049215c417f81b1119a1ab446540dd801e0bfa067d52702550276002824d013a005c00e942f02550276002824d0076019618286ca801f033c51d86a7145d001601d825506ba121c21b835b04b213a4271800f003a027403285d7000a4a2c06e8903147628bc04785b71e690376032848704b2000c067c6ad019d001601d84db09d201942d4800f003a0274243825909c613b4084800503f6150c06e80030aea033e3518a3480cb09541ae835b026e04d412781b90462095412781b9001e007404e835b06ba11ec01d8487086e096427484e3026e005c24480cf0bbe0194303860b07d6152c789827d03263c7a0dcc487007606e4466406580ca149c7db82151ea111ee23d847d251510de49584371261121e12a835d04b213a427184db001e13b400e8571056602740fd84f5090e13da27ac25506ba15c424292e709da136c27484e3056607ec007801d013a096409b81350b0221c405a8f3d1e763d1c783819309ea093c2ec4581811e13de27b8f068a8724ac481889b011e02d4783425584aa094409b81350ab606ea12cc03b10c2150c12c88368a87209c41081c3007621841ad835d0a86219c2b882b3090a205c96485b3057221122a1c6a310a914ae46688b10d622312293c5d51ffa064c7de42598d62215201dc03b06b6008442a883702560d542a1403b8042096442d803b06ba20dc281c0210a5500ee2c08675251600ec010882b109203e47b1403b8042096442d803b0a0620dc12185270492209c40b88211dae2112281c02106ae140a12cc03b048a093c0108837061e0964281c581106e04dc09d882b059a53044184259804220dc41383310cea0d643b2876724c61bcc4229137102e042494583271056448c424423183624a2a01dc021103a0964118867500763f34095825706a24a2a118c6750a0500ee12c8021103a04e409d823106b600ea118c2590cea3f34945823102550966010835d065220dc128825910aa04ac779854284630d44128851b046114a61a881f4860b0c1429489a08c2304dc09a83b08c0b1fac74645f18d562c922f5c32303fd179e252868a8bcb18542b286168bc7194c13782c4889f127407c844e8bbb090494443a7866e51da0a3c421028d014e1d380528a8b00049c543fd8cae151217bc5f905ed063617a818c85e30bc41fe45d580023e822d8c0011f2d09f60008f1082df0c6413e412f825e05ba08dc337023516be19b948681b70d2c06d40c78a0a031a13bc2db04ed16ae25994968b4f0c6c8144303812654020c6c3030319169662586a7189d1656137862480eb01d49734583816e30f22bfc4950922313228cc3290a3115c609c813b0cee0d2418341f58cea07d22b1c33303ee168a2a7c62709dd14ae35988548a33166c3f24233826e04e411942278652089a27cc2cd29a913de27b80b9016e21d227bc919016a2212118c139026a0ca42cd8208804319d4007801700420ca4118928b02123f3429584550b62092411f86fb029613e42b188bb10da1326048855e846308c41ad851b0ae10e2e210949484630e2c0108329027204d4118859b0a3608221c5c02106520acc1c5834902550e2e01086fb06520acc33a800f002e4a2c095845502961fdc95e82ff117621b411f85630122157c27c4021801e007404e8020846313dc001402184620e2c01084a5099200c417f8599088a189c4a689f909de153c4b644c98992) (q (ReplayFast.packedGroup 6 0xf1c215885c82a304746948105092e0d9c1b484af0cde1d743ce94270f760d8c261844b0c4e0a740a888e7283221020a8c1051ede10ac411411d806604740828497134619bc25786a3133a262c4c3815107ae192c4ae4151820a125c1b383690eba1e7437f83632246112c49e862703e500ce08280330d5a04741c7834902a228441e780a1a7b237fc31d944708ea0284288829a82a3047401981050d5a04140a88429083e27bc4e089dd094a0c149ec894282a30e3c1b281b9020a125c15984c30c861ee40308ecb255a16cc23f847509e2127c4f78963090e4fec2348151058d0e3e095836583724e94321812913160acc26081048567041424b836906ca0e3c2f941b983720412019c105006606e625584ad13c100ce08e803307860a840dc84610cda0fac159889d081a222c182887a87d70fac508870d081a1bcc271449f93c20acc4434461820a125c1b3836908e61c543ae87b907d6168c4438819080b108426143eb911a2784a9d885083731a34082849706ca0d9c9d280a71de6036c32a85b30f82199402e83eb03721e4423089e1080a10844284461820a125c9d2864307ad0fae1b184cd09960d9433686b710221f4c801901b0a2e151c7d781971f3101761cc805d0edd0f0e019811d132e28341e1864307d604a444b43eb820a12ac1b4836508c10f0e0828a0d095600cc9d282b3112d00ce08e8105092e0da41b383eb0cda19f418e849f0cae4fbca939335266e120425485b30eba11cc0dc86ff0e2a1e4408a80870786265c44b89e9226e13dc2098927081e27440778ffb00664a521e1d3ef0952120423f8657266e4cd41a785cb0b8e041424b831d06ce0da4336875d0dfe04543fc87b90f3a12dc31386810786178c01044e393ee448c4a443c38ada189c0438105092e0d8c1b4851307da130c22583c3138912de33485550b2a008224fc11d07d625a44b18105092e0d9c1b4866d09561d743dc84c3084220ca1f5c3eb12ee25cc2068967060a24e21f5c36506ce195c9f79527266a4cdc25485b307d6127c51889ef0f9224b489b80bf0a35127e32b933706d20964244899712a611a431381e913fd122632b93ef08fe121c99b93350b96171c04e84270041121e1378f1487d721fc44e889727f617f42f6411d820a1ac424b811d09c62844255848712ee0acc44e83eb014d121e0828497266a0fae4f785b3136e1064274411d820a1acc355836906ca047450689ff146e12ac182895327b237fc12c84a512e627441598897274a029c32185650be6035c3d384230de63dbc47f411d820a1aac16a811d081a04141e784ab07d60c1446d8211084611d406d93ef10f60acc49c43eb820a12ac4788211084611d406d93ef11160acc4b343cf93ee0c144a4411d881a0fac1e78949081a0414255811d090e4e943e4887b1222250c15981c31272463415c4487820a125c1b1836906ca190c32886550be602743d384ed0889047608284ab06d20d9423a84a527de250449c8f6f05661bfc08e887a881b19d49ec8dff064e18ec23b84750b26161c17c80d705e6189434b85cb01390f3e4fb83cf128e1bfc9ec8f6f094a27121f5c3eb060a27da1f5c30f020a12ac24b8305079e1bfc3dc81151ede130c04389c5081e4694219859905d20bb47fd858901ae1a1a1e7c10506d20d9493187a50be6190c9d287c91116247c89b89dc860b041489180f90e061e8428c42d586d2280c1e7890b05aa2764252859927b20c1422243cf86d20a749f483058c4e07a44ab42d5820a125c1b18367012a3dbc38287030f1a1e841e785190ada03e46ff8956823b127c9d2410593f60414515866f06d20d9c24e88570062253c89186ff0a061d72082c489020a25bc4fd8a09129e448c2e489e50dfe1034449410585aa288c0828991064627ec1b48259267a0c144a74105820a224c1998a09096e27ec16a8a23090e25bc12c894f13ca448c37f86f324c61d9c1f5811c890f28240828893096e0aca082c2d51446549c9d2896f0ca2195419781051396121c06d809d084637fc47c84f9129d041616a8a232a4e25bc05393a513f6129421993d901ae253c2b2810509dd149e0179376881b12cc1b4836506ce4ab43d2876f08b202a4321930708190f9e2e384f285ab279416a8355097e4b242d9852714110b5644989e507ce264419984a30cda0da41b384bb0eba1d6c16a87650e1a0fae89b892306662824080896f0cae5164a04894f09d6231a1f3c4a30cfa19b41b4836506ce28242958893096e1d743af875b0dfe1b4438689e51966168c89b808712de248c9f78657266a4cdc07787c9090216cc47c84051ede103c4e583e7264a0faa295ca09014e16cc4f28527894619b41b4836506ce12cc3af86d128f21032228c36306d203e4228451ba59a1032230c1010b46468c230451986c60da4248844c8a0712e44f244f786ca0d9c256840489eb12c42a6838289e30d941b3841f080913b6313871a89d30d941b386d70809138e35886ab1479136e43186a310d101d625f80748983107c4c1449f8f4a190c2f944898062215a243c00310ad11ee07c844c87af0da41b283d688b70d8c1b3809109420f2222ac12911450a5625b8294886f18cc06643fd8c8611621ebc1b90ded0c1631381e885ff1bcca3042d586d20d9c239871502390afe199830f054d0ace1b48365052b) (ReplayFast.packedGroup 6 0xb547344237809e04a4351823705aa2f4c671808f09d202dc74e42378e8e0bb41238345009e028c2a7911309ee338c74184e90afa02a488b85fb046d13de16a8438898307c40f944a78962158a0f9c04f0006013c07781290d5a07cc66f808f25f23a6405b84e888b71d64281440589ee140a1b4c4ad1c350a4e7168495035e013c2538293173212c41b485cf09824cd42108dc1072654ea0d7c45b0aba1014336804f035e00c46ac8da7062e04a45e680b50a9633740e1904d0dfe498c08d8a19052237ac25493ef1d81152e190859d049a0d7cab782f51d8213b610384ed052106be027849502521a8c2b7854b18de132c0d78d448a97152c210828b199216061f783828a97160424a854b051515be190859d049a55bc1af8e5b1abe2f4c17a84310ade081a2c0c4b1051510160278d1f1c5a16045cc838324c61ee42588495080a386a2c0c55d009e38b468f8e1b0b02051c65145819a3e02e421084ad06d2549c05380db1b821f042d98555092a05fc60c8167043615c639f8763098505fe125817e8abb15742534563895a2eea2aec129009e000c24a92f90d5a356c74c8bcf070612b41c9454782ce086c2d785b30c860182265c4e31f2513261f78a18894f132c716445b8992151c02781290aba158c6ac8e7d19ba116ca3e84a68ac7153c14584e308c213a22aec04f06420934ab7855d1ab239f45e68ec1019355ac064455d8aba1a8c741455d88561a8c5e98d5f012202d4274454f8122023c65e45478a8e383a2a6c4b10a970e4c1c14547809e38b468f842b012213a405c8e1a8993013c2a38ebd1c5e356c73f842b025213245e74547809e150e35680028a6310d4a85452b8d4e315a28dc417016e136a28cc0491d3500ce19a833317a5007e019801e8a2f00cc36140f7806603da097c033025d140e019878689a300cc26844f780661b2227ac0330d8113c6199833116c913b617f870c83730c840dc40ff893618bc07f44a78386169a178c1231c35026e1a881090b3a0c940e582411fee01449ba82f10136033408584a689d3495465944e3816a02dc6a244dba5064b6a149cef306d1087619887b90f861cdc36a82930439133619881c3203e3caa265c6ad0d6238ba260c6b11c35127e12e861e88d308fcab24461884210ac734445ba09a032465e4455a8f6049c00d827288a310d42158e7e87d730fc09f8d9887af357c67181471d390f3e67186a719bd0f1e126836087874c4c74d438f8856130a1b4c6a30d6238ca1b3ce3106cb1aac76343639d86338424b84350f9602dc74d4305979e1a9c5e9428d9aba33840a38e9a85172d945a68147177507ce3568bce83cb15b4007411d8976079203ac6d506b1013e589811d162e013c58c807503e62b643598b15081a122414e8b091566153c56341f3809e2c641a4811d162e01d419481f322962a7a0f9cb13009e2c6408e8b1700ea2bfc25686fb15e60ca41458b1503ca04a452a41e58b7202fc89b92cd0829077e126835e80eb013c58c811d162e2c4c543831900ea2b643598b15081a12245848ab3158e448c19782cd2629041e2568e4880eb047458b8b13020e2c5403a8a9f15fe0e3457984a527b2077c5594075820e2c540278b19023a2c5c1168af300ea0a3452a4107823a2c5c191804f16322c241a483191a521034244805f15e62acc5638a6f01d73dbc07c825d027e0b3c96c404f96261aac56c8129023a2c5c58986ab15b22c2419186a7162a013c54393e9049a166c14e8ab30bda0d7c313831503e603e456382f50e06097410187450a61013e52a834116261aac56c811d162e1a9c58a8d2915e60c8c3378319012a3dbc37f870524c61ccca0092db009e1d1c54f404f8066013c42781c301761d5c12d80eb03ca2acc12e81070df21b040a181dc83cb0c8c6ff863b0ada0a5c09e81e484f312bc20983af226e02fc2e1924c823b2c4c35186b10d5a2c6456c8b15023a0544543411d96261ac456c812916261a8c58c86b115b21ab458a811d15e6295416a8a9f067a09e216ac3490b9e091c3e4933506be195432882ed01324f342ad919684f3295418e8aff069219b41069137017e070c16a80d10e1a1b8c53786f3049e017c0d5831f156609e48ac42d5a26e02fc0e1871105721cf42d98217266a059c56342b38a6a4ddc6ff428d9dae2bfa0f9d1231611077e191831527f64a843428b090ada29bc31380f9224604fc38287030e661d14a0781de837309349424151849a0a3208ec57d1fa22bfa02ec53b00b904162a8809c806700cc08e815103e628f43368105092e0da41b388690566242c82681b90dfd0ace082849706d20d9c09480ef114613d449941f382a20414019811d06d20d9c351942703e61c3438484db2836241409480ef113a0e0c49641b983721d720a8c11d0066041424b832302a21c1438187090f1a1e840f98a0305660b544ec84a527b21a144ab862708a10b56082842908b621a2159c03302a21c240f982d5146d07ce082849706d20d9c33784af08e5054608e8033020a054450186a713fe34a44e28f6f11e24fa44a3852f1095054608e8033020a125c1b18367224605444ab8dff27b215b425289d91ede242c2cd8a3708520f1c3c587bb020a125c26181b9896211520a8d123020a125c1b1836906ce19bc25786a70eba1e240a889531bfe4f642b684a513a2))) (q (ReplayFast.packedGroup 6 0x298a04bc171012e0a74019824d0b361bec19193e906be0bd42c5928082c30c5415340f78122563204bc17100660c8c911804f02e2025c1598a21060a1bec07b828d03f60582159c1290065025e0b8804f0df603dc0198323069209b421d82b306be08fc26580d122ce0afc1b3914f2a724cd432b8097266e4fea1b3c19920d90afe5f98c3307d62cca159d52700660d240b8832302120d9425f93a5014e4bac1e182b308a90a3673f86a71d0509de06894fe83ef035c2e5806083cf14ac62941619ab61a9c6af40f78a62114475e40b38b1a0292057c0f709a100ce0198e2d051a05c402780311b4e02bc74b80b3179a0ccc989870d0de6448c75540b39d2e00c46d380b31ab216642528433234a111475582eb0c4e18cc27780cd1bd60ffc06940b38062369c185833101721bec66e81c3011e02cc760866f0b86500c9af84cd0e721cc413b40b38a824e94053861b0b96171c2198020815f00cc716828d02e2013c73e8e97082e024477b86ff0e0a498c37894951ab202bc7608ef3057d02be2508e9701223bdc382878d082e1bc4a4a8d59075e0f2438480311b4e281c337833500b611cc03f8cdd1d5653540b0837506ee110c07282d3016602bc28b407f8652166c14e84230c66079a019c28d02e2013c03f86fb234a0c9c1eb81f706ce1aac0b58e9d19c600cc5e9808f07f50d9e6518b991c360a2e24b842129e907de14584cb06ce0ccc258811f0d561c341da81f687af12942cc84450c4e469419382eb07ae3bcc20a86ab1b5a10cc3198eaf019a13bc1ff80d31be110561eb8ef3234a0c2437d8ca3283e386c24b808f022a108472443d78df60d9c355843301b60f5a1b3cca306ce347a178d371070501fe03f812a82d7173c279940708ea1f2432a865105aa0274213407f809e118414682f10d56125c03f8ef31d063a74083c1071ded01fe027846102d60bc4355807f1d06338c74e8d5f0172058203fc04f05e205ac230854f092e01fc3f8416b85e21aac1468171009e05ac09543cb8a8a08d21e1c42301ad05ae14e821108fa166c194816b044e09040e583510a2a07d43bd861d03cd05ae1e18e831d3a357c048816b1ded0f0e9d280a70c36172c2e3863900410e3605c81b285e304ac0278e0f051a10ac24b8171078638cca0f82f1071a328a178c3290b360a749f484230c6635e40f3852f1a3e1bfc95682f087873bcc0538e1b1a3e16cc2e585c7095a051c05c8ca303660a7418a806f1af107de2788ce318de33245a68c81091244dc18581f719250d8e249837509860c041e542d581ae339215fd4d117990a3616a834f02e2013c14692f906c61acc74c8497095a0afc66f838d9c92506a15fc365057d0d8e0278171051a4be47178e1b092e0f0c65187cb071a02dc707836317310f0e0b8836502550a3614686b31ab60f0c66f81471d310f0e6ad86fb1cfe3bdc04887051d321bc4a57428d9a3e0a346518367828e386a146cd1f051a1bec05393a51c1e16cc1598e1b1af212b405c831503650d8e05393a508660d8a1b2c423014e0d8c9d24271884604d413880c10caa33921b1c6510181078e049857703c50afe35986fb179e3a6415f8e7e869f0d3c35986ab1d890d3e71786a71c650a3668f8b9907d61bec707423d895a02e42dc841481ab3d4c2e783530ab647fc94d865101a905f60be8590846f156c2844171800e00460088ce1009e3afc0b8823728361bfc931823d1d8e04a428c8bd0847b125c6708e9b051a108477987cb016e2f4211bc0071d7e013c0b8801106c604a45e84171800e3afc718817106ca013c003801119c208dca0d86ff24c63bcc5e88333078508de0038011051a013a008c23700220c843a3823c85270c5408a423d846e00441268321000e3afc0278d5d02522f441af82f507d63a042ce82071cb2021c218855e8023001c75f8e3106ca001c75f804f046e38c4008829317a212c41998241039608f4054811f0e1a1bcc77b8e810b3a16243e491ff0aaa035a149cef306c900460038ebf009e38c411b8d5d06620a4c5e8836707061c3493186f30eca0fac740859d092e0c3c3f88359010e00446d591231d59004633b94ab05fa31541688def069e4fbc1339335288e12142e5801087d70e0c93187b909620c46249838e8527001c75f8365000e3afc24b8d5d009e08dc05395270b663a6c6f784ad084202e40f98dab059a0874261423782e20c8491180071d7e013c24b8ec3086a357411b854d17a105c60038170846f001c09481719d7e3b0c3598e308237135c8ec40e186ea0f22003c00706ae0382003c04f000e038408d8171179a13040188da706660c4400185cf1d2e4cd498981f71bd505c61f5811b8d620a4a012c557256d001e07082371ab20cc4188866d009e00c46d384f7179a1a9405a8ec1000605c466e81c3000e37ac1a793ef0cae12a40128a18800f070c05a8331059a046c003417186623a5c89b871124c61cf43b28359059a0b4c6f58c51266a156c12585b302e113de11b83eb809e03841f584c18d4a3b021f5c0311b4e4e9432b8deb059a097403d8eaa85ab000c02742378d6203820f9d4ab01b506be1f58cc881c3013c0d7829303e608dc2608cdd209a023c37f870524c61bc40278129179a13dc96d80e11d820b5474b84171cf913de05b8e96846f07cc260804f046e10ac21086a31d3a) (q (ReplayFast.packedGroup 6 0x17463a5861e88db04fc60640d987ce11b499b865d01b111ee220847a87870c3c3e842af84b60aba088c329044218ec088427186a609c423a94050d0e17441e145a188460ca49f78657266a11d491e92ab050b0564163412fa7de195c99a847f08ea174c2e88487004218e4245844481e30c74336825d01e218a4142862d0dc60ad40e3812e8933418c6d941338b423dba098c13102661d5a208c4b32815038624c83af0822038232ac5cf0f9219549e642c989660ebc20882c882eb435422081748f671ecc2d143a7874e1d943ecc3310fad12ee31781e886db12ec208836c8faf0b441ac452184ba14823e9c375224d1f4689182d326291f3e0e1866f0f8d0ef61de870c8f9b0254abb8f6e80af0cc4166825d00ae401a3e3c4a1012a05bca6a47c5894215dc04a8f6f20f60a7a29bc4a10fe108d629b92cf04691efe56084351bb11be6210854c8cb717c454c446d87ce1be409cc4d30271036632d80d9013a11b209cc5cb02711ed635586d68f631a8c5db444787ce084414e8423078611d43d84365814e4e9429a84bf06460d1c084952704420f0c1b2937728f638d422381268cd709545514563a58a2e72254c64b26cd073633586a70d5a3aa203cc41300f105762158e48801b06e4126829d0c6601fc9f4821108fa11d4194859b0cea05742b186172a3207140e6852d05ea003425447b38e26202c0fc43bd8de61fec1de47b18c661a5c2e5802081ab173c06a9335278d163e65486ad194d0be67b78a8484430c9433b863b1bfe108c2c782f880df0a7411083e700de11d42e592e68f4f099c1a68109064a51ec3d347ad85f64912144c2e505111eae7b78a7c8f533dbc63747a7a8da02949d947a38f022b7237ec6fd0d911e7612293a68f371e6c65586b119dd1e6e35586a319511e5e28785131c690ac609f82b08f2329743558a4a8f1729743518a5a8f131e1c65586b319d91e1e35586a7194d1d5696e87548f074dc4a0c47818d561acc591477d94fa1aac5474779951e1a9c545477795761a8c55c4775809233323b8c4130ee11dce3b986ab0d662f723b9cb9d0d4e2e821bbc3770d561ac45ef477188522efa3b4c42908562a8a3afd2a507a91d6e3ad8d6b0d5a35a23adc6a30d4e359a3accf6f084a39223aaccef0a8633b23a7c4ad19a11c7e2b6871e8e833dbc04a9154877b0c74659808705320ef4103473188263922383c70728311c9e212842b14fd1c9621284131ca11c8e21285dc8e432f045a9814714b5133e19f866f099d1c7e3138e348e3b10ac35e471b9ede2d4238cc22d17b9142604889be89cf024404a8a8e86df12ac1b7442f885e139a268c4d10a1107de26e81f682fb09140be4237849608da13ec34304f9194e2c5919e884f0ca4213407fa7d201fa2a1c5e10a85121e329848683b30c640ec436f89220dba1bdc31906f51c2e1988335154d1bf635584c189821efa364c3d70d911be6193806f0d091bde24984911ced1bae70486a31c0d1ba671186a31c411b9e689945919fd1b7e69286a31a4d1b6e71586a31c511b663538d228c7f1a9c715446d864e18fc34143cd89261bbc378878b0f7a0f3423684c28daf384c3538e168d9b319c0498d188d972bbc2be8a828d932b4c2098ad48d8f0b3ca5a469995da1a8c57541cd8c2e184c2a881cd0d32177a361caa7160e44dc52e46c194b21a9c52e46bfa246291a35ecb2308522bea299c189276a14cc30746b581220a4a34dc54d174e082a34cc1cf28d51a4619c820a8d1b11d49ac468b884210c4611467b887253fa040c4210856363a01ac081006919e63518e508bf719e405a85fa8cf32f0c05c8b6c8ce7108421a866b9d4a1a8c75346198c3239ac75b464f88ea12041f6464d96761a8c59c464997f21a8c5fb464596da1a8c5b5463797561a8c5d446259a661a8c698461d9aaa1a8c6ab461b985a1a8c61546198d5a1a9c75d461196761a9c59b45fb816e35322f9c495092634fa2f8c435085634f22f5c0b9049116be0b385ae8bbb125c0d645d79c9214ba2eace150d46385a0bfc55b02fd16de6c086a31afd162619985888b4f169c2d4cadd0d5a2b7a2d3c6b30d622c822c5c58b0d661aac3588ece8b2b392477b458b8b161a8c3538e3a8b1738f43568e3e8b134ca41c1456f9c7e1e54659452b8fd636f21e5c42108623802101c421086a387a0abc1570a562e520abc0b701722d6a028c24103960c940288203101a183c04f81570795158e12595748abb0cbc1988a928aaf2afc2128ac08a970cbc1988d088a8b293420c8a508a632ab420c8ab08a5702d468d45299c56448c6c045199b72448c75d4517839614a2217c421085e10d4727451596221a9c58645098a12107c2098af68a132c0c2148aee8a0712c42568a5089cb2a5489b8ad4851b13941468a6089cb0b4c1688aa889531394254934289cb137c272934289ef0534125925a89e710d42158e1289e312b458344d7892a124458744d1886a10842158e6c872f431c029839724611306210842b1ce108ce1a88232895309cca3d4485886210842158e408413073c1044451886a364a213c59b0bb9105624a84931d190f5e210842b1c150f262488493175d0dde5d086a3173d0d9e1b38bdd0d5a2f7a1b3c6a30d4e2f6a182c305164a1ab459143058d461a9c59042bf857e1ac42f842bf95c21a8c56f428d859a) (ReplayFast.packedGroup 6 0x1594164805d02ba15bc2ca8129274a05746be95270ca2150c6bf832908a9165602e815d059204a42b78d77084202e404b84ab014e16cca9380db0f8235b40bf8bfb02ce086c39f876307a915be0948d810b6e507c37d8d7508560f543dc92ad024635da164c05d02ba0b242b2c129155514c66be86a71b010b2602e815d02520b22139c62304e51146215845088ab12fc1aa83e18212115498742c998f6051c6bb4257886a1652110cdb70d4636d2104cd8d0d46362a0e7cc870d4632220a6c531086210846c1405d825201740ae82c90442516424585a709161e643e083250ade108405c82ab0f7a1bc4053930f039e15940a682570bb6081a0a6c2ab0f7a1bc4192814d0411088616481f300bb04a4164815d00ba08841e685a907c21ab4338405d82ba0b24015d45901b61f042aa943d00ba18f40aa829b04a23dac015467195ba051c65345d9886a2002015c6710056304a1f0c1471951082625f83550716021c0dd80a707c23de410485d88f0f1ab46e3456f9c3e150c71043cd9c3e1ab471043718b16129439d42fd88822c32164c12902ba0b2417e8ae11c7a10d42c5873b1bfe12942b686d70f2a0f34a578e2285fb12bc17e858b0d4e37fc6c38add1c4e15b43da84f301220d8c70242fd8b161a9c3c38dff06e22b72164c15d05921e4c9f48e3f15c2125c71182ab0f761bcc659856f010e167417e8c1f07b201a4704479395c232ac0a38e228593057419f84af0d4600cc16487a727d2371c15f86e90c96170c210869323220f52164c0330f262b5415f85c32a2e54245698abd05922b423c9c6a30f26170c0a38ca9064e4694a848c9d19160b2464d47938dd2327c3c7c3711bfd0f6621080b907b20aaa3a7c3af27590dee21884c286e3070c2b6837a81af129421980a7274a035c91e83708e831acc6d7473ba7b2162a293c6ab0d6235aa177c4ab095a3a62110c32706aa18ec1108683014e0bbc2934731886a10846a4459588423672278c4af09e10e36257874e83cb506c66741c18842378a0aec15d038207941c685950d662ada2cac15d038207941c68447076b1aac55d438da7d2122c3c041e5838205740f2838d076a1acc67e43b5888e1cea1c6d3e909161acc1da41e58d66025c2ca84ab061e07943558db7014e1bec6ce85b3071a364a0f2c49709561bec22386ab03ca365a2cac09727d2361c24586ab092e12ac74581e5885616520e0c6b302ba07040f28aa315221034371c6ab154d07960e0815d03ca2adc53c8357092e1aac55d823500662ac455784ab0ae31cc47b741e5864e15c4545878105de37fc0f28af68ae30d5c20695171bfe15b4355877d001e2bea0e0c15d038215c43718c628e771aac68046e3892e506c37987bb0ba30aac67b457186ae125c01984ab0ae231cca0d86f30f764f6425285f1098515c62558357081a545c6ff86210ada1aac0da8d411a66355c0478362876b1aac6b441c182ba0ed435583570066070464281471b39070624b85712a4e029c9d282350b66190c2e88c79038231fa2e8c4ab092e506c0a386f31b1e1eec1c745719912051c6d043b5a7b212946ff856d0d560d5c01984ab05b60ed41aa840d014e4e94a23802f0aca0084238c51129590ed66628cdb0856139c1b18cb685b7070c1bd415d8d660572154c41f160905760ae82a90d6233fa154c2a90d561ac46b381f31ad50aa635586b11ad62a9463a8d4b08421dbc054880082bb0ed40ae85710b76097c06d80a72a4e16cc3e093a50c861ac46cf8d73017205fc60182d102ce0e9c10d82db0ba21cea12fc6ab0d6236e20aec35702ba169c0ae83b506ae07cc15f415d876a025c1ab86ab0d620574767825f014e4e946fc84970b66190c75281c18172108415587b9043a1cdc23882a90435057635886ab012e12ac0f98497061e0704746815d0c09070618784970d621aac192833106ae1674754842101720aac3dc87bb0f7a1f0c39b86f30de21b543f880e306b2021c81b82fd000201343ec81991bfa085c0e088048ae31ac455c43b5876a0cc41ab86b1057e2a340538b050b66135c256876f15d602a420c8571265d16ee3588db4876b16ec19880a70b6605c43b780a9092e1ac41da8ccf196a194e15585bf8f1e102a1dad32f076a1ce22ddc6ab06ae1e6c35881471d51122e1aa822087db122c94a425faa4e194a05dc4bd0cde0cf40e183131ede1bfc93188030eae096c130825f058a190c34985bf0b7602ea0d1c5010ce1068699983ec833b09740b385a3020250a208ac02328fa045201fc3170cda1fec01f4197832e422c8ee819d2365066e86190cf073a42ea0cbc19b032e068c84c419ba3fa06548684193833606840c991fa8337476c0cd91b08af715ec371819b034a425a371d1fb0332433232ec65d0dc6067c0d090cc8dc742cc0d1922c8cbb47148ed81a5211115ee91690b3033a47d220dc41b169d0bee5a7841b16f10b0617a82fb058114de070907b0a6d101623a940687cf04042544235894a16642228633234a0ba421983e701ae50c401040bd846a0e6205dc1c306261d043e692db0af6050c05e80bb080918b608095330b4518a69238808883704fc59a43ed9eba4fc41f64401883610022e9c3530866174c07382eb0c5203041ff80208c5318cc8c945d389ba174c16a42c983f21e4c164461f89de3ad2208c3af0821))))) (q (q (q (ReplayFast.packedGroup 6 0x137409c45178212145a0fbc4d303ed1b660a98cfa84e709d436c40ed81da09ca0e2c3290389206e2978c868e4f1c9c54084311959206657d8fd1160d0a0e141828106dd1e5e694879706fd113e235844e902f02a42d991e0902b2dbc5cc862f27612016189813f1009204616982cd16550a2614481dc901b39c405b8afa90172edc2098bc0900b0b3c042437985d20de23b4d4190ed11ea63d48e288fff054c8918d1c8ea350643a847fd96f61a9c5bf47f584ba1fd42d147f7974610645d647f39c423b5c69247ab8b9e50743d5850505a91cfe39f8ca1224631ea39fcf6f0e7e383407c8d74816712943318433016611120ffc72503fe2be23f8ca8f085633123f7c419160d139e2738afa8fd304a469347e584ba0cdc38347e3a2462aec78d8c888fc304fc3b0436989560da23efc18d0ad51f761548b208d2f19a49c6869687df0fbc96047db8d8a2b023e9ce310202371a3e8c42b17590c9e2738cc4820b0c9c31d868508ee1a0c334944d02091ed619387468f57173c30947a98d5a389a0bcd59102f11e56048808f168d18f66f194d1159918d631a863c88970e7c22542f985f22bc23b4c7ab15a51b6e36d86b10ed11126218845487e31c3438784490d9e0fc2154c4350551129e25584a68f270d4c060822326e91bae37586b10d56399a22ac45507a91da63558eba8dd31ba435886ab1d5118f631e87688f1f0c9c9ba809d1bfd1da606080a6838307045664027a5f6009a39fc319092e044a2d4c5a916091a2e345873e8ebf32cc5cd8a8c8e7f4c0c53346e7863e4a82371c4910a99172e5c786a3171901861a48361288e01842e385cb0c0250f401046df94b61ab452c441f883e1acc2b146d9812e1b640198153005605c4694804f0146125c2a786df14421b8c50c870d24c61bcc3dc941b06f632ba371c78f16991b7e0278d29069203a406c846101a2132ca9c855f21b62ccc0b38b868db3025c0a9802b00661b6436f86e70dc6337a373c4b1085207ec02746e387ba013a36fc15302e2545c65e8dff0ada0b6c02746d9863e2f3c366c04f02e2025c5a6822d05b654445d8469b86c62bb2338cfd11605196e0a38bbe899312c457d84c9198917c657b86a715f51746258913708320e4a2d4c41915d516861db802081d30c7c074456f96a21a9c5aa456583864faa26cc0bf016a2c1220fc5630d622f6a1f3c0bf16050ef624a849117910c4676b8afc82bb136452c841f14a1054e015815316ae12c454883e702ba0c4467a415d87ce054c0ae8cf3077a2a446948cff092a17421f3c15302ba33cc1de8a9119f200ac5ab87b90f76498c37985a319e206e4a0d8c62877b054c67c802b16ae12c467e86ad0d4e33fc6808497152210d426187b90f76498c37985a3283633c42d08c6282bb00ac0a98b5706661ac435586b319fe340467e823509121f8c67b8cf519e2104c12c8cf882a700ac311831f02a615940ae93e9037209341e3809705e60bd4196849707ce1a8c5b68d15077a168a1f3cb6b1ad6344c1f38d5482bb16a42b284970be2057404b83410eb61a9c551856f041654240808d108be3125c5b68d6b2a2e35046af95090e3a2a9c68a81010d3515962b285f10d4631da2f8c5650d4615942f884b1092a19f4553904d0de61eec1bd86248be319f432245a98cfa1d6a2cac7690cb515962b284970b2a31d46b58aa528321bfc93180491a9516562588dff2a2e54242b686cd068216a42ca8a9c8b5312c42ca8a77153219c454b4595892e12c4310820b07aa1eec379941b0b2a0404632456f8be210d4a8b8d668acb2dac59e8b6d1bfe545c257856d16c62d7c04a836316b905763538b6882a7188c015834902a60f1c0ae85650ade1ab4551456f812e51642b786ad1a2115be24a8339020215ba2b2c1110ac905763118153012e04441a483c70056359c3738b6b154a10d419c8101092e082a0a9c02b02a6001c0ae94590b5231b454e8d431a160fee047833907f516a600384ab092a11042d4872d15262a6c386870f0672040422486cf04160fc61f8822e8b5316a4684828b18c916a624a83390b460404386820b0de610848268c6a870b1084164c33904b30404105415d89562cf4522904d02ba1d7a0a9c02b0dbe125c0a98d4f18da2a74a0c86ff24c6168c36c86e682a7188c01586df0b52125c25886e305921b9c12c8a9306920d841298dff27b218eca8b825902a6028c68385f1070a341421f85090fa50b2619c810104161da432d951705911b8e6ae804f18de37fca8b808f0ada34e41b18d2a8dbf2dac59e8b65148a545c20684ab092e50642f8875e8db3096468545a9881a16a455246cd98ee355c6a08d330ce302541b1c42506c5188e015812a8bb71b8c54a44e9816e108427445a982a2352c1458c748b2b1ea469c456f8e62082a2b2cb690d5a2daa293c5270dbd0b2655284351acd07ce24a84911aa90576522842116c1017654a84211a3500ae02e815d005604a4679402b825200ac69381f30d4634949f486d883e700ac6938a950592346463386cd0d463dbc69287051bfe1e342b68d1d299a345a015c02b091607cc69286ad1a4500ae54a8c67005634942068d2328f21762164c1290aca0b246934565952a545c692802b03e6150c691402b8d5a00ac6914455a54a506a164d5170d46349206bc4bf0212035a02ec05d02ba) (ReplayFast.packedGroup 6 0x55e5a086c7164d01d618b8b49170a14e4598401f803e01d413a8447046a040e364849706d2130c3dd86f30e7d01d603a801f088e08d47798489006612ac081855d014e16cc0ab81a101ea29ec2b88ac0834310642098ae282af2b0c54184f915dd047e313854880eb040c00f816b091208d401984a70aba1edc03a8a99148a2a6c549841304b101d62ae811f00f21edc01d84c700e901e65248079158101d618582cd00e9047e561803b14a1040e00f8033095608d4244844702d604ac05385b300ba040c21080f518ca15c468340f5a8f203d2081c54b1a1231ac27c8d3480bb12ac185805d084202e407a81470366323207ac2cd04921fda02ec4ab00ba323c6e9842b08a9017616687f70ece1bcc3b780a9099a3bdc65c401f80ba007c042c3530f92173c1f2879d048a194404c843902c5007e02e801f04ea549c3e080a701b605fc1aa93a5021219dc3b7801b01060cec1958306803f047c0b8801f266a1e642d9828c803f047c0b881a10f32007c11883cb0a99007e3cc8171034212ac13a883f173e292c5ca8b91172e0c5c0ab83cb043a0aac1c384410c5e0dbc2e085bd0f721eec07a92ad0f4a1d0c3cf85ab045e116440a83b302060ab4323801f010906860d08d02823f1ac40b8811f266a195c2d9819d058e05940f9883b1a9634c405b94d1259a102a0f9c4ab03e602d41b58a1883e72f041de81c1975202e4329411f8d6205c40ce811f1076344c6a581f30709047e35884ab023e00ec0e086e31bd1047e358883f17820ef416687f708424ba4261405d82e201749ef93352a4e16cc08f8799051b087454a8a4b04632b542e88ad0843b12ac0ab83cb09861ee4956821d0a9a346c2058d16843b2e542058b90823f1ac40ce811f0afe1f7c5fb868b0a99047e358819d06160b4c08f419d954a296c5828aeb09ae174208fc6b1023e20ec6a58333084202dc1248358823f16245e083bd033a2ea202ec1710956047c0958ef3014e16cc02e868b17d6305c5328c13017216fc1ea405d9de6125c0b8805d1082340c6df8dbb033b01a41ec405da74a190c77984ab033a029c2d993a50c863bcc261805d02ce0b8c3b7874d0152154a0cec7b90f761d2437982e30ffd047e0b884ab0d62047c77980a70b6606746228a7517ee303c21080b9059a08741ea419d823e029c2d98ef30d6206744208d131bc607042f58172833b4e943218ef30d620c540b884ab046206745529479074d067616987f70eca1d241718d4b08420f5208fc171023e10140ce41a19076349402e833902021254105411f8d62047c0b88275033a03543e494070c8612040d0922f051a1f7c15e8c0e851b0c2c35882d3051a0ccc15e835924ca18f2146cb5317822ea409f8387237d067635884ab033a1f7c41d883f1022296c3fb833102ce09743b2876d255a1d243b182e3056a115c5e08421055602e42338406823f047c0b884ab02563bcc9d28643092e0c5414686c909861ee43dd87490de61cac1be82e3182a1fac532437d8a562102171c2cf093d0a3624b83150d6207fc26187bb0f861bcc36a828d065e0f7a146c8410fd6376a118c2d30f861b543fb419d84ea1ac41188aa514ea2b34146819c846300ec405411f82e24cd42d985f72a4e4f7c255823106fa130c3dc87c324c61b5417186b106160ccc08f84d906b20b4c5fb42e38956130c3dc926309ca055c2a6811f1a3a346c68c82e308210df6a9393df0e4901d603a84c284631f7c41d823109861ee43e192ad0daa05cc5c98a4b06fa2e520b9c30b05a605ca405c6b10616344c60782d30b1118f6358863c8fef0c2ca49472584621c94364423184ea1b2411886b10fed1c9635887251a7d08c636486b1061608c42c4880a90832b343588abc907f2e043588b8c90772dac3588b5a8fbf2cb43588b3885ab0f943ef82d4907336843538d9c903f2d543518b52822b0c5404a857702290a7e24986a70aee0a7c71145bb8b761acc40f48378832177200bc017027e0b8438e48358bba3282075c31301d520ce891829319a602547394831895620c43558ea70ae23a2a418ce1f0ae21b5a2ddc5bb1af915c624b8570905b37143588df8905706b47144829892e12ac6f3877119ae04cc73b48278f521ac475b422184421ab43538db88b3f2df43568b7a8a7304fc0e1866d066e097416793f50cfe167a09ad3ef08ea195c99a81350a720b1a412cbc70a922dea3b8cbc7176a2dec3b881ac90472da468881530b92354a38dc497176a1dc4724871a8a53125c2558e490a511eae1758a2881cf0b1416382eb0306039a3c3c2cf0339163e2c786b30d6233aa21ec43d0d661e1a21ec43d1bf11d660e1871c81e303c434041bf96fe1a8c5be419d867a06720b1d3df283a1eac0e9855b0ca9031e0df81bd018e058c00492be8d1b1b249178665072d16de24b875889771104022c0f9008a435212fc25f0b6d0ff6261833100eb01d43e143f7888212ea15cc1c3057216cc1fb83fd253519069d985e30c820264289868c904338143568e0680f3124c03c481f9afe1ab46be463f8c7e389a40ec3710a611fde3fb82d31b2a104c6cf47f79872104c62247e985de17746a944258fee10942098ba48f9b059c16791f089ab1fa45b6449189220dea259c31509a9100625984008e3b0c643e6442d87761c720fdc42d03f5159619b85648273)) (q (ReplayFast.packedGroup 6 0x107c2c786ad0d661fca0d7c6b30b4e107c99a83cd006616cc05b87990ca6208209ac5a302e103ae036801f0b4e0874019406d825201b2045cc971a22051c6f0403f8672040401f406d80da0d2400f808b064209b404b956f047e03ac37d849709a2034421d81352a7206bc24b84ab03e607ec5ac8b5f16c62ca45b0852f075e110416787091fde11ca0fdc31503f608b405c87cd166108b60ab916701220b3c59741fb970a2e0c05c85b9036507ce25581ad03e634dc6a180f71a1507ce0fd8dd50f0e30c20d7c4ab04ea208c3b883eb035a39da075c08b064255bc11f806d01d609b41a4823f2a72025c03681af0a8607cc5b58b8d16720b3c0b38b6b01a22f0405c914c83e710d424b81ad189a37a43c38d54835f09b41a4823f2a7201b400f81af16d22e2c59b82cf02ce034412a914c835f08fc136806d003e125c04b81af035a379c6a98787189506be2108731004e1e1c6f040eb812e03ac21a8543266a16cc24b81af16d607045e041af892e06b42a68d5482af495414940eb803e025c075828317b503ae24b801f085e15343f4408b81160c8c036801f04ea055c09785d32542125c05184d10876050403180eb03e606bc3ca41f3a23e0a0487641af84ea07cc0d691230a9e06bc38286f10a4507ce0f98cc7197603dc64841f38bb204fc2c140eb894e1c6c13a80eb035a20a20abc01f01160c8c11881f300da055c11686cd16c908b61168cd318de0bc4891422d89c617620abc4350956055c11685dd169508b6255843508a9055e25584970a9a11540ab41f3811601b400f81f301d62f3a0f9c275104607cc5a888250e3e0b6a0f9c3ef03e5022e0b884ab00da08b421a85430116092622a8b528117125c21a81ad19b2022c749422d82e201b400f821d843a08b4124428387ee2f1a124c3f719ad08b625583f703423a4210ecea5092e10840d68eb683e7325c2e48cd680f32a74562878714d901b603681f3009e007c13a821d0df6134403c84970956294c72486be80f301b402781f304da0c84ab7823f043a1bec09a8078843b125c356821c80db013c00f8275092e01b411683230ba64a84268843b0282018c0d68a85027e29b2116c49703e61ab4027821d803e1f7458781ad895606b2036c1f30d5a013c00f821d046209245228a53148608b42a48a4f0c4e01b2124c04f04922a142e48a7a849309242e4826186222a72124ca931dae2b0a118c323266a4fbc32b933d247a11d431c828527f5087652d8a8d154a07f676b8b0483e7007c0f9826d14e60c8452c804f2ade08fc5518787159604d40fe41f3803e07cc58183e51516013c255821d000a08be2b88af6843b007c02781fd96420fdc58641f3803e296402781f306462c342e485491596189c99e41f3803e2a8c52c804f1516070c19e8313164219b43fa8acb036f2a8c5458a59266a2c0c2d982ba82d310ac2eb40eb9d3237b41fd8cde811702dc2ec4075886a10ac5da403f9dd21194105401f807e04a400f40438c12180c021403f803e0d2401f83231a5201d40b5844700be129c24b808b01d61e5414984970de61eec0b482ab16c105a624b816881d7294c5218a41149203ac527408b894e01e4045854f08c2132c2af839506723432045c08b02ae506c37f92630b46341c2b88d0882af31b42e48c64811728649b880c680f3129c0278157011601e43c385c914d9067695282aa83172d040a38b8482d31e5414981398e0a1bcc37887bb07161f4426140c7862a1fac1f780afa24632ea03ac489007f02bc01f93ef08fe007c09c93350b8e195c25b862727be03440b88075033a158412780c70a922a72063d3ef08fe007c09c93350b8e195c25b86670692189c0dc817104ea41e42b086030bfa1904063854914d9031e134865d017e1b2a057c03f27de11fc09c93350b8e195c25b862702e201d42a48a52807f007c1a4803f048e55bc17680850ca900fe00f834903be01d424b817103ee140c13a81f3007e093c2ad80c70c2e103c26187b924c61cb42d19137158500fe0b88157007e022e54985c9153900fe19e91370e2600fc52f8a6314ea0c540c5403fa26e1c4439e870d0de602fc19e8787159a20bc53d866d03861d7c16c81b7057600fc10b808b04c217042de857902d202ba0f9ca5b14922914521866d062e070c0fe86ff2246294a0efc32103bd062e0e1825d0cda0b9a0abca9b15861e1c53540fd892e1532055c25d067218b203ac01f00ea1c5c03a8657003e07dc99a85c7092e4fbc23f84b727be03440dc84a702e20d2413a90790cce0e442b085e3058e180c010818b0c82144c5008485072e03f426180630f760a0c14086f30156390a03ac01f03ee0d2403a85cf048e55bc1768085279901d600f84a702e207dc13a815100ea055c127855b018e185c20784970a9a130c3dc87bb24c61bcc2d1941b18c9055e03a801f02a205c40ab81f30516352c68484950f06168a0f9c171092e31941c28c6a82af129c0a883ef1432498c3dc849705562f943c38c8e80eb007c0a884a703ee0d2413a8075049e156c02f80c70c2e0c24307840f0b66055c22a8b3c82af125c0b887210cda055c05c8653028e2d120abcb49170a070c3f24075892e007c0a880d1069254e403a8b3d16b22dac5949419011e1c1438187330e8a201433f802280eb129c39080750172055c0d0c42108a9) (q (ReplayFast.packedGroup 6 0x125ca0c87050e6607740a1813f025a1bc400f8e170d6e38ac215880f1026055c07286e1015a02c403884f506ea110c02240c7803e01e405785810a82189c0a38bc3003e3a542a482b2815f01e400f801d0f36051c37440899c2e1ac47464073892e557ca0c401d803e07ec00e800d003a02240fd8497064601e400f8129015e01cc063842b1442130c3dd86f30115031e69b8b5f1a0e172469c40af803a04a404481fb01460c8c03c801f04ea050406385090a5e1bfc93180af18ee2cf40248c6a815f14bc37f9263015e4a1427d8be9165254ec5f840af8a5e1c1437886ff24c610ac07280af17f22ca40248bf0815f04fc05740c798d22fbc69b808f027e03e487340af80c643e430581a521f9022600e81fb003e0224006c4390019022600e808903f601e40518323049e007c094835f065a125c04580af0dfe498c9568383168e2d540918b48815f070c047910d1e2e05ba044c01d064609d4044808d849a147c0e2408b8a5e506c0574089825207ec24b801f00f228840448795062a0a4c38286f30e661eec1c78b2f0fc22d1a044c49707061c3437980c71065007600f81fb00f200742f9808d025219140448097257a06e4196808b0c420962046c01f003a19240fd80790252191404480970372022c2d182cf0e1a1484379852f1a81022604481708117344c3518d148113007c00e821d00f207ec2f994190de61eec0558624803b04a40fd8497003a093c03c801f01e60c8404b92bd00e60bd41968089011a1a8c5d4808b176d02365dc8bab011714bc95280aa8113025c24b801f07061c3438786f30e96063c080825d0de60c5414982d9010e023404482070ada03c430287b30c96022c07d40f1862a1fec078418f845e14bc3518dda81e707ec00e824f03220d5c03c822b0ab603cc11581c30626028c24b801f045a1e542e594191e2e053a079c49701461784150817107de1e54a0c910d222a1bcc16b87bb031e02ac3ea84c4803b04a400f81fb00f200741268097037208c432685cb02ce0b3c8f1818727f2027c079423187061c3437982310d4614bc61c87871bb508c61c1870d0de6125c00f822f0f0e1ad461d422f892e007c35a8ddc803b01e40fd822b003a05c2116c01f07060f7438684c90d46133c6ed422b803e207c00f827507061c34379822b0d46206c661422b87061c343798a170991007624b801f0626070c1f7864d0f2a0074a0c421d98ee1a8c63a420f87161bd415541fb825234a40fd817083ff50648918cda83f734a400f81fb00f2125c30e81ad086218920fdc0791a52125c00f81fb0956007c0ff86a3041e2d4c2248ba8841f0fbc960822b19b107fe0ff83ef17be0fdc5e541ff99b60fdc67741fb864209340ef859d05ea081c04382930dfe1bcc93187bb070607d631b80ab89560dea045c20f015501e600f81f500f204a424b8103224603e437f87030de61e843dd808b0cde1aac2578ad300660436220810d0985022e00f808b00f207d409485db0066007c57d810322461bcc3dd87030f4203e424b84ab08821524261844d0c4e0efc14e877d15f6003c57041f58116007c69485410c4e040c0d9c549006502ee34d8afa80f304ac00f81b3143601e45278a530e46293203cc1b3003e286c03c8a99153a1c8c54b4079809e022c0d9801f143607d405d81fb0cde0c5410e8ac500f207fc3d9855b0b66171210ec7230b922afa0ffc33d150a2b140e187f483f72b042e48af08177007c50d81b3011607d419181b900e607ec0dc83430f6e02ec5428727035902ee0e180bb025a1c720fdca8114d22bc418981c3027e152489186270e0a38d439992ae83eb2bec588872315d907ae40c8a8e8367007c0458d290f22040c89186ff24c61b0c35584e482072b5c3558b1081d7130435181fe8117022c00f8129057d022e00f803f0e1a1bcc891806d961e1a8c588405d8b521a6435187ee807f1e2c36186a325b61364552401f807e01b400f805d04e2174c01980a309a210ec04580eb0d6604ac05381030ede287c88941038122023c66040eb803e01b401f805d04e2174c019808b095603ac08181af84e2174c019808b274a029c32880c10ede287c332843b09a2028c889921b0bde06bc287868d1079040e05385b31c3e329c709831301eb51e40d9408b8956022c3598b03045e2a2a045cad514fa2b4c3e28adc80bb01b40758033014e16cc9d29527007e0d5425f810903ea040c359801f04ea4c3c06b856909a207ac045805d01ea35220fac10306161acc01f806d003e07d4a938acb059a00cc25586b3092e2a8c06b84d107f907d608186b3003e2964258801f02061acc551803f160644dc93187b903ea1bec37b84d1098507d6551913724c61d94198830b15160d6415d82cd0b664cd45654103807e01b400f82750256549c1aa80a7274a12fc084930f0ad2035c08181eb83ea019e033812681af07ac06b41af887e487201fc01f00da00fc04b84ab0b4e06bc35984350d5a07ce24b882a835f007c036803f012e07cc35881ae83e7007c036831501d6549c4168e3b065e0b341ac87670de6448c41341af87ee1ea2075c06d025500fe036801f007e03ac2d38435056612ac22a858e807f007c03685a7083e12c407586b3086a1ab40d7843d067207cc01986d30fa60f3438880b70da200fc3218ce50b661024233820a83e7) (ReplayFast.packedGroup 6 0x291c5208a5314a2012c030844102a6516432184c3038629243dc833702ce1cdc3d282170432100c22c404589560e4c00f4023817e159200fc01d0b46007c5548ac3009644dc0a9401f803a4f7c0a99459226e2ac200ec01d003e008c2c580450d661a9c03a8789069e12ac570863f0df603cc36b40458046007400f80750f120d3c255858b0df6011404580e70d563a2c079c42b0bb9039e00e801f0046162c03a8789069e12ac022808b0df613cc2ee407580ea1a9c3598023003e2b8421a82750a5200ca03ac04528361bcc3dd80750d5612bc00e8023021a011203ac04528361bcc3b380f3003a007c01180750ee638f40638dfb069a039c418834e81cf007c00e80230b1610cc25280e7011602942c6834f023e1112079c045003a007c011808f28361c1437987330ece1eec07986ab095e043604584911c0903ce1898e3d18be04fc34e84ea81e30294163408b8046007400f863f0d563ae203ac119004604aa022c023003a007c3d14023808a0c8c03a92a101e2007400f812901de0434011856f01161bfc931801d003e03cc353877481e7022c38286f119da3314048852319a1008e07880ef008a0c8c950810d01161c0c3a287050e661bc437f926304ea05040948315003a007c04780f301f2008c308801d022a1a9c0248c42804704fc01181dd0ada0b9432c8e34822b023c24b801d003e055c21a87cb0a46203408a8c4682af3a2c0ab8c5e81e703c4077804506464a840868275028200740c780f302af10ac158410d808a0c8c00e801f094a1a143138169008a0c8c25286850c4e1a242b680f1003a007c047941b0e0a1ccc01180f30a92079a079c01d003e169203ac0f106ae007400f84970252055c0b780f301f2448c37f87030de61e843dd80750cde12bc353819d16a22ed40868096833b448c37f9263092e0e0c2ca819d18e501d689186f30f76125c0d680751442130a0d6d1230dfe498c24b83830b2a31dc0cec1ad012d03ce00e801f036203cc0c7852f0dfe498c50c8bc70d4e2f2a0c7c01d003e39dc3538e7a82df007400f816f031e1a9c32d8b68831f135438c8bb882df506c37f9263003a0e0c0b786a70cd64b6a0b7c01d0b2a125c00f85fb0f95055e0228323003a007c37d84a50d0a189c0ab816982d215241e74169803a007c66b86a719b5055e0228323094a1a1431386890ada03c416d941b0e061bcc3d087bb01e6055c227849082af007400f8d330d4e34ba079c01d003e354c3538d5681e3011400e801f0252286c191827501e203bc950816f028203cc2f884d10876018c2b8813f14d503ce022832302ae1294342862701e503c600f801d0252055c89186f30f761c0c3d086ff01f2125c50d80f102d217c40b78097035a0434337842c82df007400f877882d3007400f80f1008a1bec3bc40f1803e0074094815722461bfc9318a1b01e21b0c2f886a70ae22c0a0abc01d003e1452078c045064612943428627003a007c09486c101e203ce2a4804e81e3098458640458252007400f8305008a03bc3aa836700e30a2c0e64045803a007c1b384b1060a1d6c50c870d0de6448c30c401d803a011403f801f00e203c43be80f3092e055c3558cd1198a067477b4157892e327464f819d0a5d050e3be812d0d560c9a096c091193903ce00f80f1003a011403f838d00e216642a084330c6603341ff80210aa2183420788350d56334466d8837196d03c6078801f00e203cc37e8123816200ca078c01f00e203cc37e80f081e7007402280710b32150421986270c6603341ff80210aa2183420780f1003e03cc257845481f7029481d40f388aa11ac25681e91d2903c600f810309e21772057c4931f3a0c041554071803a13fc022c01f008a1b6c375801f057e10c42ee84ad0dd10116022817080db12ac261404580da04a40228071084202bc00f80f1016202b2078c4ab0bba11245a54071892e007c03880ab0f761bcc0f286a303fd02be24b801f016e0aac3dc87bb24c61bcc96d81fe80db125c00f806d00ba06b2044c5d50d560222056d2df196d01e66e786a31ba101c633c8e52808b03bc00ec01f003a011404b80710a4e0a7431380790d5615246ab40798a923472038c045012e01e400f80ad0d5601c414e82110df6189c24785491cf610ac048815701723a52038c079015a1ac43558045012e007400f8275092e146437987bb00e102b60228097003a01e400f80ad053a1bec31380af0a92383429786ff255a048c70c40af8a9238aa056c01d003e011404b84ab00f202b435181f308621baa056c01f003a011404b8e3f07ee1b6a022c045015a1aac00f8079003a06d40578d41006610ac05840c7859a1fda058c4ab08a902be05686ab003e007402285270a82189c0d98d56815b007c00e8045036a349c25780ad1a3215c468d40ad803e007402285270a82189c0d98d1c80e302ac3754045808a12bc355801d00f201c424b80ad02d23272056c01d008a1aac038801f0f36150431381b3194101c60e180790626011419f86ab0cde125ca0c808f028e1c1c382873303ba09fc00e81b31c31011603c801f015e011424b8071198a1fc4048815701723342038c01d003e150431381b319b5011606380a303860c4c057867d00f200742f084972832023c38286f30e661d9c0ee80450662401c0b782811e15011604781c30626)))) (q (q (ReplayFast.packedGroup 6 0x4a41b34039804600e400f8027060a125c00e846902a619cc2a64039803e009c18280710ea9009e011801d004e00e40948171092e0154356843500ba11a40a98bc10b72070202ec4ab04910156013801f02520d2401181710072007402a826d08d2516459b815301a2057412a95391716059caab4055803e04a45a8815d016100e6013801f02521b7a013c023003a00e4234815300aa009c21a80fc804f008c01c8469003a054c02a83830e1e1d2c388873d016a09b4a2c817100ba108400f802700e6378202ec01d0072008c234815301fa015600e8039004611a40a9826d28b205c400f80550d5a29d456685a302021c44387873d0e9613642a3405584da51640b88a7315964c442d187110e1e1cf43a583e70a8d00e625883490046007c1b08171007201540bc849700ba1ab415484c30f721eec93186f30b46506c64c405d80ba10bc241405d8f721eec93186f30b46506c64b4055807205c4258801f003a054c1c192630f720f541f784e080730d24011817106c212c400f8497007205e402a87dd0d5a2c0c5868acb262211041f885a280ab05c401f86ad05922b3201fcacb26221a4201cc49702e212c400f801d02a600fc5908a8b00722c0c336913705760fcc38a82fd08e500fe35681fd151900e600e8153067a125c08c801f036e4c441054023803e008c02e801d003e00e402a803f0df61144011827106ca0f240a980d116e6129c21d8b7b16ea2ddc5b880b9075e08f42208f4d27310176094801d0ff9015601c8023003e007412b8129167e02c45bb403f8046007c00e81290b3d00e601f8023803e007401183230072015437d8451003a125c2a6922302a5015601c801f003a015402e86a7086a322440080b71071017600f803900aa017437f9263003a36dc024883880ab008c02a8039003e007409785d304ae017c03680b11ade36642a7958c80db31e463e80f718fd017e64280b11b51017600e941b190a1a9c64440558072007400f80548073008c191801f003a2adc3538abb2ade00e40a9823f0ba62ac453c87c5155d00e600e803914f21bec558811d155d00e600e8ed71561008e00f801d044200e41908023047e55ba011c01f003a008c02ac15304ae03f201cc01f0072007c011801d02e2095c0584039803a32143568c868047007455b86ad1571007e00e80231a520c8c01c801f009609cc01584ab27b237fc31d93e9020a11f4332879728861eb4179878f06be14ec3048425072e293422a8b44803f008c694801f001a00e400e8129167e008c0948039003a34a45b8801f16fe0154191874702a605dc5b94055807200fe00e8129148d00e60118d29003a00e4025827302a60cf424b950927d20414321803f0a9a0fbc393403f892e01542ab803f14f501562d181010e1a4d9c37982f8807f12c4261820b0f7604043ed4039804634a400f800d0072007401183230e8e054c694801f0b0231f4644827918fd00e60118d29003e003400e802314f234a455784b10ae22ac2011c01f003a008c18f8039007e012c139802b092e01541e381b9049a0bcc17a85cb00ba18dc255843101561ee43dd87bd0f4a1bcc3cf86f119662f7c5e4864b08820a6407284590c4e112a02ec0870122081c2ce87b11771015600e8023009600ac01f801f103e00e400f801d0046012c015803f092e09cca0d86f30f7607d201fc03f004600e418f801d0e8e054c07e8055003e03aa02ac023078e0bd412681b90072007418f874702a60e0c93187b904e6007c24b80ab0e221cf405a859d00f201b427b840f0c36184c0b38054807f008c01c801f003a0c7c3a381530706498c3dc8273092e02ac0568039003a008c18f874702a60fbc13940398046007c0258273003a125c255802b007e498c3dc805d0985008e00f8023025200740df4023803e00740118039039e025c07781530706125c93187b90156082201cc01f003a008ca0d86ff24c6023c01c8db909d2368201cc01d0d4601246cf4023803a1dda00fc045004634a400f801d007203a406c806f0f6a125c139815300be01d45a48795041d017e24b84a707de023c09c87508073011400e803900be054459f405f8046007402f84ff02a5017e0118d29003e007404080fc8073008c694801f003a0204022816b02a6017c05a88008047007c0228349003a077c0b88023009603a4030836102a60344a2c93ff092e00e403a8b49164e062c21080b902ce0f648a7914d274206940e44075870602d4388870f24c61cf43a587b905562f9464780738202151a01cc01d02a60c7c0b8801f008a070c1f78721031619b418d941b066e1bfc3ab852500e5008e022834903be007c00e802302a600e424b8c7f0df22cfa01cc01d0046054c00f80450072017e0a38b7280730074011815302e20fbc00f402386920214123874727be0bb432a401f804601140278323092e0d2400e8447081a017c00f8a78804705c4022834903be00740118a791486012c030815328b2190c542833d007229ea022c01d1de600aa011c171092e007400f80e9010a2ac452381530ba22ab200fc01d008a103c03a802302a6007c2a240238692091c0b1401f803e1c3c36787110e7a12ac1a4801d00460184321808b02023e7c22f8a6d15fa0fe42b2408b958a2b0c22082b880472ac45308023155101d600e945902990116255801d008a) (q (ReplayFast.packedGroup 6 0x745b3423d803a358a119c01d163508c600e8ada845f007457a422d803a1aea115c01d1a1d088600e8d70843b00746eb4219803a372a10ac01d1b85083e00e8df4841700746fb4209803a3952103c01d1615080e00e8e7483ff00745e241fd803a37920fdc01d1c4907d600e8d5083e7007475941ef803a3ad20f5c01d1cad07a600e8bcc83cf007476041e5803a2e220eec01d16f1073e00e8a56839b007471b41cb803a38420e4c01d1c05070600e8c82837f00746c841b7803a2ad20dac01d1b4506ce00e8d7a836300746d841af803a36ca0d6c01d1511068600e8c94833b00746734197803a2d3a0c7c01d1995062e00e8cbe83030074652416f803a33520b6c01d180105ae00e8bf482d300745f34163803a2cd20aec01d1819055e00e8c1a82a7007462d414d803a31720a3c01d1891051600e8c34828700745384139803a309a096c01d1d41048e00e8dde823f007470e4115803a3102088c01d1601043600e8b1c8217007469d4107803a3582082c01d1a8d040e00e8d2081fb00745de40f7803a366a07ac01d17ad03ce00e8e5e81d7007471c40e7803a2f6206ec01d1d99036600e8b1e818300746b240bb803a33a2058c01d1cc102be00e8e44815b007457340ab803a3622050c01d1a59026e00e8cb0812f165c0f74003803a000c5384035803a2b6c56482cd1569006e125832900fe006c01a408b85d24dfa044c24b0b3a0512040c01d0102192c30f8db2810300746b885491bc901e600e8ecd1bee05b46d9405d803a1a9458e4023803a008c001805c80eb007465282a51af501ce00e82fa80e3007416e403f803a2b6c01f8b1e80cb065c33f806480bb017458e406f803a00fa02ac01d00aa2b6a036c01d042900c600e803080bf007475a955b1d1d017600e86af163501563528b1e80570074015405183021642022c01d00062a8201fc6a9163500be00e8002805711b464a4027803a3a8a011c01d00062b6a00fc3552a4e0ca413893a50ca212fc1f0401d803a009c00f802f0b16008c35986ab0f021d041b88dff092e0c3c745856d0fd60244382878d25e63a9a011c01d004e008c00f802f0ee600ac1a8858b0cea14c439d863b08ea00fc0859483046500fe00f8027005e007440e86d7007e02442c585311bfe15b424b87890ed23f44382878d053e387a01fc02f004e007c02f402f803a00fc02295171bfe4f6431d847502221a5c328802f0056029c23880c0805f007c01f8045005e1acc013803309560444a8b80230e35011601f802f0d66009c011801d00aa2dec187802b014e174c2d982ef1b3a03d46c9403f805e1ac435980270046007c00e85a70b76107c01593a5014e0bbc3288ea50182108422a94ab0b1d00be00f802f007e014402295171bfe15b402e8271193e327409680ae80bb007c00e8622808b0114028c03f0cee009c011801f003a16ec2b1858f005618d41a8810b290603743b74045804e008c00f801d1afa2dbc0d7802a807f00bc013801f0066080c058402f804e008c00f85a700aa2b7452584972a2e37fc2458ad315ae15b453e80a300660da4214843b15aa0254793874e804f007c0228051005e547401f805d00da01bc3558dff0ada00cc25580270286331466d8363196d009e022806f0d560144017951d004e130400f812280df0144017803f00ba01b4022951d003e37fc2b6806f028632746558ca1095e0d8c64d406f80a200bca8e8027008a007ca0f83d708a901b614e859b0a2e09043bd405d808a0144017951d004e008c00f805d0d562ee49f4842b02462d5202ec023003e0144017951d004e2e4c9f4842b02462d0a01fc051005e54740138045004600740158273095600fc3558bb927d210ac22a8b54807f00bc13984ab003a00ac028951d004e008c00f8b9327d210ac22a8b42805f009c022801d003e014402e802b00fe00bc01f842102450176011801f003a2dfc3558b6e804f0144022801f004e4fa4a8b8dff0efa15b408180330956017435584e701750176255801f15a616dc5684051808a007c3748045003e017415f8089085601443558415020d017600f801d008a097c011837700560afc04d879b0dd210842374051808a007c0368089003a097c011837700560d4408482bf0dd201bc19281cb1fee4dd4066809100ba0142037c01f008a1ba4a0f806d011215c43cd406d803e0074022825f00460ddc01582bf01361e6ca0f81a10dd101762b680ae808b011402e405f95ba1a9c570405d803e04aa02ac01f003a2adc3598aaa805f007c00e802e807f007c00e8da10d5635da017cc890d5631ea013c01f003a0ed45554023a6b6007e00f80270046545c017803f025237fc2b6805500ba1a9c5dc8091015e2f0a02ec56d176a02440578bbe807f00bc02a801f02521b02017c01f004e008c01f84690dce0154a84944304d637fca8b802f0c76197c7e18668807f008c01f802727b2123ca8b84b100aa007c00e827302a60e0c38786cf2a12153421a842b1d1639dc3df84410202192c22e403f804600fc013801f00aa11a4a8b8dff0be215b402e86a703d501763388a8a807f008c00f802700aa545c2f8801d04e6054c19e9509007e1af42148b0d15964c44254403f804e008c00f8055003a054ca84833d04e64f64247803f0d4e09645674055804e008c01cc3490141009e00f80270072) (ReplayFast.packedGroup 6 0x31c10c414f825200c40df80f7036606d40488537027501b603681b080230044094806d0362083c0e680c70ece1bcc89181f2802303d4107806d036200442e481f2812b04a407a4005821a05ac0028095025207c40e7820704ae4fa40db814f224502560d680950f6a04a40e782571a5208bc0f1cf6f029f1bfc9319137022102560d68d29064609640db80a3012a053c0a18141059e15ca0a7c3131a5208bc19192a1049e095c1c081c301b23dbc337814e800b05ac1188259000a00d416893e92a2e37fc0a181ad040e1ebc11780a3012a15b40568375221e003c1228256800b08c400281b703c60a7431384ef040d078e12e81e30a8207b410341e3835a0cbc05180951e3a00e41034005a7d20014a8b8207045e028c04a87af015a0dd488e41d7897204420d1c091012a062a033c067060d05de05a80b7020905d63f181ee82d700bc1194117806214bc0d9409387ee073202dd2e10731005e0958031036200bc0e68ef3050e03740a98335078607ca001c04503ae000c0d98f6f29aa0c3438282e106660cd419887330e3a07740d786d903c63bcc1314003808a016c00b94d500060ccc19a833102c60534779816a80b7075c03a8093008a12840ba831304ea045a022c0930776075c01880a30346016c03a804502ea439a022c1570dba01140bac0f903f5016e0d182d30006068c01882d3024a05dc9ef814d028e19bc08a805b02ea00ca0d1c03102da3dbc38286f1060604ea0bbc031024a068c0d9812b0d3e05da0d1c1d704a20eec05180930446055c27d86dd0345088e11181c301260eec0eb80a304a23c5c19887c6844705ac36c82d3020505de11182d3022a05340bb816a844706bc07b81770db102560478095045d07de0fb8103067e03aa0fbc335066203020f0c66f0cda03720ecc6d9224607d20d4c113093a080a0cdc30f018206bc0f783310351064e118870b040e050c1e181b682270c3c77b8113037e03e410141798396042ca2b821c82bf072c0df82cd0439046e0ab815d02da051c89181078e021fda076c13b07860822069c221078607f2035cef70439018e11881b704ae09640a1830b0fb250ac24f405380c60e5c02983ac80c70e5c03183a907364302031d0b9074648ca021c32f0fad00e6166825d096612740ec80c68033066c00c83a5073e48ea00cd243075648d2002c031035900060218247005e090c02180190646018c11f81ad0286091c1198001063203b49a681b7027e161401c822f000a10cc2c6806b040e137c069862701f2448c12d918a81db06b40a1823304b20b3c0db8047aa2e08bc3e281108033090c021810d048e08cc13680630286041c000823f035a04340238019036e0c6c0948207039e126c0bc829b0e1a189ca1b4019827e0b3c12c9335040e08a431781930032141c8ef4047808e046c0db4047808e0c7c07680a719ca073c0f0826702be143414b41e18c86013c12c810106724d9c10340ed847e03b208dc23f059e0964076933480c70d7403140ed84520bdc1fa4063828607dc0db8247046608fc0d6826f020e000409f91c504e6046c2d88047068a094c027806323860bdc28280a719ca4cd40f081cf0c860abc12c40638b5a16c42fa85e900c6471c1ed83d307da088c34a848d0cae03b4183426f820e000411f81ad028607dc0db813f238a091c11982530ba63a7c11742538222050c11980d90b6a471c96382290a5a0fd20fbc001053618ec000831f0536189c9a68259020e08fc0d6810d063604a40e784a30d021fe493185a3009d0636350810c82f305e402785a304b1041e11f81ad048e08cc2b6826f0aea043419186888003091c0178000808b43bc87581a520b1000611f800120f21b749f882470466050c022857b0452056c71a810d0d424cd406c4045835a08cc1378575021a0c8c2f34001808a00c40868247046608fc0d68575028600047b5813d068a1a8406c944707ca16141178bb30042142c083808720d632ca083c64f280a08a42bd4045806204f418f8001048e08cc11f81ad00731a242c2822e800300c400080d9048e08cc01c86a100d900e6018823f035a091c119813d0b0a545c11740018ada00a4023823f048e4f840048511063e00043c980a7001600e41a2811b04e6063411d827d26e5010e0228255048605ac12b8253006204a436c8249020a034409f80b70086041c8a3860704d1041e28093f10dba15ea021c043047a095c121816b008a04a41248105016e0344018856d020e41e483880690141041e0228255008608f42be810b04ae090c0b581290492041c0608253020a02dc01886d9027e03441ad91410cfe0b3c8a4822b266a07dc9f786570c061902021c04504aa090c0b5825700621b6409f81070182094c082835d1a520504021810b082e018a022c24d008909d638287030e661d141444107825209d4083824d04aa095c1248279021634a411e942304ae012408242798126146c08242758bc20112121c243049e0112139c4d32b1509be11781ad0aee08ca037c02f00de0362065c0cb022109b635080d8805b0ee4016405184960142012c34b02f60914a6b82c104de4f9c01280cc84d71abc086401d803a1262132c01d083504ee00e813a805300740144263803a0992092c01d0249098600e826284bf00749bd4259803a2b2212bc01d1541095600e8c708493))) (q (ReplayFast.packedGroup 6 0x1d1c726813d051e09740f282910455003e2f08321049a4a1400181290ada16740028031001a00f40ff80c9040500360ee80c9037d002600185e1005d00160098129001200140098231001a01bc00980050012003400780d8801b08c412c800d01aa036c3e0817f274a050c32182d12956018a006c0230916007a004c00d0462004ca93806f00260024a9380050f4e0ca4006834d00fe166c9558475024e064c11b8051003500260068231021a0024a938012801b04a4009400580260034a9380d9000a05ac094802a801b004c094800d04b200140b581ad002608c401a832f0d5e043401f94d5045e174c06b400d800a05ac0d6800d002500ae3548230801b04a411886af008e0432002c5e1035a0c64009800d1de612fc1aa80db2a4e095c3438259000a190c33681290462015c0db876f015205541d38142801b004c06c800d025208c40158287005a542402e402d82860cd40db83c3040d00ae06c80130252003e11885e10d4a0012006c013001e08bc09480d904ae06b42f0823100561a94006402b81b200ac17591a500b900ae1a681c301b2075c76882c502ca190c01585c3022100ae19f86290d25003e00983bb01b2095c19f8129001d004e009822f005600b40e780d9015a04441d785c306d900b6095802b01b2004c117825700020d142ac810d0d4208cc02580ef036e06b49308206801f08c406c866f045e06b400781c300aa15b43e3810d1bfe06da015c013045e073c015812b03c606b40a8816b023a0442015c013045e073c12b802b02d600b407781110f8a06b2016c02b02d608c40168259025e09aa016c02b02d608c4016870d0b4600ca016c6f31ede1abc0d68271021900ae06a93df009e06b409982588027004c016802b04ae501c2e787c907ca1204328809905aa15548cb812a8057073c021802b036d010e0e78013005a013ca2c82590202168c388870f0e7a1d2c095806101d204443218143017e16ba016c12b00260d240b5802d041a174c0778001021a06b41b08575036e081c01ed123251a03fa016c04f022205ac0e782570b7244dc05f87110da210040564013805a06dc0098257039e00ae08891370e1a1bcc015402d8026095c09581cf01b2545c08686a1046600b40dc803c805b00b412c403d819606b2016c1cf0026095c06c951702e204840884013825608341a2800106c204ac106800101b2004c2f6810d005a1a840b5402d841a000406c81cf036e1d1c016803785da0bac1a284bd0682498c40192db01520b14a6f91e0802704ac0e780d904b2004c694803724c604d201bc1b7005b1bfc015d123040d004e1068001068a05ac1af8323031900460b6811502c20512004c6a501b1000e008800502d60024006803100060ca404680050062004c00ec315061e06ca009c009000a0034018801d002608740e581bf065e00b2009c00500120034018801d002608840d98ef70e02010a009c16b000a0044004800d000600c400e8013048200ac10a806b04561bcc3b38172805702443f587050de61bc43b38043020652bc08f401d824a05b40ae814502ae041c3f54013801205ac0028011001a00c409280030b36004c1028427221a1e145ea920924020f140bc4013824a027c0098227030e0ec2009c329007a00da001c0310026000c0158125003a005405181a300be13ec36e815b03a1017e0c081a129ce062a015c0310056062c0e081a10252065c19c803982c2063a015c0310026068c05183230282000c27d8221037e0c6409481dd06720a9c07b4003806205a40a2800302ba05b409481630672058408a40138062004c0b68169028a000c000816903860514189815d02520cdc0b195790fd5004e0098251299e00c400a801d024a00ac00181cb04c200b61e18202805706040c5826129c900560df80030381004e01886750646091c000814102960d6c01581870312004c00a84df09ba0752015c1a3014600ac87a8167043a1d640d0402b8056059c882819f20b500ae0158220801b05ac0028011001216646948031024a003437d91a5086608d42a0801d05d20bb413086270c660d643b386f302ea19bc01680cd07fe00842a8860d081e00e40b6814709de057201cc01d06b21dac39486f10eca1d2406980ed00d2038c07280a9047600cc0b2853d0c96069c03b82b703b609740e0402d824a046c01c825101a6059c29991e2801b00c469481b3042a097409281fb09661bec03a4009802200140b5800d0012031a00ec071062a06ca004c55b018a15043138d29046a07dc37d91a505d2545c2cc805f006600240dd8165003900260048f5d007a00b202fc55b018a15043138d29046a07dc37d9517282206ec0b28033003b0384040805f003a066a02fc66f0072556c02f812309de03da01cc22b0db2095401c81f481c3085408f80eb0206192caad402da53e193c01640c782d600440068d29025503162cc855b0866150431980c4817305dc05c8248801b00140b58011018e04ac27f80e1049e0e0400640e181a204ac12780a30cf502e605c80fc818f00140b580110252031c0e5811f03f6024408b87050f1a03840e440c7829e04a401880c7043a057c10181a9065e13bc37986270ece0a74795818a818f053c29786f30ece031c0f68123065e0b342778f2b0c4e0a740c740c7818e07f20f6c091029e14bc37987670a6e) (q (ReplayFast.packedGroup 6 0x1582015c5e100060d5c06740218252003c25f83550cee178406780030cfa3bcc06d80a7274a1f04010812502fe0154041876e80431784094800f019e000c01081fb042a14740d940218252003c0198005019e17840018ef3094619f400e825f06b21d9c379811303b241346598087009e0034010859d005600bc1f4402b8bc2033c001820d0f82003c2ce802b024a046c3c2820529b2036c2898064805700ac044877e805f033c00d8021014e4e9429a800f0b3a17fc3018391040a00bc01580da805f466c092811b002a427484f802f214500fe901909b007e481a02ac1090656019a01ac3570bc2443402f805900c2017488a81291966015402b87050e8e05f437882ed00b6444401f803501c90186001822d05420f44409405d8252017202fc1290ab60176006801300ba005482e405d822a054c0b18169016e0046251801080b3445488681a520b9015e1a3834500ab02e41e04053897a201c3868693102e4b6a028c00f094601440b681dd0db21644a0c817b0dfe030c1104051a09a1bfc93183f7028e07fc0fa85910b4605ec0fe404f838205bc1fb819c807307740da822108820a52004c6a500f1001e0028007001100a60008004802301143e54001802200a40008053062e00e41268129009e01440cb404f8252093c12681690022013c0b14053849e0044029824d02d200a40948265009f000405a81c306b6013c88c40538252093c126802904ca04fc028c001049a4b4c0c78015008a043a027d2630ace4b6c0a64039811e1d84a3e904c80530044000824d001e070482686ff24c603dc89b812903b900460088d2900da09340088d29033a0c4c1278153027e000404787610e6a496439792631736118c50c8094802304a4127824d009e004400080290122028c12380d10172436405c80d10146003c28090db20ae066486f40298eb205a2008c24f007200040148163067a004201cc24d009e093c000803100e60cf405a8051032a014c01c81c080a7070c10b86c50e710146000824d049e00c403980b5009e024406f86ed0dde498c379913705220d6c02885670386063a028cf6f0175013e000824d031600c40df8313049e051409f81a30ec21cd492c82a30405012e05a80df04721bb423182ca808f1a940fd40198942006423d401580d20052022c41d0029010e1d48014807f0e9400a403d8746005201ac3a1002900be1ce8014805b0e2400a402b8496025a011c3530ca90086006812a803f0e1c00a401b805e001200cc375002b005407980ad002600ba00ac1eb02760fdc10440138bc219f400180150026164c2c380a50bda181c33486270c121664a8486b9058e4b3c02980ab041215240f5401582565424009859b0b32161c2c9834d01e2178c04e8183030a4fc412880148027004c00f84230046084423c91d10042154405281b9000a0a74313848900fe07dc00d824b0df654240a480f100664b3c0158019005a01a486290bd073a434a016c16d0a92051a015c1c901da04e200cc21300321a3c0d7814d05a603aa00fc0230036004c00f8d290866469417582e905da0edc01080a501f60b0c0c18250803f004c93c80230036004c2aa85510ab60084112801e804718cc24384770889007e128834b03a615ac23c844525561984372401baa12004c2f686130c1e156c00d86dd002a15442aa80130a82469431982ed0b4100560518005034643dc00a8075221a0b4c0b480450289006e37d8438802719f42f0801300061224a84801b0aa2156c2fc86010bda008c00f807f038a15a42ef40238036199c2a0401f800a1b743a980a3034600548879113222e43dc1df8075221a0b4c0a2401b8cfa178400195090026007c30b800500360d5c1918e35025234a40dc8247049e1e5c0a086630146068c16387ed1faa02e402990e521c2437c86b90e304d2114a00dc67d0bc2000c00d91a501661eaa00dc013003e185c00d824b048a19f42f080032a1212242d9802b0c720dfc8e58053004500ae0fb8033088a1a0c3348475091e0bac17486431d1204ac768812702ca02a4011805306e600ac016821b04a900b699786d903ea12ec085402b8e721cf43798809043e05d2011c1f7015602c40e4809b015e1f3c050401b8cfa1784001801f0026185c0118251003608a434182eb2981008e33e85e100060a74108866308ea04ac1a682c70fda049a00fc67d0bc2000c2fe85930b0e02942cd8599002619a431980050146068c09b81592222446c88a91032226443402c83a10fcd004e33e85e10006004c21c91a505d60ba433182c4803718e421b40138a8210e2007c03100090036002802f06420934ab7800d06421d1c00780c0801b1784190824d250a000c0948151001a079410582910192077c386821d0de616746598087011500360068191002500360a880310bc20c841269285000604a40ef801f003607740d78291001a1c3417f8c2e803f0544007814c803704a400780e703ce17240f7401386420934942820d0062004c5ea8533030e167404f820105ea077a009c167049a04a410680311f46077416791e2801f1784190824d250a000c09480050062006c00981dd0e8e077c00786d8803704a4190824d250a00142f0800303fe1d1c0ef81f5001f0bd400784ec80271784190824d250a000c18e8129224600f407c862f0dfe1c0c2b692630e8a) (ReplayFast.packedGroup 5 0x28017000e003400d80090002004c001800b01fa048c0c7812d27be4a1401380372231002e00d8009000e0004008800f016e002c2ad8085008a179430a915f0b9a01040de400b802202dc00d8009001e005c0068001008a457c005932b214200d400a808f02d100460018017000e003400d8009000200440cb81e5250a0bb4022802309461f2c00f80a9002a3b7c0b140038036002400b8007068a00042f082a100060064047904d06be1bfc9318803006a0de42d985cf003a039c0fc81e8803b006c00981348033005c00681970672003400b8197031e4c4c38686f300620704891816e8023006c2f0800300320082003c01b0026001c00680170042065c05c801101f9001e00d801d023203440bb8009001e00048af8007008a0412003c01b00120004007915f0bc2000c00384fd001a01140c7401d8056021c00d80090002003c0148617023200640688177001a2804942915f06120094004801b0002007401e915c8057006c0048001001e046413b40298232034400d8009001e000400c802929fd006600d8019001100a6043811901a205dc00d8009001e0034000928522be028c18483e322b6010c012d54f009608f2006c00d0013002400d4021802e03d200fd2731965003e010840f000a10e4694800d003e003c01380bb016e49ea007c119000a103c21c800d001e063c01184db017202a41a080211a52007c0148cb30dfe1bcc93180350e8e500450082ed06f200dc05e80530bfe048c156803e8047023c002400f881e008400284391a52003c00f800d016e012438686f324f606ac0e080f902dd007e006812d01ba067405b808f09b500769be87aa802f005c00d4019800217b200bc1290013003c01085e1002e000c00c8009004607ea00cc5e1003a000a004c5e1002e000c33e800f0042002200bc00f0042004c00c8017036200760d786a5036500660f7804703e5005e010801303c2005c0fb800f003a127489186ff0e061bcc3d281310f421d9c012855b00560d64019844107ee037411e84b50eba152431386310c5609ec33487570c8601f40e38459003200b400f845a804b004c0fb804d00660f0c0494017801e04ac0108025005e005c0d781ef029a0f0c16982df00f6004c06e4017805e001400986a5002d00be00781b303f600ae00981cd00470fdc01940218042003c015867d02e2001401c834900520034ab7804f05da00bc2b084fd011e014401a8191002a4ccc01195390a7d00e60158021001e19f40b880cf005e00ec1fb8038807707ec0da803b03f900e6010800f005619f40b88039003e03da017c1ff07ee0772015c5e1000600ac00981cd0052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40476 : (runProg 6 (evenMask 217) (s40476,get4 s40476 0) p40476).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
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
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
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
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h64 h72 h76 h80 h103 h108 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u100 := (R u124 (R u108 (R u76 Z2288 76) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s40476 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3879,(R Z6528 u92 92),(R u1 Z3 1)⟩,⟨Z1142,(R Z4668 u106 106),(R (R Z7633 u24 24) u92 92),Z1142⟩,⟨Z1994,(R Z5347 u112 112),Z1994,Z1994⟩,⟨Z2873,(R (R Z5709 u100 100) u103 103),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z221 65),Z4212,(R (R Z6794 u24 24) u68 68),(R u65 Z221 65)⟩,⟨Z1321,(R Z4804 u72 72),Z1321,Z1321⟩,⟨(R u109 Z2319 109),(R Z5437 u107 107),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3183,(R Z5805 u107 107),Z3183,Z3183⟩⟩,⟨⟨Z531,Z4356,Z6955,Z531⟩,⟨(R u93 Z1496 93),(R (R (R Z4878 u72 72) u103 103) u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2531 49),Z5520,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3452,(R Z6016 u68 68),Z3452,Z3452⟩⟩,⟨⟨Z970,(R Z4522 u103 103),(R (R Z7242 u74 74) u92 92),Z970⟩,⟨(R Z1761 u100 100),Z5247,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2757,Z5607,Z2757,Z2757⟩,⟨Z3649,(R Z6260 u75 75),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3990 u72 72),Z6584,(R u65 Z31 65)⟩,⟨Z1174,(R Z4702 u112 112),(R Z7665 u24 24),Z1174⟩,⟨Z2039,(R Z5373 u100 100),Z2039,Z2039⟩,⟨(R u113 Z2934 113),(R Z5730 u103 103),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4250,(R (R Z6821 u24 24) u68 68),(R Z296 u72 72)⟩,⟨Z1360,(R (R Z4821 u72 72) u112 112),Z1360,Z1360⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5457 u106 106),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u64 Z3266 64),(R (R Z5830 u103 103) u112 112),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R Z750 u13 13),(R Z4402 u112 112),(R Z6987 u92 92),(R Z750 u13 13)⟩,⟨(R u93 Z1528 93),(R Z4899 u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2579 49),(R Z5537 u112 112),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3500,Z6064,Z3500,Z3500⟩⟩,⟨⟨Z1004,Z4550,(R Z7365 u75 75),Z1004⟩,⟨Z1824,Z5267,Z1824,Z1824⟩,⟨Z2778,(R Z5631 u103 103),Z2778,Z2778⟩,⟨Z3710,Z6388,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4015 u72 72),Z6668,(R u65 Z71 65)⟩,⟨Z1231,(R Z4768 u72 72),Z7771,Z1231⟩,⟨(R u45 Z2084 45),(R (R Z5392 u103 103) u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2997 u106 106),(R (R Z5753 u100 100) u103 103),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z321,(R Z4284 u103 103),(R Z6850 u68 68),Z321⟩,⟨(R (R Z1407 u75 75) u92 92),(R Z4840 u72 72),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R (R (R Z2433 u103 103) u107 107) u112 112),Z5477,(R (R (R Z2433 u103 103) u107 107) u112 112),(R (R (R Z2433 u103 103) u107 107) u112 112)⟩,⟨Z3319,(R (R Z5856 u107 107) u112 112),Z3319,Z3319⟩⟩,⟨⟨Z898,Z4435,(R Z7084 u92 92),Z898⟩,⟨(R u29 Z1569 29),Z5210,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2626,Z5558,Z2626,Z2626⟩,⟨Z3543,Z6120,Z3543,Z3543⟩⟩,⟨⟨Z1042,(R Z4591 u103 103),(R Z7514 u92 92),Z1042⟩,⟨Z1937,(R Z5290 u103 103),Z1937,Z1937⟩,⟨Z2806,(R Z5657 u107 107),Z2806,Z2806⟩,⟨Z3763,Z6444,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R Z4042 u72 72),(R (R Z6732 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R u29 Z1261 29),(R Z4786 u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2215,Z5417,Z2215,Z2215⟩,⟨(R u124 Z3080 124),(R (R Z5782 u100 100) u112 112),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4328,Z6892,(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1474 29),(R Z4858 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2513 113),(R Z5497 u107 107),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3359,(R Z5978 u68 68),Z3359,Z3359⟩⟩,⟨⟨Z933,(R Z4476 u100 100),(R Z7112 u24 24),Z933⟩,⟨Z1659,(R Z5227 u103 103),Z1659,Z1659⟩,⟨(R u49 Z2694 49),(R Z5577 u112 112),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3596,(R (R Z6188 u24 24) u74 74),Z3596,Z3596⟩⟩,⟨⟨(R Z1118 u24 24),(R (R Z4627 u103 103) u107 107),Z7559,(R Z1118 u24 24)⟩,⟨Z1967,(R Z5317 u100 100),Z1967,Z1967⟩,⟨Z2840,(R Z5683 u103 103),Z2840,Z2840⟩,⟨Z3824,(R Z6482 u24 24),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3884,Z6540,(R u65 Z19 65)⟩,⟨Z1146,(R (R Z4675 u107 107) u112 112),(R (R Z7638 u24 24) u92 92),Z1146⟩,⟨Z2001,Z5354,Z2001,Z2001⟩,⟨Z2882,(R Z5716 u100 100),Z2882,Z2882⟩⟩,⟨⟨(R u14 Z249 14),(R Z4224 u103 103),(R Z6801 u68 68),(R u14 Z249 14)⟩,⟨Z1328,(R (R Z4808 u72 72) u112 112),Z1328,Z1328⟩,⟨(R u109 Z2325 109),Z5442,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3208 u128 128),(R Z5810 u112 112),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4366,Z6963,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1500,(R (R (R Z4883 u72 72) u106 106) u107 107),Z1500,Z1500⟩,⟨(R u113 Z2551 113),(R Z5524 u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3458,Z6032,Z3458,Z3458⟩⟩,⟨⟨Z984,(R Z4528 u106 106),(R (R Z7320 u24 24) u75 75),Z984⟩,⟨Z1773,(R Z5253 u112 112),Z1773,Z1773⟩,⟨Z2763,(R (R Z5612 u100 100) u112 112),Z2763,Z2763⟩,⟨Z3671,(R Z6276 u75 75),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3996 u72 72),Z6606,(R u1 Z36 1)⟩,⟨Z1181,(R Z4706 u112 112),(R Z7691 u92 92),Z1181⟩,⟨Z2044,(R Z5378 u100 100),Z2044,Z2044⟩,⟨Z2953,(R Z5736 u106 106),Z2953,Z2953⟩⟩,⟨⟨Z300,Z4256,(R (R Z6826 u24 24) u68 68),Z300⟩,⟨Z1368,(R Z4826 u72 72),Z1368,Z1368⟩,⟨Z2382,Z5462,Z2382,Z2382⟩,⟨(R u64 Z3273 64),(R Z5837 u103 103),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4408,Z7010,(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1535 93),Z5194,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2590 49),(R Z5542 u100 100),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3512,Z6072,Z3512,Z3512⟩⟩,⟨⟨(R Z1012 u24 24),(R Z4556 u100 100),(R Z7489 u24 24),(R Z1012 u24 24)⟩,⟨Z1831,(R Z5275 u100 100),Z1831,Z1831⟩,⟨Z2782,(R Z5639 u107 107),Z2782,Z2782⟩,⟨Z3719,(R Z6407 u92 92),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4022 u72 72) u106 106),Z6680,(R u1 Z90 1)⟩,⟨Z1238,(R Z4772 u72 72),Z7803,Z1238⟩,⟨Z2156,(R (R Z5398 u106 106) u112 112),Z2156,Z2156⟩,⟨Z3017,(R Z5759 u100 100),Z3017,Z3017⟩⟩,⟨⟨Z343,(R Z4296 u112 112),(R Z6858 u68 68),Z343⟩,⟨(R (R Z1411 u75 75) u92 92),(R (R Z4844 u72 72) u112 112),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u49 Z2492 49),(R (R Z5482 u103 103) u107 107),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3325,(R Z5864 u112 112),Z3325,Z3325⟩⟩,⟨⟨Z906,(R Z4447 u107 107),Z7092,Z906⟩,⟨(R u93 Z1583 93),(R Z5214 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2651,(R Z5562 u103 103),Z2651,Z2651⟩,⟨Z3572,Z6132,Z3572,Z3572⟩⟩,⟨⟨Z1065,(R Z4602 u112 112),(R Z7519 u92 92),Z1065⟩,⟨Z1946,(R Z5296 u106 106),Z1946,Z1946⟩,⟨Z2817,(R (R Z5666 u100 100) u107 107),Z2817,Z2817⟩,⟨Z3769,(R Z6454 u24 24),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z160,(R Z4047 u72 72),(R (R Z6737 u68 68) u92 92),Z160⟩,⟨(R u93 Z1286 93),(R Z4790 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2300 45),Z5422,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R Z5790 u103 103) u107 107),(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩,⟨⟨(R u1 Z415 1),Z4336,(R (R Z6905 u24 24) u74 74),(R u1 Z415 1)⟩,⟨(R u93 Z1484 93),(R (R Z4864 u72 72) u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2517 113),(R Z5502 u112 112),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3384,(R (R Z5986 u68 68) u92 92),Z3384,Z3384⟩⟩,⟨⟨Z942,(R Z4491 u107 107),(R Z7122 u92 92),Z942⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5231,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2720 113),Z5583,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3616,(R Z6204 u74 74),Z3616,Z3616⟩⟩,⟨⟨Z1122,(R Z4635 u103 103),(R Z7573 u24 24),Z1122⟩,⟨Z1973,Z5328,Z1973,Z1973⟩,⟨(R u64 Z2845 64),(R Z5691 u106 106),(R u64 Z2845 64),(R u64 Z2845 64)⟩,⟨Z3850,(R Z6496 u92 92),Z3850,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3889,Z6552,(R u65 Z23 65)⟩,⟨Z1164,(R Z4687 u107 107),(R Z7643 u24 24),Z1164⟩,⟨Z2031,Z5362,Z2031,Z2031⟩,⟨Z2889,(R Z5720 u112 112),Z2889,Z2889⟩⟩,⟨⟨(R u14 Z262 14),(R Z4234 u112 112),(R Z6809 u68 68),(R u14 Z262 14)⟩,⟨Z1342,(R Z4813 u72 72),Z1342,Z1342⟩,⟨(R u45 Z2330 45),(R Z5447 u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3219 64),(R (R Z5819 u103 103) u106 106),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4371,(R Z6973 u24 24),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1504 29),(R (R Z4888 u72 72) u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2555 113),Z5528,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3464,Z6048,Z3464,Z3464⟩⟩,⟨⟨Z989,(R Z4535 u112 112),(R (R Z7334 u24 24) u75 75),Z989⟩,⟨(R (R (R Z1812 u100 100) u103 103) u107 107),(R Z5258 u100 100),(R (R (R Z1812 u100 100) u103 103) u107 107),(R (R (R Z1812 u100 100) u103 103) u107 107)⟩,⟨Z2770,(R Z5620 u112 112),Z2770,Z2770⟩,⟨Z3682,Z6352,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4002 u72 72),Z6616,(R u1 Z40 1)⟩,⟨Z1195,Z4715,Z7733,Z1195⟩,⟨Z2048,(R Z5383 u106 106),Z2048,Z2048⟩,⟨Z2966,(R Z5741 u107 107),Z2966,Z2966⟩⟩,⟨⟨Z306,Z4270,(R (R Z6833 u68 68) u92 92),Z306⟩,⟨Z1375,(R (R Z4830 u72 72) u103 103),Z1375,Z1375⟩,⟨(R u45 Z2386 45),(R (R Z5468 u100 100) u112 112),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3280 64),(R (R Z5843 u106 106) u112 112),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4418,(R Z7055 u75 75),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1555 29),(R Z5200 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2604 113),(R Z5549 u100 100),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3528,Z6082,Z3528,Z3528⟩⟩,⟨⟨Z1022,(R (R Z4568 u100 100) u107 107),Z7496,Z1022⟩,⟨(R u45 Z1885 45),(R Z5279 u107 107),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2786,(R Z5645 u112 112),Z2786,Z2786⟩,⟨Z3737,Z6416,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4027 u72 72) u107 107),Z6692,(R u1 Z100 1)⟩,⟨(R Z1248 u72 72),(R (R Z4776 u72 72) u103 103),Z7846,(R Z1248 u72 72)⟩,⟨Z2161,(R (R Z5403 u107 107) u112 112),Z2161,Z2161⟩,⟨(R u124 Z3026 124),(R (R Z5766 u100 100) u103 103),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4310,(R Z6871 u68 68),(R (R Z350 u72 72) u103 103)⟩,⟨Z1418,(R (R Z4849 u72 72) u100 100),Z1418,Z1418⟩,⟨(R u49 Z2505 49),(R Z5487 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3335,Z5935,Z3335,Z3335⟩⟩,⟨⟨Z922,(R Z4452 u112 112),Z7101,Z922⟩,⟨(R u93 Z1593 93),Z5218,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u124 Z2659 124),(R (R Z5567 u106 106) u112 112),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3582,Z6148,Z3582,Z3582⟩⟩,⟨⟨(R u93 Z1082 93),Z4607,Z7540,(R u93 Z1082 93)⟩,⟨Z1950,(R Z5301 u107 107),Z1950,Z1950⟩,⟨Z2828,(R Z5671 u100 100),Z2828,Z2828⟩,⟨Z3794,(R Z6462 u24 24),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4194,(R Z6743 u68 68),(R Z165 u12 12)⟩,⟨(R u93 Z1299 93),(R (R Z4794 u72 72) u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2306 45),(R Z5426 u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z5795 u103 103),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4343 u106 106),(R (R Z6920 u24 24) u75 75),(R u14 Z465 14)⟩,⟨(R u93 Z1488 93),(R (R Z4869 u72 72) u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2522,Z5509,Z2522,Z2522⟩,⟨Z3395,(R Z5996 u68 68),Z3395,Z3395⟩⟩,⟨⟨Z954,(R Z4496 u112 112),Z7129,Z954⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5238,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2742,(R Z5593 u112 112),Z2742,Z2742⟩,⟨Z3620,(R Z6216 u74 74),Z3620,Z3620⟩⟩,⟨⟨Z1133,(R Z4644 u103 103),(R Z7580 u92 92),Z1133⟩,⟨Z1978,(R Z5332 u103 103),Z1978,Z1978⟩,⟨Z2852,(R Z5697 u107 107),Z2852,Z2852⟩,⟨Z3857,(R Z6504 u92 92),Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3983 u72 72),Z6572,(R u65 Z27 65)⟩,⟨(R Z1170 u24 24),(R Z4694 u112 112),(R Z7654 u24 24),(R Z1170 u24 24)⟩,⟨Z2035,(R Z5367 u107 107),Z2035,Z2035⟩,⟨(R u49 Z2895 49),(R (R Z5725 u103 103) u106 106),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z283,Z4240,(R Z6815 u68 68),Z283⟩,⟨(R (R Z1356 u74 74) u92 92),(R Z4817 u72 72),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u45 Z2334 45),Z5452,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3259 u128 128),(R (R Z5824 u103 103) u107 107),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z724,(R Z4390 u103 103),(R Z6978 u24 24),Z724⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z4893 u72 72) u107 107),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2575,Z5533,Z2575,Z2575⟩,⟨Z3489,(R Z6056 u24 24),Z3489,Z3489⟩⟩,⟨⟨Z997,Z4540,(R (R Z7350 u75 75) u92 92),Z997⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5262 u107 107),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2774,(R (R Z5626 u103 103) u107 107),Z2774,Z2774⟩,⟨Z3690,Z6367,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4008 u72 72),Z6656,(R u1 Z44 1)⟩,⟨Z1199,Z4720,Z7743,Z1199⟩,⟨(R (R (R (R Z2078 u72 72) u100 100) u103 103) u112 112),Z5388,(R (R (R (R Z2078 u72 72) u100 100) u103 103) u112 112),(R (R (R (R Z2078 u72 72) u100 100) u103 103) u112 112)⟩,⟨(R u124 Z2983 124),(R Z5746 u112 112),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z310,Z4277,(R Z6842 u68 68),Z310⟩,⟨Z1383,(R Z4836 u72 72),Z1383,Z1383⟩,⟨(R u45 Z2396 45),(R Z5473 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u64 (R Z3289 u60 60) 64),(R Z5849 u106 106),(R u64 (R Z3289 u60 60) 64),(R u64 (R Z3289 u60 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4423,(R Z7060 u75 75),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1565 29),Z5206,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2614 113),(R Z5553 u107 107),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3538,(R Z6108 u75 75),Z3538,Z3538⟩⟩,⟨⟨(R Z1038 u68 68),(R Z4584 u100 100),(R Z7506 u24 24),(R Z1038 u68 68)⟩,⟨(R u109 Z1906 109),Z5284,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2797,Z5652,Z2797,Z2797⟩,⟨Z3758,Z6430,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4032 u72 72) u112 112),(R (R Z6714 u68 68) u74 74),(R u1 Z104 1)⟩,⟨(R Z1253 u72 72),(R Z4780 u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2210 u44 44),(R Z5408 u112 112),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3034 124),(R (R Z5777 u100 100) u107 107),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z357,Z4318,Z6887,Z357⟩,⟨(R (R Z1439 u12 12) u60 60),(R (R Z4853 u72 72) u107 107),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u113 Z2509 113),(R Z5492 u106 106),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3351,(R Z5960 u68 68),Z3351,Z3351⟩⟩,⟨⟨Z927,Z4468,(R (R Z7107 u24 24) u92 92),Z927⟩,⟨(R (R Z1627 u16 16) u24 24),Z5223,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u124 Z2669 124),(R (R Z5572 u107 107) u112 112),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3591,Z6158,Z3591,Z3591⟩⟩,⟨⟨Z1101,Z4619,Z7544,Z1101⟩,⟨Z1963,(R Z5306 u112 112),Z1963,Z1963⟩,⟨(R Z2836 u103 103),Z5676,(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3800,(R Z6474 u24 24),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4202,(R (R Z6766 u68 68) u75 75),(R u1 Z195 1)⟩,⟨Z1310,(R Z4800 u72 72),Z1310,Z1310⟩,⟨(R u109 Z2315 109),Z5431,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z5800 u106 106),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4351 u112 112),(R Z6948 u92 92),(R u14 Z478 14)⟩,⟨(R u93 Z1492 93),(R Z4874 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2526 49),(R Z5515 u107 107),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3424,(R Z6008 u68 68),Z3424,Z3424⟩⟩,⟨⟨Z962,Z4510,(R (R Z7204 u74 74) u92 92),Z962⟩,⟨Z1734,(R Z5242 u112 112),Z1734,Z1734⟩,⟨Z2752,(R Z5602 u107 107),Z2752,Z2752⟩,⟨Z3641,(R (R Z6246 u24 24) u75 75),Z3641,Z3641⟩⟩,⟨⟨Z1137,(R (R Z4654 u106 106) u112 112),(R Z7585 u92 92),Z1137⟩,⟨Z1984,Z5339,Z1984,Z1984⟩,⟨Z2867,Z5703,Z2867,Z2867⟩,⟨Z3873,(R Z6516 u92 92),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3880,Z6535,(R u1 Z10 1)⟩,⟨Z1143,(R Z4671 u106 106),(R (R Z7634 u24 24) u92 92),Z1143⟩,⟨Z1996,Z5350,Z1996,Z1996⟩,⟨Z2876,(R (R Z5712 u100 100) u112 112),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z232 65),(R Z4216 u100 100),(R (R Z6795 u68 68) u92 92),(R u65 Z232 65)⟩,⟨Z1322,(R (R Z4805 u72 72) u103 103),Z1322,Z1322⟩,⟨(R u109 Z2320 109),(R Z5438 u112 112),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3205 u128 128),(R Z5806 u107 107),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z532,Z4362,(R Z6959 u24 24),Z532⟩,⟨(R u93 Z1497 93),(R (R Z4879 u72 72) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2532 49),Z5521,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3454,(R Z6020 u68 68),Z3454,Z3454⟩⟩,⟨⟨Z971,(R Z4523 u103 103),(R Z7285 u74 74),Z971⟩,⟨(R (R Z1762 u100 100) u106 106),Z5249,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2758,(R (R Z5609 u100 100) u103 103),Z2758,Z2758⟩,⟨Z3651,(R Z6264 u75 75),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3991 u72 72),Z6588,(R u65 Z32 65)⟩,⟨Z1178,(R Z4703 u112 112),(R Z7674 u24 24),Z1178⟩,⟨Z2040,(R (R Z5374 u100 100) u103 103),Z2040,Z2040⟩,⟨(R u113 Z2939 113),(R Z5731 u103 103),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4251,(R (R Z6823 u24 24) u68 68),(R (R Z297 u72 72) u78 78)⟩,⟨Z1362,(R Z4822 u72 72),Z1362,Z1362⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5458 u107 107),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u64 Z3267 64),(R (R Z5831 u103 103) u112 112),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4403 u112 112),(R Z6989 u92 92),(R u80 Z758 80)⟩,⟨(R u93 Z1530 93),(R Z4900 u72 72),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2587 49),Z5538,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3503,Z6068,Z3503,Z3503⟩⟩,⟨⟨Z1005,Z4551,(R Z7366 u75 75),Z1005⟩,⟨Z1825,(R Z5268 u100 100),Z1825,Z1825⟩,⟨Z2779,(R (R Z5633 u106 106) u112 112),Z2779,Z2779⟩,⟨Z3715,(R Z6402 u24 24),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R Z4016 u72 72),Z6674,(R (R Z87 u68 68) u74 74)⟩,⟨Z1232,(R Z4769 u72 72),Z7783,Z1232⟩,⟨(R u45 Z2090 45),(R Z5393 u103 103),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2999,(R (R Z5754 u100 100) u106 106),Z2999,Z2999⟩⟩,⟨⟨Z322,(R Z4293 u112 112),(R Z6852 u68 68),Z322⟩,⟨(R Z1408 u92 92),(R (R Z4841 u72 72) u103 103),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5479,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3320,(R Z5858 u107 107),Z3320,Z3320⟩⟩,⟨⟨Z900,(R Z4439 u103 103),Z7087,Z900⟩,⟨(R u93 Z1580 93),Z5211,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2628,(R (R Z5559 u103 103) u106 106),Z2628,Z2628⟩,⟨Z3564,(R Z6122 u24 24),Z3564,Z3564⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4592 u103 103),(R Z7516 u92 92),(R u29 Z1044 29)⟩,⟨Z1940,(R Z5291 u103 103),Z1940,Z1940⟩,⟨Z2807,(R Z5658 u112 112),Z2807,Z2807⟩,⟨Z3764,(R (R Z6450 u24 24) u92 92),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z147,(R Z4043 u72 72),(R Z6734 u68 68),Z147⟩,⟨(R u29 Z1266 29),(R Z4787 u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2297 45),Z5418,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R Z5784 u100 100),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4332 u100 100),Z6895,(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1476 29),(R (R Z4859 u72 72) u100 100),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2514 113),(R Z5498 u107 107),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3361,(R Z5980 u68 68),Z3361,Z3361⟩⟩,⟨⟨Z934,(R Z4483 u103 103),(R Z7115 u24 24),Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5228 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2700 49),(R Z5579 u112 112),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3613,(R (R Z6190 u74 74) u92 92),Z3613,Z3613⟩⟩,⟨⟨(R Z1119 u24 24),(R (R Z4628 u103 103) u107 107),(R (R Z7567 u24 24) u92 92),(R Z1119 u24 24)⟩,⟨Z1969,Z5318,Z1969,Z1969⟩,⟨Z2841,(R Z5685 u103 103),Z2841,Z2841⟩,⟨Z3825,(R Z6484 u24 24),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,Z6546,(R u65 Z20 65)⟩,⟨Z1147,(R (R Z4676 u107 107) u112 112),(R (R Z7639 u24 24) u92 92),Z1147⟩,⟨Z2002,(R Z5356 u106 106),Z2002,Z2002⟩,⟨Z2885,(R Z5717 u103 103),Z2885,Z2885⟩⟩,⟨⟨(R u14 Z255 14),(R Z4227 u106 106),(R Z6803 u68 68),(R u14 Z255 14)⟩,⟨Z1329,(R Z4809 u72 72),Z1329,Z1329⟩,⟨(R u109 Z2326 109),Z5443,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3209,Z5813,Z3209,Z3209⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4367,Z6967,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),(R (R (R Z4884 u72 72) u106 106) u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2552 113),(R Z5525 u106 106),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3460,(R Z6035 u74 74),Z3460,Z3460⟩⟩,⟨⟨Z985,(R Z4531 u107 107),(R Z7323 u75 75),Z985⟩,⟨Z1787,Z5254,Z1787,Z1787⟩,⟨Z2764,(R Z5615 u100 100),Z2764,Z2764⟩,⟨Z3672,(R Z6280 u75 75),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3998 u72 72),Z6608,(R u1 Z37 1)⟩,⟨Z1184,(R Z4707 u112 112),(R Z7699 u92 92),Z1184⟩,⟨Z2045,(R Z5380 u100 100),Z2045,Z2045⟩,⟨Z2956,(R Z5737 u106 106),Z2956,Z2956⟩⟩,⟨⟨Z302,Z4258,(R (R Z6829 u68 68) u92 92),Z302⟩,⟨Z1369,(R Z4827 u72 72),Z1369,Z1369⟩,⟨(R u45 Z2383 45),Z5463,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3274 64),(R (R (R Z5838 u106 106) u107 107) u112 112),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u112 112),Z4414,Z7011,(R (R u80 (R (R Z827 u72 72) u78 78) 80) u112 112)⟩,⟨(R Z1552 u78 78),Z5196,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2591 49),(R (R Z5545 u100 100) u107 107),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3521,Z6078,Z3521,Z3521⟩⟩,⟨⟨(R Z1014 u24 24),(R (R Z4558 u100 100) u103 103),(R Z7490 u92 92),(R Z1014 u24 24)⟩,⟨Z1834,(R Z5276 u100 100),Z1834,Z1834⟩,⟨Z2783,(R Z5641 u107 107),Z2783,Z2783⟩,⟨Z3724,(R Z6408 u92 92),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4023 u72 72) u106 106),Z6682,(R u1 Z91 1)⟩,⟨Z1240,(R Z4773 u72 72),Z7810,Z1240⟩,⟨(R Z2157 u44 44),(R Z5399 u106 106),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3018,(R Z5760 u100 100),Z3018,Z3018⟩⟩,⟨⟨(R Z347 u72 72),Z4298,(R Z6861 u68 68),(R Z347 u72 72)⟩,⟨(R Z1412 u75 75),(R Z4845 u72 72),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u49 Z2493 49),(R (R Z5483 u103 103) u112 112),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3327,(R Z5865 u112 112),Z3327,Z3327⟩⟩,⟨⟨Z907,(R Z4449 u112 112),(R Z7095 u24 24),Z907⟩,⟨(R u93 Z1590 93),(R Z5215 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2652 u60 60),(R Z5564 u103 103),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3575,Z6138,Z3575,Z3575⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4603 u112 112),Z7523,(R u93 Z1070 93)⟩,⟨Z1947,(R Z5297 u106 106),Z1947,Z1947⟩,⟨Z2818,(R (R Z5667 u100 100) u112 112),Z2818,Z2818⟩,⟨Z3773,(R Z6456 u24 24),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4048 u72 72),(R Z6738 u68 68),(R Z162 u12 12)⟩,⟨(R u93 Z1287 93),(R (R Z4791 u72 72) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2302 45),(R Z5423 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3105,(R (R Z5791 u103 103) u112 112),Z3105,Z3105⟩⟩,⟨⟨(R u1 Z420 1),(R Z4338 u103 103),(R (R Z6906 u74 74) u92 92),(R u1 Z420 1)⟩,⟨(R u93 Z1485 93),(R (R Z4866 u72 72) u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2518 113),Z5504,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3385,(R (R Z5988 u68 68) u92 92),Z3385,Z3385⟩⟩,⟨⟨Z944,(R Z4492 u107 107),(R Z7123 u92 92),Z944⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5233,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2731,Z5586,Z2731,Z2731⟩,⟨Z3617,(R Z6210 u74 74),Z3617,Z3617⟩⟩,⟨⟨Z1124,(R Z4636 u103 103),(R Z7575 u24 24),Z1124⟩,⟨Z1974,Z5329,Z1974,Z1974⟩,⟨Z2846,(R (R Z5693 u107 107) u112 112),Z2846,Z2846⟩,⟨Z3854,(R Z6500 u92 92),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3892,Z6556,(R u65 Z24 65)⟩,⟨Z1166,(R Z4688 u107 107),(R Z7644 u24 24),Z1166⟩,⟨Z2032,(R Z5363 u100 100),Z2032,Z2032⟩,⟨(R Z2890 u128 128),Z5721,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z263,(R Z4235 u112 112),(R Z6810 u68 68),Z263⟩,⟨Z1351,(R Z4814 u72 72),Z1351,Z1351⟩,⟨(R u45 Z2331 45),(R Z5448 u107 107),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3237,(R (R Z5821 u103 103) u106 106),Z3237,Z3237⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4378,(R Z6974 u24 24),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1505 29),(R (R (R Z4889 u72 72) u107 107) u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2556 113),Z5530,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3465,Z6052,Z3465,Z3465⟩⟩,⟨⟨Z991,(R Z4536 u112 112),(R (R Z7335 u24 24) u75 75),Z991⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z5259,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨Z2771,Z5621,Z2771,Z2771⟩,⟨Z3684,(R Z6354 u24 24),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4003 u72 72),Z6620,(R u1 Z41 1)⟩,⟨Z1196,Z4716,Z7735,Z1196⟩,⟨Z2049,(R Z5384 u107 107),Z2049,Z2049⟩,⟨(R u124 Z2973 124),(R Z5742 u107 107),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z307,Z4272,(R (R Z6834 u68 68) u92 92),Z307⟩,⟨Z1380,(R (R Z4832 u72 72) u107 107),Z1380,Z1380⟩,⟨(R u45 Z2393 45),(R Z5469 u100 100),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3284 64),(R (R Z5845 u106 106) u112 112),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4419,(R (R Z7056 u24 24) u75 75),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1556 29),(R Z5202 u107 107),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2605 113),(R Z5550 u100 100),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3531,Z6084,Z3531,Z3531⟩⟩,⟨⟨Z1028,(R (R Z4572 u100 100) u112 112),Z7498,Z1028⟩,⟨(R u45 Z1886 45),(R Z5280 u112 112),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2787,(R Z5646 u112 112),Z2787,Z2787⟩,⟨Z3738,Z6420,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4028 u72 72) u107 107),Z6696,(R u1 Z101 1)⟩,⟨(R Z1250 u72 72),(R (R Z4777 u72 72) u106 106),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2205,(R Z5404 u107 107),Z2205,Z2205⟩,⟨(R u124 Z3029 124),(R (R Z5767 u100 100) u103 103),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4312,(R Z6872 u68 68),(R (R Z351 u72 72) u103 103)⟩,⟨Z1424,(R Z4850 u72 72),Z1424,Z1424⟩,⟨(R u113 Z2506 113),(R (R Z5488 u106 106) u107 107),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3337,(R Z5954 u68 68),Z3337,Z3337⟩⟩,⟨⟨Z923,Z4455,Z7102,Z923⟩,⟨(R u93 Z1594 93),Z5220,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u124 Z2663 124),(R Z5568 u106 106),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3585,Z6150,Z3585,Z3585⟩⟩,⟨⟨(R u93 Z1083 93),Z4608,Z7541,(R u93 Z1083 93)⟩,⟨Z1953,(R Z5302 u107 107),Z1953,Z1953⟩,⟨Z2831,(R Z5672 u103 103),Z2831,Z2831⟩,⟨Z3795,(R Z6464 u24 24),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4196,(R Z6744 u68 68),(R Z166 u12 12)⟩,⟨Z1304,(R Z4795 u72 72),Z1304,Z1304⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5427,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z5796 u106 106) u107 107),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u14 Z466 14),(R Z4348 u107 107),(R Z6924 u75 75),(R u14 Z466 14)⟩,⟨(R u93 Z1489 93),(R (R Z4870 u72 72) u107 107),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2523 49),Z5510,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3397,(R Z5998 u68 68),Z3397,Z3397⟩⟩,⟨⟨Z957,Z4499,Z7137,Z957⟩,⟨Z1712,(R Z5239 u103 103),Z1712,Z1712⟩,⟨Z2748,Z5596,Z2748,Z2748⟩,⟨Z3632,(R Z6224 u74 74),Z3632,Z3632⟩⟩,⟨⟨Z1134,(R Z4646 u103 103),(R Z7582 u92 92),Z1134⟩,⟨Z1980,(R Z5334 u107 107),Z1980,Z1980⟩,⟨(R u64 Z2854 64),(R Z5698 u112 112),(R u64 Z2854 64),(R u64 Z2854 64)⟩,⟨Z3861,(R Z6510 u92 92),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3984 u72 72),Z6579,(R u65 Z28 65)⟩,⟨(R Z1171 u24 24),(R Z4695 u112 112),(R Z7661 u24 24),(R Z1171 u24 24)⟩,⟨Z2036,(R Z5368 u112 112),Z2036,Z2036⟩,⟨(R u113 Z2921 113),(R (R Z5726 u103 103) u107 107),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z292,Z4246,(R (R (R Z6818 u24 24) u68 68) u92 92),Z292⟩,⟨(R (R Z1357 u74 74) u92 92),(R (R Z4818 u72 72) u103 103),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u45 Z2335 45),(R Z5454 u100 100),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3260 u128 128),(R (R Z5826 u103 103) u107 107),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4392 u103 103),(R Z6980 u24 24),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z4894 u72 72) u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2576 49),(R Z5534 u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3495,(R Z6058 u92 92),Z3495,Z3495⟩⟩,⟨⟨Z998,Z4546,(R Z7353 u75 75),Z998⟩,⟨Z1819,(R Z5263 u112 112),Z1819,Z1819⟩,⟨Z2775,(R (R Z5627 u103 103) u112 112),Z2775,Z2775⟩,⟨Z3691,Z6372,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4009 u72 72) u100 100),Z6658,(R u1 Z45 1)⟩,⟨Z1200,Z4730,Z7755,Z1200⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),Z5389,(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨(R u124 Z2985 124),Z5748,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z314,Z4278,(R Z6844 u68 68),Z314⟩,⟨Z1386,(R Z4837 u72 72),Z1386,Z1386⟩,⟨(R u45 Z2397 45),(R Z5474 u106 106),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 (R Z3290 u60 60) 64),(R Z5852 u106 106),(R u64 (R Z3290 u60 60) 64),(R u64 (R Z3290 u60 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4426,(R Z7062 u75 75),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1566 29),Z5207,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2615 113),(R Z5554 u112 112),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3539,Z6114,Z3539,Z3539⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R Z4588 u100 100),(R Z7507 u24 24),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1924,(R (R Z5286 u103 103) u107 107),Z1924,Z1924⟩,⟨Z2802,(R Z5653 u100 100),Z2802,Z2802⟩,⟨Z3759,Z6432,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4034 u72 72),(R Z6718 u68 68),(R u65 Z126 65)⟩,⟨Z1254,(R Z4782 u72 72),Z1254,Z1254⟩,⟨(R Z2211 u44 44),(R Z5410 u112 112),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3038,(R (R Z5778 u100 100) u107 107),Z3038,Z3038⟩⟩,⟨⟨Z360,Z4319,Z6888,Z360⟩,⟨(R u29 Z1469 29),(R (R Z4854 u72 72) u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2510 113),(R Z5493 u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3352,(R (R Z5964 u68 68) u74 74),Z3352,Z3352⟩⟩,⟨⟨Z930,Z4470,(R Z7108 u24 24),Z930⟩,⟨(R u80 Z1640 80),Z5224,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u124 Z2672 124),(R Z5573 u107 107),(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3593,(R Z6184 u74 74),Z3593,Z3593⟩⟩,⟨⟨Z1114,Z4620,Z7552,Z1114⟩,⟨Z1964,Z5308,Z1964,Z1964⟩,⟨(R Z2837 u103 103),Z5678,(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3811,(R Z6476 u24 24),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4203,(R (R Z6770 u68 68) u75 75),(R u1 Z201 1)⟩,⟨Z1311,(R Z4801 u72 72),Z1311,Z1311⟩,⟨(R u109 Z2316 109),Z5432,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z5801 u106 106),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z524,(R Z4352 u112 112),Z6950,Z524⟩,⟨(R u93 Z1493 93),(R Z4875 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2528 49),(R Z5516 u112 112),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3427,(R Z6010 u68 68),Z3427,Z3427⟩⟩,⟨⟨Z967,(R Z4516 u100 100),(R Z7207 u74 74),Z967⟩,⟨Z1735,Z5243,Z1735,Z1735⟩,⟨Z2753,(R Z5603 u112 112),Z2753,Z2753⟩,⟨Z3642,(R (R Z6248 u24 24) u75 75),Z3642,Z3642⟩⟩,⟨⟨Z1138,(R (R Z4655 u106 106) u112 112),Z7618,Z1138⟩,⟨Z1987,Z5341,Z1987,Z1987⟩,⟨Z2869,Z5704,Z2869,Z2869⟩,⟨Z3874,(R Z6518 u92 92),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3881,Z6536,(R u1 Z11 1)⟩,⟨Z1144,(R Z4672 u106 106),(R (R Z7635 u24 24) u92 92),Z1144⟩,⟨Z1998,Z5351,Z1998,Z1998⟩,⟨Z2878,(R Z5713 u100 100),Z2878,Z2878⟩⟩,⟨⟨Z244,(R Z4222 u103 103),(R Z6798 u68 68),Z244⟩,⟨Z1323,(R (R Z4806 u72 72) u106 106),Z1323,Z1323⟩,⟨(R u109 Z2321 109),Z5439,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3206 u128 128),(R Z5807 u112 112),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z533 u12 12),Z4363,(R Z6960 u92 92),(R Z533 u12 12)⟩,⟨(R u93 Z1498 93),(R (R Z4881 u72 72) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2549 113),(R Z5522 u100 100),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3455,(R Z6024 u68 68),Z3455,Z3455⟩⟩,⟨⟨Z980,(R Z4524 u103 103),(R Z7311 u75 75),Z980⟩,⟨(R Z1763 u106 106),(R Z5250 u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2760,(R (R Z5610 u100 100) u106 106),Z2760,Z2760⟩,⟨Z3665,(R Z6272 u75 75),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3992 u72 72),Z6592,(R u65 Z34 65)⟩,⟨Z1179,(R Z4704 u112 112),(R Z7680 u24 24),Z1179⟩,⟨Z2041,(R (R Z5375 u100 100) u106 106),Z2041,Z2041⟩,⟨Z2942,(R (R Z5733 u106 106) u112 112),Z2942,Z2942⟩⟩,⟨⟨(R Z298 u78 78),Z4252,(R (R Z6824 u24 24) u68 68),(R Z298 u78 78)⟩,⟨Z1363,(R Z4824 u72 72),Z1363,Z1363⟩,⟨(R u109 Z2363 109),(R Z5459 u112 112),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3268 64),(R Z5833 u103 103),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u80 Z759 80),(R Z4404 u112 112),(R Z6990 u92 92),(R u80 Z759 80)⟩,⟨(R u93 Z1531 93),(R Z4903 u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2588 49),Z5540,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3505,Z6070,Z3505,Z3505⟩⟩,⟨⟨Z1009,Z4552,(R Z7368 u75 75),Z1009⟩,⟨Z1828,(R (R Z5269 u100 100) u103 103),Z1828,Z1828⟩,⟨Z2780,(R Z5637 u106 106),Z2780,Z2780⟩,⟨Z3716,(R Z6404 u24 24),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4018 u72 72) u103 103),Z6676,Z88⟩,⟨Z1234,(R Z4770 u72 72),Z7785,Z1234⟩,⟨(R (R Z2133 u106 106) u107 107),(R Z5395 u103 103),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨Z3012,(R (R Z5756 u100 100) u112 112),Z3012,Z3012⟩⟩,⟨⟨Z323,(R Z4294 u112 112),(R Z6854 u68 68),Z323⟩,⟨(R (R Z1409 u75 75) u92 92),(R (R Z4842 u72 72) u106 106),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u49 Z2490 49),Z5480,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3321,(R Z5859 u107 107),Z3321,Z3321⟩⟩,⟨⟨Z901,(R Z4440 u103 103),Z7089,Z901⟩,⟨(R u93 Z1581 93),(R Z5212 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2649 u60 60),(R (R Z5560 u103 103) u107 107),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3566,(R Z6123 u24 24),Z3566,Z3566⟩⟩,⟨⟨(R u29 Z1056 29),(R Z4595 u106 106),(R Z7517 u92 92),(R u29 Z1056 29)⟩,⟨Z1943,(R (R Z5293 u106 106) u112 112),Z1943,Z1943⟩,⟨Z2810,Z5659,Z2810,Z2810⟩,⟨Z3765,(R (R Z6451 u24 24) u92 92),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z148,(R Z4044 u72 72),(R Z6735 u68 68),Z148⟩,⟨(R u29 Z1267 29),(R Z4788 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2298 45),Z5419,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R Z5785 u100 100),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4334,Z6899,(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1477 29),(R (R (R Z4860 u72 72) u100 100) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2515 113),(R Z5499 u112 112),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3373,(R (R Z5982 u24 24) u68 68),Z3373,Z3373⟩⟩,⟨⟨Z936,(R Z4484 u103 103),(R Z7118 u92 92),Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5229 u107 107),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2708 113),(R Z5580 u112 112),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3614,(R (R Z6192 u74 74) u92 92),Z3614,Z3614⟩⟩,⟨⟨Z1120,(R (R Z4631 u103 103) u112 112),(R Z7570 u24 24),Z1120⟩,⟨Z1971,(R Z5319 u103 103),Z1971,Z1971⟩,⟨(R u64 Z2842 64),(R (R Z5688 u106 106) u112 112),(R u64 Z2842 64),(R u64 Z2842 64)⟩,⟨Z3829,(R Z6486 u24 24),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,Z6548,(R u65 Z21 65)⟩,⟨Z1148,(R Z4679 u107 107),(R (R Z7640 u24 24) u92 92),Z1148⟩,⟨Z2003,(R Z5358 u112 112),Z2003,Z2003⟩,⟨(R Z2887 u128 128),(R Z5718 u106 106),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u14 Z258 14),(R Z4231 u107 107),(R (R Z6806 u24 24) u68 68),(R u14 Z258 14)⟩,⟨Z1330,(R Z4811 u72 72),Z1330,Z1330⟩,⟨(R u109 Z2328 109),Z5445,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3211,Z5816,Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4368,(R (R Z6971 u24 24) u92 92),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),(R (R Z4885 u72 72) u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2553 113),(R Z5526 u107 107),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3462,(R Z6036 u74 74),Z3462,Z3462⟩⟩,⟨⟨Z986,(R Z4532 u107 107),(R Z7324 u75 75),Z986⟩,⟨Z1788,Z5256,Z1788,Z1788⟩,⟨Z2768,(R Z5616 u100 100),Z2768,Z2768⟩,⟨Z3675,(R Z6288 u75 75),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4000 u72 72),Z6610,(R u1 Z38 1)⟩,⟨Z1190,(R Z4708 u112 112),(R Z7718 u92 92),Z1190⟩,⟨Z2046,(R Z5381 u100 100),Z2046,Z2046⟩,⟨Z2964,(R (R Z5738 u107 107) u112 112),Z2964,Z2964⟩⟩,⟨⟨Z303,Z4260,(R (R Z6830 u68 68) u92 92),Z303⟩,⟨Z1370,(R (R Z4828 u72 72) u100 100),Z1370,Z1370⟩,⟨(R u45 Z2384 45),(R Z5464 u100 100),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 Z3278 64),(R (R Z5841 u106 106) u107 107),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4415,Z7029,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,Z5197,Z1553,Z1553⟩,⟨(R u113 Z2602 113),(R (R Z5546 u100 100) u112 112),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3525,Z6079,Z3525,Z3525⟩⟩,⟨⟨Z1016,(R (R Z4560 u100 100) u103 103),Z7493,Z1016⟩,⟨Z1837,(R Z5277 u103 103),Z1837,Z1837⟩,⟨Z2784,(R Z5642 u107 107),Z2784,Z2784⟩,⟨Z3733,Z6412,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4024 u72 72) u106 106),Z6683,(R u1 Z92 1)⟩,⟨Z1242,(R (R Z4774 u72 72) u100 100),Z7835,Z1242⟩,⟨(R Z2158 u44 44),(R Z5401 u106 106),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3021 u60 60),(R (R (R Z5763 u100 100) u103 103) u112 112),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4306,(R Z6869 u68 68),(R (R Z348 u72 72) u103 103)⟩,⟨Z1414,(R Z4847 u72 72),Z1414,Z1414⟩,⟨(R u49 Z2497 49),(R Z5484 u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3328,(R Z5868 u112 112),Z3328,Z3328⟩⟩,⟨⟨Z920,(R Z4450 u112 112),(R Z7096 u92 92),Z920⟩,⟨(R u93 Z1591 93),(R Z5216 u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2653 u60 60),(R Z5565 u103 103),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3577,Z6139,Z3577,Z3577⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4604 u112 112),Z7531,(R u93 Z1076 93)⟩,⟨Z1948,(R (R Z5298 u107 107) u112 112),Z1948,Z1948⟩,⟨Z2820,(R Z5668 u100 100),Z2820,Z2820⟩,⟨Z3774,(R Z6458 u24 24),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4190,(R Z6740 u68 68),(R Z163 u12 12)⟩,⟨(R u93 Z1292 93),(R (R Z4792 u72 72) u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2303 45),(R Z5424 u106 106),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z5792 u103 103),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4340 u103 103),(R Z6909 u74 74),(R u65 Z452 65)⟩,⟨(R u93 Z1486 93),(R (R Z4867 u72 72) u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2519 113),Z5505,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3392,(R Z5990 u68 68),Z3392,Z3392⟩⟩,⟨⟨Z945,(R Z4494 u112 112),(R Z7124 u92 92),Z945⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5234,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2734,Z5587,Z2734,Z2734⟩,⟨Z3618,(R Z6212 u74 74),Z3618,Z3618⟩⟩,⟨⟨Z1125,(R Z4642 u103 103),(R Z7576 u24 24),Z1125⟩,⟨Z1975,(R Z5330 u100 100),Z1975,Z1975⟩,⟨(R u64 Z2848 64),(R Z5694 u107 107),(R u64 Z2848 64),(R u64 Z2848 64)⟩,⟨Z3855,(R Z6502 u92 92),Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3954 u112 112),Z6560,(R u65 Z25 65)⟩,⟨Z1167,(R Z4692 u107 107),(R Z7646 u24 24),Z1167⟩,⟨Z2033,Z5364,Z2033,Z2033⟩,⟨(R Z2891 u128 128),Z5723,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4236 u112 112),(R Z6812 u68 68),(R u14 Z267 14)⟩,⟨(R (R Z1354 u74 74) u92 92),(R Z4815 u72 72),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u45 Z2332 45),(R Z5449 u112 112),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3254,(R (R Z5822 u103 103) u106 106),Z3254,Z3254⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4380,(R Z6976 u24 24),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z4890 u72 72) u107 107),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2557 113),Z5531,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3467,(R Z6054 u24 24),Z3467,Z3467⟩⟩,⟨⟨Z992,Z4538,(R (R Z7341 u24 24) u75 75),Z992⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5260 u103 103),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2772,Z5623,Z2772,Z2772⟩,⟨Z3688,(R Z6358 u92 92),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4004 u72 72),Z6624,(R u1 Z42 1)⟩,⟨Z1197,Z4718,Z7737,Z1197⟩,⟨Z2050,(R Z5385 u112 112),Z2050,Z2050⟩,⟨(R u124 Z2976 124),(R Z5743 u112 112),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z308,(R Z4274 u100 100),(R Z6839 u68 68),Z308⟩,⟨Z1381,(R (R Z4833 u72 72) u112 112),Z1381,Z1381⟩,⟨(R u45 Z2394 45),(R Z5471 u100 100),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 (R Z3285 u60 60) 64),(R (R Z5846 u106 106) u112 112),(R u64 (R Z3285 u60 60) 64),(R u64 (R Z3285 u60 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4420,(R (R Z7057 u75 75) u92 92),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1557 29),(R Z5203 u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2612 113),(R Z5551 u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3533,Z6088,Z3533,Z3533⟩⟩,⟨⟨(R (R Z1036 u68 68) u92 92),(R Z4576 u100 100),(R (R Z7501 u24 24) u92 92),(R (R Z1036 u68 68) u92 92)⟩,⟨Z1894,Z5281,Z1894,Z1894⟩,⟨Z2795,Z5648,Z2795,Z2795⟩,⟨Z3741,Z6426,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4030 u72 72) u112 112),Z6704,(R u1 Z102 1)⟩,⟨(R Z1251 u72 72),(R (R Z4778 u72 72) u107 107),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2208,(R Z5406 u107 107),Z2208,Z2208⟩,⟨(R u124 Z3030 124),(R (R (R Z5769 u100 100) u106 106) u112 112),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z352 u103 103),Z4314,(R Z6876 u68 68),(R Z352 u103 103)⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z4851 u72 72) u103 103),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u113 Z2507 113),(R (R Z5489 u106 106) u112 112),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3339,(R Z5956 u68 68),Z3339,Z3339⟩⟩,⟨⟨Z924,Z4466,Z7103,Z924⟩,⟨(R u93 Z1595 93),Z5221,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u124 Z2665 124),(R Z5570 u106 106),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3587,Z6152,Z3587,Z3587⟩⟩,⟨⟨Z1091,Z4616,Z7542,Z1091⟩,⟨Z1954,(R Z5303 u112 112),Z1954,Z1954⟩,⟨(R Z2834 u103 103),(R Z5673 u106 106),(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3797,(R Z6470 u24 24),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4198,(R Z6745 u68 68),(R Z167 u12 12)⟩,⟨Z1307,(R Z4797 u72 72),Z1307,Z1307⟩,⟨(R u109 Z2313 109),Z5429,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z5797 u106 106) u112 112),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z469,(R Z4349 u112 112),Z6946,Z469⟩,⟨(R u93 Z1490 93),(R (R Z4871 u72 72) u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2524 49),Z5512,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3399,(R Z6000 u68 68),Z3399,Z3399⟩⟩,⟨⟨Z959,Z4506,Z7148,Z959⟩,⟨Z1723,(R Z5240 u106 106),Z1723,Z1723⟩,⟨Z2749,Z5599,Z2749,Z2749⟩,⟨Z3633,(R Z6228 u74 74),Z3633,Z3633⟩⟩,⟨⟨Z1135,(R Z4648 u103 103),(R Z7583 u92 92),Z1135⟩,⟨Z1981,(R Z5335 u112 112),Z1981,Z1981⟩,⟨(R u64 Z2857 64),(R Z5700 u112 112),(R u64 Z2857 64),(R u64 Z2857 64)⟩,⟨Z3866,(R Z6512 u92 92),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3986 u72 72),Z6580,(R u65 Z29 65)⟩,⟨(R Z1172 u24 24),(R Z4696 u112 112),(R Z7662 u24 24),(R Z1172 u24 24)⟩,⟨Z2037,Z5371,Z2037,Z2037⟩,⟨(R u113 Z2928 113),(R (R Z5727 u103 103) u112 112),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4247,(R (R Z6819 u24 24) u68 68),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1358 u74 74),(R (R Z4819 u72 72) u106 106),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5455,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R Z3261 u128 128),(R (R Z5827 u103 103) u107 107),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4394 u106 106),(R Z6982 u92 92),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z4896 u72 72) u112 112),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2577 49),(R Z5535 u106 106),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3496,(R Z6059 u92 92),Z3496,Z3496⟩⟩,⟨⟨Z999,Z4547,(R Z7362 u75 75),Z999⟩,⟨Z1821,Z5264,Z1821,Z1821⟩,⟨Z2776,(R Z5628 u103 103),Z2776,Z2776⟩,⟨Z3707,Z6378,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4010 u72 72) u100 100),Z6660,(R u65 Z67 65)⟩,⟨Z1228,Z4731,Z7761,Z1228⟩,⟨(R (R (R (R Z2081 u72 72) u100 100) u103 103) u112 112),(R (R Z5390 u103 103) u106 106),(R (R (R (R Z2081 u72 72) u100 100) u103 103) u112 112),(R (R (R (R Z2081 u72 72) u100 100) u103 103) u112 112)⟩,⟨(R u124 Z2987 124),Z5749,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z317,Z4280,(R Z6846 u68 68),Z317⟩,⟨Z1401,(R Z4838 u72 72),Z1401,Z1401⟩,⟨(R u45 Z2398 45),(R Z5475 u107 107),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3317,(R (R Z5853 u107 107) u112 112),Z3317,Z3317⟩⟩,⟨⟨Z883,Z4427,Z7082,Z883⟩,⟨(R u29 Z1567 29),Z5208,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2616 113),Z5555,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3540,Z6118,Z3540,Z3540⟩⟩,⟨⟨(R (R Z1040 u68 68) u92 92),(R Z4589 u103 103),(R Z7509 u24 24),(R (R Z1040 u68 68) u92 92)⟩,⟨Z1925,(R (R Z5287 u103 103) u112 112),Z1925,Z1925⟩,⟨Z2803,Z5654,Z2803,Z2803⟩,⟨Z3761,Z6436,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4035 u72 72),(R (R Z6719 u24 24) u68 68),(R u65 Z127 65)⟩,⟨(R u29 Z1255 29),(R Z4783 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2212 u44 44),(R Z5411 u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3043,(R (R Z5779 u100 100) u112 112),Z3043,Z3043⟩⟩,⟨⟨Z366,Z4322,(R Z6889 u24 24),Z366⟩,⟨(R u29 Z1470 29),(R Z4855 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2511 113),(R (R Z5494 u107 107) u112 112),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3355,(R (R Z5968 u68 68) u75 75),Z3355,Z3355⟩⟩,⟨⟨Z931,Z4471,(R Z7109 u24 24),Z931⟩,⟨(R u80 Z1646 80),(R Z5225 u100 100),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R Z2677 u100 100),(R Z5575 u107 107),(R Z2677 u100 100),(R Z2677 u100 100)⟩,⟨Z3594,(R (R Z6186 u24 24) u74 74),Z3594,Z3594⟩⟩,⟨⟨(R Z1116 u24 24),(R (R Z4623 u103 103) u106 106),Z7554,(R Z1116 u24 24)⟩,⟨Z1965,Z5309,Z1965,Z1965⟩,⟨(R Z2838 u103 103),Z5679,(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3813,(R Z6478 u24 24),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4206,(R (R Z6771 u68 68) u75 75),(R u1 Z213 1)⟩,⟨Z1315,(R Z4802 u72 72),Z1315,Z1315⟩,⟨(R u109 Z2317 109),Z5434,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3158,(R (R Z5802 u107 107) u112 112),Z3158,Z3158⟩⟩,⟨⟨Z525,Z4354,Z6953,Z525⟩,⟨(R u93 Z1494 93),(R (R (R Z4876 u72 72) u103 103) u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2529 49),Z5517,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3430,(R Z6012 u68 68),Z3430,Z3430⟩⟩,⟨⟨Z968,Z4518,(R (R Z7216 u74 74) u92 92),Z968⟩,⟨Z1736,Z5245,Z1736,Z1736⟩,⟨Z2754,Z5604,Z2754,Z2754⟩,⟨Z3644,(R (R Z6252 u75 75) u92 92),Z3644,Z3644⟩⟩,⟨⟨Z1139,(R (R Z4656 u106 106) u112 112),Z7620,Z1139⟩,⟨Z1989,(R Z5342 u100 100),Z1989,Z1989⟩,⟨Z2870,Z5707,Z2870,Z2870⟩,⟨Z3875,(R Z6520 u92 92),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3882,Z6538,(R u1 Z18 1)⟩,⟨Z1145,(R (R Z4673 u107 107) u112 112),(R (R Z7637 u24 24) u92 92),Z1145⟩,⟨Z1999,(R Z5353 u100 100),Z1999,Z1999⟩,⟨Z2879,(R Z5715 u100 100),Z2879,Z2879⟩⟩,⟨⟨Z247,(R Z4223 u103 103),(R Z6800 u68 68),Z247⟩,⟨Z1327,(R (R Z4807 u72 72) u107 107),Z1327,Z1327⟩,⟨(R u109 Z2324 109),Z5441,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3207 u128 128),(R Z5809 u112 112),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z536 u12 12),Z4364,Z6962,(R Z536 u12 12)⟩,⟨(R u93 Z1499 93),(R (R Z4882 u72 72) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2550 113),Z5523,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3456,Z6030,Z3456,Z3456⟩⟩,⟨⟨Z983,(R Z4527 u106 106),(R Z7312 u75 75),Z983⟩,⟨Z1770,(R Z5252 u107 107),Z1770,Z1770⟩,⟨Z2762,(R (R Z5611 u100 100) u107 107),Z2762,Z2762⟩,⟨Z3668,(R Z6274 u75 75),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z35,(R Z3994 u72 72),Z6596,Z35⟩,⟨Z1180,(R Z4705 u112 112),(R Z7688 u92 92),Z1180⟩,⟨Z2043,(R (R Z5377 u100 100) u112 112),Z2043,Z2043⟩,⟨Z2946,(R Z5734 u106 106),Z2946,Z2946⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4254,(R (R Z6825 u24 24) u68 68),(R (R Z299 u72 72) u78 78)⟩,⟨Z1364,(R Z4825 u72 72),Z1364,Z1364⟩,⟨(R (R (R Z2381 u78 78) u106 106) u112 112),Z5460,(R (R (R Z2381 u78 78) u106 106) u112 112),(R (R (R Z2381 u78 78) u106 106) u112 112)⟩,⟨(R u64 Z3272 64),(R Z5834 u103 103),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R Z776 u75 75),Z4407,Z6993,(R Z776 u75 75)⟩,⟨(R u93 Z1533 93),Z5193,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2589 49),Z5541,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3506,Z6071,Z3506,Z3506⟩⟩,⟨⟨(R Z1010 u24 24),(R Z4554 u100 100),(R Z7390 u75 75),(R Z1010 u24 24)⟩,⟨Z1830,(R (R Z5272 u100 100) u112 112),Z1830,Z1830⟩,⟨Z2781,(R (R Z5638 u107 107) u112 112),Z2781,Z2781⟩,⟨Z3718,(R Z6406 u92 92),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4020 u72 72) u103 103),Z6678,(R u1 Z89 1)⟩,⟨Z1236,(R Z4771 u72 72),Z7789,Z1236⟩,⟨Z2144,(R Z5396 u103 103),Z2144,Z2144⟩,⟨Z3015,(R Z5757 u100 100),Z3015,Z3015⟩⟩,⟨⟨Z340,(R Z4295 u112 112),(R Z6857 u68 68),Z340⟩,⟨(R (R Z1410 u75 75) u92 92),(R (R Z4843 u72 72) u107 107),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u49 Z2491 49),(R (R Z5481 u103 103) u106 106),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3324,(R Z5862 u107 107),Z3324,Z3324⟩⟩,⟨⟨Z904,(R Z4443 u106 106),Z7090,Z904⟩,⟨(R u93 Z1582 93),Z5213,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2650 u60 60),(R (R Z5561 u103 103) u112 112),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3568,(R Z6126 u92 92),Z3568,Z3568⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4600 u107 107),(R Z7518 u92 92),(R u29 Z1057 29)⟩,⟨Z1945,(R Z5294 u106 106),Z1945,Z1945⟩,⟨Z2815,Z5661,Z2815,Z2815⟩,⟨Z3767,(R (R Z6452 u24 24) u92 92),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z153,(R Z4046 u72 72),(R (R Z6736 u24 24) u68 68),Z153⟩,⟨(R u93 Z1281 93),(R (R Z4789 u72 72) u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2299 45),Z5420,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R Z5788 u100 100),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4335,(R Z6903 u74 74),(R u1 Z408 1)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R (R Z4863 u72 72) u100 100) u112 112),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2516 113),(R Z5501 u112 112),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3382,(R (R Z5984 u24 24) u68 68),Z3382,Z3382⟩⟩,⟨⟨Z941,(R Z4487 u106 106),(R Z7120 u92 92),Z941⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5230 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2719 113),Z5582,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3615,(R Z6196 u74 74),Z3615,Z3615⟩⟩,⟨⟨(R Z1121 u24 24),(R (R Z4632 u103 103) u112 112),(R Z7572 u24 24),(R Z1121 u24 24)⟩,⟨Z1972,(R Z5322 u112 112),Z1972,Z1972⟩,⟨Z2843,(R Z5689 u106 106),Z2843,Z2843⟩,⟨Z3830,(R Z6488 u24 24),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3888,Z6550,(R u65 Z22 65)⟩,⟨Z1161,(R Z4680 u107 107),(R (R Z7641 u24 24) u92 92),Z1161⟩,⟨Z2030,Z5361,Z2030,Z2030⟩,⟨(R Z2888 u128 128),(R Z5719 u107 107),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u14 Z261 14),(R Z4232 u107 107),(R (R Z6807 u68 68) u92 92),(R u14 Z261 14)⟩,⟨Z1332,(R Z4812 u72 72),Z1332,Z1332⟩,⟨Z2329,(R Z5446 u103 103),Z2329,Z2329⟩,⟨(R u64 Z3216 64),(R (R (R Z5818 u103 103) u106 106) u112 112),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4370,(R Z6972 u24 24),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z4887 u72 72) u106 106),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2554 113),(R Z5527 u112 112),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3463,(R Z6040 u75 75),Z3463,Z3463⟩⟩,⟨⟨Z988,(R Z4534 u112 112),(R (R (R Z7332 u24 24) u75 75) u92 92),Z988⟩,⟨Z1789,Z5257,Z1789,Z1789⟩,⟨Z2769,(R Z5617 u103 103),Z2769,Z2769⟩,⟨Z3680,Z6350,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4001 u72 72),Z6612,(R u1 Z39 1)⟩,⟨Z1193,Z4714,(R Z7725 u92 92),Z1193⟩,⟨Z2047,(R Z5382 u103 103),Z2047,Z2047⟩,⟨Z2965,(R Z5739 u107 107),Z2965,Z2965⟩⟩,⟨⟨Z304,Z4262,(R (R Z6831 u68 68) u92 92),Z304⟩,⟨Z1374,(R Z4829 u72 72),Z1374,Z1374⟩,⟨(R u45 Z2385 45),(R (R Z5467 u100 100) u107 107),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 Z3279 64),(R (R Z5842 u106 106) u107 107),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4416,(R (R Z7041 u24 24) u74 74),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1554 29),Z5199,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2603 113),(R Z5547 u100 100),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3527,Z6080,Z3527,Z3527⟩⟩,⟨⟨Z1019,(R (R Z4564 u100 100) u106 106),Z7495,Z1019⟩,⟨(R u45 Z1873 45),(R Z5278 u106 106),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2785,(R Z5643 u112 112),Z2785,Z2785⟩,⟨Z3735,Z6415,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4025 u72 72) u107 107),Z6684,(R u1 Z99 1)⟩,⟨Z1245,(R Z4775 u72 72),Z7844,Z1245⟩,⟨(R Z2159 u44 44),(R Z5402 u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3023 u60 60),(R (R Z5764 u100 100) u103 103),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4308,(R Z6870 u68 68),(R (R Z349 u72 72) u103 103)⟩,⟨Z1415,(R Z4848 u72 72),Z1415,Z1415⟩,⟨(R u49 Z2498 49),(R Z5486 u103 103),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3333,Z5871,Z3333,Z3333⟩⟩,⟨⟨Z921,(R Z4451 u112 112),Z7099,Z921⟩,⟨(R u93 Z1592 93),(R Z5217 u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2654 u60 60),(R (R Z5566 u106 106) u107 107),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3581,Z6146,Z3581,Z3581⟩⟩,⟨⟨(R u93 Z1077 93),Z4606,Z7536,(R u93 Z1077 93)⟩,⟨Z1949,(R Z5299 u107 107),Z1949,Z1949⟩,⟨Z2822,(R Z5670 u100 100),Z2822,Z2822⟩,⟨Z3793,(R Z6460 u24 24),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z164,Z4192,(R Z6742 u68 68),Z164⟩,⟨(R u93 Z1293 93),(R (R Z4793 u72 72) u107 107),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2304 45),(R Z5425 u107 107),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z5794 u103 103),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R Z4342 u106 106),(R Z6911 u74 74),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1487 93),(R (R Z4868 u72 72) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2521 113),Z5508,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3393,(R Z5992 u68 68),Z3393,Z3393⟩⟩,⟨⟨Z953,(R Z4495 u112 112),(R Z7125 u92 92),Z953⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5236,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2736,(R Z5592 u107 107),Z2736,Z2736⟩,⟨Z3619,(R Z6214 u74 74),Z3619,Z3619⟩⟩,⟨⟨Z1132,(R Z4643 u103 103),(R Z7578 u92 92),Z1132⟩,⟨Z1976,Z5331,Z1976,Z1976⟩,⟨(R u64 Z2851 64),(R Z5696 u107 107),(R u64 Z2851 64),(R u64 Z2851 64)⟩,⟨Z3856,(R Z6503 u92 92),Z3856,Z3856⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3982 u72 72),Z6564,(R u65 Z26 65)⟩,⟨(R Z1169 u24 24),(R Z4693 u112 112),(R Z7652 u24 24),(R Z1169 u24 24)⟩,⟨Z2034,(R Z5365 u103 103),Z2034,Z2034⟩,⟨(R Z2892 u128 128),Z5724,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z270,Z4239,(R Z6813 u68 68),Z270⟩,⟨(R Z1355 u92 92),(R (R Z4816 u72 72) u100 100),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5450,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3258 u128 128),(R (R (R Z5823 u103 103) u107 107) u112 112),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4386,(R Z6977 u24 24),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1507 29),(R (R Z4892 u72 72) u107 107),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2558 113),(R Z5532 u100 100),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3488,(R Z6055 u24 24),Z3488,Z3488⟩⟩,⟨⟨Z993,Z4539,(R (R Z7344 u75 75) u92 92),Z993⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5261 u106 106),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2773,Z5624,Z2773,Z2773⟩,⟨Z3689,(R Z6360 u92 92),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4006 u72 72),Z6654,(R u1 Z43 1)⟩,⟨Z1198,Z4719,Z7742,Z1198⟩,⟨Z2053,Z5386,Z2053,Z2053⟩,⟨Z2979,(R Z5745 u112 112),Z2979,Z2979⟩⟩,⟨⟨Z309,(R Z4276 u100 100),(R Z6840 u68 68),Z309⟩,⟨Z1382,(R Z4834 u72 72),Z1382,Z1382⟩,⟨(R u45 Z2395 45),(R Z5472 u100 100),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 (R Z3286 u60 60) 64),(R Z5848 u106 106),(R u64 (R Z3286 u60 60) 64),(R u64 (R Z3286 u60 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4422,(R Z7059 u75 75),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),Z5204,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2613 113),(R Z5552 u106 106),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3536,Z6092,Z3536,Z3536⟩⟩,⟨⟨(R Z1037 u92 92),(R Z4583 u100 100),(R Z7504 u24 24),(R Z1037 u92 92)⟩,⟨(R u109 Z1905 109),Z5283,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2796,Z5649,Z2796,Z2796⟩,⟨Z3756,Z6428,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4031 u72 72) u112 112),(R Z6713 u68 68),(R u1 Z103 1)⟩,⟨(R Z1252 u72 72),(R (R Z4779 u72 72) u112 112),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2209,(R Z5407 u107 107),Z2209,Z2209⟩,⟨(R u124 Z3032 124),(R (R (R Z5774 u100 100) u107 107) u112 112),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z354,Z4316,(R Z6885 u75 75),Z354⟩,⟨(R (R Z1438 u12 12) u60 60),(R (R Z4852 u72 72) u106 106),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u113 Z2508 113),(R Z5490 u106 106),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3341,(R Z5958 u68 68),Z3341,Z3341⟩⟩,⟨⟨Z926,Z4467,Z7104,Z926⟩,⟨Z1606,Z5222,Z1606,Z1606⟩,⟨Z2667,(R Z5571 u106 106),Z2667,Z2667⟩,⟨Z3589,Z6156,Z3589,Z3589⟩⟩,⟨⟨Z1095,Z4618,Z7543,Z1095⟩,⟨Z1962,(R Z5305 u112 112),Z1962,Z1962⟩,⟨Z2835,(R Z5675 u112 112),Z2835,Z2835⟩,⟨Z3799,(R Z6472 u24 24),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z194,Z4200,(R (R (R Z6753 u68 68) u74 74) u92 92),Z194⟩,⟨Z1309,(R Z4799 u72 72),Z1309,Z1309⟩,⟨(R u109 Z2314 109),Z5430,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z5798 u106 106),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u14 Z476 14),(R Z4350 u112 112),(R Z6947 u24 24),(R u14 Z476 14)⟩,⟨(R u93 Z1491 93),(R Z4872 u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2525 49),(R Z5513 u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3422,(R Z6006 u68 68),Z3422,Z3422⟩⟩,⟨⟨Z960,Z4507,Z7165,Z960⟩,⟨Z1730,(R Z5241 u107 107),Z1730,Z1730⟩,⟨Z2750,(R Z5600 u103 103),Z2750,Z2750⟩,⟨Z3635,(R Z6244 u75 75),Z3635,Z3635⟩⟩,⟨⟨Z1136,(R (R Z4651 u106 106) u107 107),(R Z7584 u92 92),Z1136⟩,⟨Z1983,Z5338,Z1983,Z1983⟩,⟨(R Z2863 u24 24),(R Z5701 u112 112),(R Z2863 u24 24),(R Z2863 u24 24)⟩,⟨Z3868,(R Z6514 u92 92),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3988 u72 72),Z6582,(R u65 Z30 65)⟩,⟨(R Z1173 u24 24),(R Z4701 u112 112),(R Z7664 u24 24),(R Z1173 u24 24)⟩,⟨Z2038,Z5372,Z2038,Z2038⟩,⟨(R u113 Z2933 113),(R Z5728 u103 103),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4248,(R (R Z6820 u24 24) u68 68),(R (R Z295 u72 72) u78 78)⟩,⟨(R (R Z1359 u74 74) u92 92),(R (R Z4820 u72 72) u107 107),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u45 Z2337 45),(R Z5456 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3263,(R (R Z5828 u103 103) u112 112),Z3263,Z3263⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4395 u106 106),(R Z6984 u92 92),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1527 93),(R (R Z4897 u72 72) u112 112),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2578 49),(R Z5536 u107 107),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3498,(R Z6060 u92 92),Z3498,Z3498⟩⟩,⟨⟨Z1003,Z4548,(R Z7364 u75 75),Z1003⟩,⟨Z1822,Z5266,Z1822,Z1822⟩,⟨Z2777,(R Z5630 u103 103),Z2777,Z2777⟩,⟨Z3708,Z6382,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4012 u72 72) u100 100),Z6664,(R u65 Z68 65)⟩,⟨Z1229,Z4732,Z7770,Z1229⟩,⟨(R (R (R Z2082 u72 72) u100 100) u112 112),(R (R Z5391 u103 103) u107 107),(R (R (R Z2082 u72 72) u100 100) u112 112),(R (R (R Z2082 u72 72) u100 100) u112 112)⟩,⟨Z2990,Z5752,Z2990,Z2990⟩⟩,⟨⟨Z320,(R Z4282 u103 103),(R Z6848 u68 68),Z320⟩,⟨Z1404,(R (R Z4839 u72 72) u100 100),Z1404,Z1404⟩,⟨(R u109 Z2424 109),(R Z5476 u112 112),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3318,(R (R Z5855 u107 107) u112 112),Z3318,Z3318⟩⟩,⟨⟨Z894,Z4428,(R Z7083 u24 24),Z894⟩,⟨(R u29 Z1568 29),Z5209,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2617 113),Z5557,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3542,Z6119,Z3542,Z3542⟩⟩,⟨⟨(R (R Z1041 u68 68) u92 92),(R Z4590 u103 103),(R Z7513 u92 92),(R (R Z1041 u68 68) u92 92)⟩,⟨Z1936,(R Z5288 u103 103),Z1936,Z1936⟩,⟨Z2805,(R Z5655 u103 103),Z2805,Z2805⟩,⟨Z3762,Z6440,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4036 u72 72),(R Z6723 u68 68),(R u65 Z130 65)⟩,⟨(R u29 Z1260 29),(R Z4784 u72 72),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2214 u44 44),Z5414,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3051 u107 107),(R (R Z5781 u100 100) u112 112),(R Z3051 u107 107),(R Z3051 u107 107)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4326,(R Z6890 u92 92),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1473 29),(R Z4857 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2512 113),(R Z5495 u107 107),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3357,(R Z5974 u68 68),Z3357,Z3357⟩⟩,⟨⟨Z932,Z4472,(R Z7110 u24 24),Z932⟩,⟨(R (R Z1654 u92 92) u128 128),Z5226,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u49 Z2682 49),(R Z5576 u107 107),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3595,(R (R Z6187 u24 24) u74 74),Z3595,Z3595⟩⟩,⟨⟨(R Z1117 u24 24),(R (R Z4624 u103 103) u106 106),Z7558,(R Z1117 u24 24)⟩,⟨Z1966,Z5312,Z1966,Z1966⟩,⟨(R Z2839 u103 103),(R (R Z5682 u103 103) u112 112),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3823,(R Z6480 u24 24),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z218 u13 13),Z4211,(R Z6793 u68 68),(R Z218 u13 13)⟩,⟨Z1316,(R (R Z4803 u72 72) u100 100),Z1316,Z1316⟩,⟨(R u109 Z2318 109),(R Z5435 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u64 Z3169 64),(R Z5803 u107 107),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z528,Z4355,Z6954,Z528⟩,⟨(R u93 Z1495 93),(R (R (R Z4877 u72 72) u103 103) u107 107),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2530 49),Z5519,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3451,(R Z6014 u68 68),Z3451,Z3451⟩⟩,⟨⟨Z969,Z4520,(R (R (R Z7227 u24 24) u74 74) u92 92),Z969⟩,⟨(R (R Z1759 u100 100) u106 106),Z5246,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2755,Z5606,Z2755,Z2755⟩,⟨Z3645,(R Z6256 u75 75),Z3645,Z3645⟩⟩,⟨⟨Z1140,(R Z4659 u106 106),Z7625,Z1140⟩,⟨Z1993,Z5343,Z1993,Z1993⟩,⟨Z2872,(R Z5708 u100 100),Z2872,Z2872⟩,⟨Z3878,(R Z6524 u92 92),Z3878,Z3878⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40476 ok40476)
