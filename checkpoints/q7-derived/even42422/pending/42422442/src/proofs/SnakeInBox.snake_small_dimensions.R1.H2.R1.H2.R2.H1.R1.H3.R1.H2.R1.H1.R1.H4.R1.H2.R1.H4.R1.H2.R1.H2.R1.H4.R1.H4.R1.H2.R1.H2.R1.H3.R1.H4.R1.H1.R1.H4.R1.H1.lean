import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s32766 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 1099008061853302892) (lf 57349)) (node (lf 59926403964941) (lf 1135002771931029550) (lf 59926403964941) (lf 59926403964941)) (node (lf 57730333745221) (lf 8855446047466539712540) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047028777) (lf 1080976068271784012) (lf 7047028777) (lf 7047028777))) (node (node (lf 9887797121270128132100) (lf 3490135) (lf 134148203610124) (lf 9887797121270128132100)) (node (lf 64324987412517) (lf 1144026463994478659) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974708232082422267924) (lf 8855220874082240544808) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192058031) (lf 137998641561612) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14563877013) (lf 105563317362752) (lf 1044942872669356080) (lf 14563877013)) (node (lf 106115288719541) (lf 1134993977717522462) (lf 106115288719541) (lf 106115288719541)) (node (lf 1008925627905638600) (lf 8855355984270085161004) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 140204310323415) (lf 137998776008726) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8412526040113556504708) (lf 878297596123529256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575607) (lf 1135017067461705800) (lf 12953575607) (lf 12953575607)) (node (lf 1843417) (lf 8265060178308352278580) (lf 1843417) (lf 1843417)) (node (lf 8523751521) (lf 138005219033136) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 1335443) (lf 3424565) (lf 101158827966472) (lf 1335443)) (node (lf 129754989961380) (lf 864791194952532022) (lf 129754989961380) (lf 129754989961380)) (node (lf 5302231115) (lf 8264925058224903012382) (lf 5302231115) (lf 5302231115)) (node (lf 7315742795) (lf 9371954912317672259668) (lf 7315742795) (lf 7315742795))) (node (node (lf 46732801122323) (lf 3342691) (lf 9002839851673342902292) (lf 46732801122323)) (node (lf 134702859460773) (lf 1144030862041055299) (lf 134702859460773) (lf 134702859460773)) (node (lf 8117540287063797563540) (lf 9298059825442386935848) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584210993) (lf 129752774836236) (lf 7584210993) (lf 7584210993))) (node (node (lf 85837127663780156267462668) (lf 123158389784672) (lf 9076897063737167347768) (lf 85837127663780156267462668)) (node (lf 1007679) (lf 963864888458526764) (lf 1007679) (lf 1007679)) (node (lf 1827027) (lf 7084360467899201519662) (lf 1827027) (lf 1827027)) (node (lf 7986815065) (lf 90170355744804) (lf 7986815065) (lf 7986815065))) (node (node (lf 127005338427527) (lf 1135014319756378152) (lf 127005338427527) (lf 127005338427527)) (node (lf 565315) (lf 1080980469002928212) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 8265060179407863906358) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 972885282054144068) (lf 3219847) (lf 3219847)))) (node (node (node (lf 107763146588293) (lf 3408193) (lf 118753161773064) (lf 107763146588293)) (node (lf 130853629149350) (lf 107215269249088) (lf 130853629149350) (lf 130853629149350)) (node (lf 52232104501263) (lf 9371810767442782191646) (lf 52232104501263) (lf 52232104501263)) (node (lf 110016382146554406048989228) (lf 10401988616) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 6641530511650192507012) (lf 3424633) (lf 828752495148138532) (lf 6641530511650192507012)) (node (lf 93696104730989123407855654) (lf 1135039055815114819) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511405016791359471638) (lf 7084333445201925619756) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577880243) (lf 107762541953038) (lf 16577880243) (lf 16577880243))) (node (node (lf 1581213) (lf 85767142006812) (lf 9076861042636729712710) (lf 1581213)) (node (lf 1400987) (lf 864790094702706740) (lf 1400987) (lf 1400987)) (node (lf 8389369941) (lf 9298023799943902789678) (lf 8389369941) (lf 8389369941)) (node (lf 1040507) (lf 882796796832153638) (lf 1040507) (lf 1040507))) (node (node (lf 57728185999399) (lf 963864884029186092) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111747322053) (lf 6420223628153316507676) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 8265060184905422045248) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 1044943973456347206) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1188972292462395396) (lf 3375437) (lf 1062968266563715080) (lf 1188972292462395396)) (node (lf 11216124835161333678120) (lf 1144019869408149568) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 5704933395) (lf 7527046293573482151976) (lf 5704933395) (lf 5704933395)) (node (lf 8855504637150434525356) (lf 138001997414408) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118207768879239) (lf 85772108062748) (lf 7231952430489609371686) (lf 118207768879239)) (node (lf 9076653869361651925142) (lf 1008892088639291420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 8264961094718503436332) (lf 1777753) (lf 1777753)) (node (lf 1135041812513980596) (lf 828747553519894548) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 88253503491431971867082756) (lf 819744752982736926) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12685058221) (lf 1135007171857055798) (lf 12685058221) (lf 12685058221)) (node (lf 6510338079) (lf 8265105211006091182126) (lf 6510338079) (lf 6510338079)) (node (lf 8523800687) (lf 107762541953072) (lf 8523800687) (lf 8523800687))) (node (node (lf 101166412513444) (lf 900815593925050414) (lf 101166412513444) (lf 101166412513444)) (node (lf 98531217821732469624815622) (lf 8265006121918684200988) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 8855401031261475225664) (lf 7986798663) (lf 7986798663)) (node (lf 3490077) (lf 1130534362850115672) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375405) (lf 1108015258960576620) (lf 77978150488493595035746308)) (node (lf 59926672416781) (lf 1144009971319988270) (lf 59926672416781) (lf 59926672416781)) (node (lf 12101532535098123534344) (lf 6420223629252828135454) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 128108608430249) (lf 8855446073854818779212) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9961448981879698046982) (lf 3440987) (lf 1071957873766367244) (lf 9961448981879698046982)) (node (lf 64324987297813) (lf 123151745400899) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530389) (lf 8264952085320225423400) (lf 119311307530389) (lf 119311307530389)) (node (lf 1144046262788374758) (lf 91269867290636) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1269787) (lf 112160387203139) (lf 1108004263508508720) (lf 1269787)) (node (lf 106115288719513) (lf 1008898685709058088) (lf 106115288719513) (lf 106115288719513)) (node (lf 778333) (lf 1008900880974069804) (lf 778333) (lf 778333)) (node (lf 1144050111280365750) (lf 1130511268676403222) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 56628540203047) (lf 878307491728326696) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819292335) (lf 1008918476918358092) (lf 12819292335) (lf 12819292335)) (node (lf 843811) (lf 8855446060660679245876) (lf 843811) (lf 843811)) (node (lf 1024097) (lf 1130512370469748792) (lf 1024097) (lf 1024097)))) (node (node (node (lf 872488965) (lf 3408183) (lf 90163174998024) (lf 872488965)) (node (lf 61026184060967) (lf 963877534855512118) (lf 61026184060967) (lf 61026184060967)) (node (lf 1053954476615417994) (lf 8855247890182446678046) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943787) (lf 9371954913417183887446) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516071190675) (lf 3309929) (lf 747680004737122326) (lf 99516071190675)) (node (lf 9002857885867424759956) (lf 1080981565829988419) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834291348) (lf 1080956277062484008) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7584161841) (lf 138005084798988) (lf 7584161841) (lf 7584161841))) (node (node (lf 10551816850382935736334) (lf 138549405089916) (lf 8781541999571487998020) (lf 10551816850382935736334)) (node (lf 1564861) (lf 1144008873553674284) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 7084369475098456277038) (lf 1728715) (lf 1728715)) (node (lf 958553) (lf 891802896575283236) (lf 958553) (lf 958553))) (node (node (lf 8486285992611741450374) (lf 783720904101576748) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 1080981568514555990) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 9371909859828724056118) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 1062957274601717828) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 972878680487821320) (lf 2617319431)) (node (lf 35737416622125) (lf 963875879145463872) (lf 35737416622125) (lf 35737416622125)) (node (lf 12322920488879339945998) (lf 1008893184392675358) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104127639757) (lf 85222217662472) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7822230220957683957892) (lf 3375485) (lf 8560118002699601379364) (lf 7822230220957683957892)) (node (lf 101717107957927) (lf 1144046259834699888) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881991) (lf 8264925065921484406828) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852679253) (lf 118757658394638) (lf 7852679253) (lf 7852679253))) (node (node (lf 1843393) (lf 1008895937198424092) (lf 9076861061328427384936) (lf 1843393)) (node (lf 4362575925) (lf 963869286505037876) (lf 4362575925) (lf 4362575925)) (node (lf 8389369885) (lf 7822320302841473335342) (lf 8389369885) (lf 8389369885)) (node (lf 2056435) (lf 1130522264866586662) (lf 2056435) (lf 2056435))) (node (node (lf 57727649128485) (lf 1080958476085649452) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670172896167502018) (lf 8264916049926136627228) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 954868679756595264) (lf 15906676933) (lf 15906676933)) (node (lf 3211535) (lf 1071965573368102982) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1188989886728839174) (lf 3359055) (lf 1062977062656868360) (lf 1188989886728839174)) (node (lf 3691405331) (lf 1008916274136809539) (lf 3691405331) (lf 3691405331)) (node (lf 16309199059) (lf 8855211866882985787432) (lf 16309199059) (lf 16309199059)) (node (lf 1957999) (lf 138004279394312) (lf 1957999) (lf 1957999))) (node (node (lf 118209782210711) (lf 92369916723240) (lf 7969876236634862157862) (lf 118209782210711)) (node (lf 1515577) (lf 756691609017712670) (lf 1515577) (lf 1515577)) (node (lf 6510288983) (lf 7896071249239915102252) (lf 6510288983) (lf 6510288983)) (node (lf 2023543) (lf 891797948303196180) (lf 2023543) (lf 2023543))) (node (node (lf 88255274414894044026257412) (lf 86866653634590) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980091053) (lf 105563317452864) (lf 16980091053) (lf 16980091053)) (node (lf 6375989279) (lf 9371954891426951331886) (lf 6375989279) (lf 6375989279)) (node (lf 1148555360443678942) (lf 118757658394672) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1400875) (lf 918829986596020270) (lf 1400875) (lf 1400875)) (node (lf 1035945575462789314) (lf 7822320292945868685340) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577798375) (lf 9371954901322555981888) (lf 16577798375) (lf 16577798375)) (node (lf 3440927) (lf 1108004263844298840) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3506479) (lf 1108016360619688046) (lf 1335429)) (node (lf 90673421238059478307651596) (lf 98961281540148) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564270279) (lf 8855193846986918133790) (lf 14564270279) (lf 14564270279)) (node (lf 1080992019110461640) (lf 1008923970718318670) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5570207763) (lf 3318163) (lf 90163174998030) (lf 5570207763)) (node (lf 101716973740197) (lf 139646433083459) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510599237781) (lf 8265006128515753967656) (lf 121510599237781) (lf 121510599237781)) (node (lf 1144046262788341934) (lf 101165472088076) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1302683) (lf 13087473742) (lf 7969876246530466807864) (lf 1302683)) (node (lf 101716973658265) (lf 783720903363379244) (lf 101716973658265) (lf 101716973658265)) (node (lf 1007699) (lf 8265105209906579554348) (lf 1007699) (lf 1007699)) (node (lf 9372058511608756486326) (lf 1044920335768289302) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88859811120685952352403462) (lf 918826693899681832) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17114325167) (lf 116558433779790) (lf 17114325167) (lf 17114325167)) (node (lf 1990885) (lf 7527136373262611120182) (lf 1990885) (lf 1990885)) (node (lf 8389402689) (lf 1062950677531951160) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 1409392645) (lf 3277113) (lf 828753594659684360) (lf 1409392645)) (node (lf 61026049777679) (lf 1080963973643681827) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249052438445024641036) (lf 7379562407478526738462) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68726792478765) (lf 9372081019704308629600) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 117108525703317) (lf 3244397) (lf 1107967979624464406) (lf 117108525703317)) (node (lf 1499191) (lf 1080987068958376032) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 8265105207707556298792) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175177961) (lf 85222217662478) (lf 16175177961) (lf 16175177961))) (node (node (lf 999903581552459926) (lf 139648178307139) (lf 8781623064364780814404) (lf 999903581552459926)) (node (lf 2056381) (lf 900815593186852910) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 8855256906177794457646) (lf 1663131) (lf 1663131)) (node (lf 7852466233) (lf 1062939682415673380) (lf 7852466233) (lf 7852466233))) (node (node (lf 26940786663461) (lf 864785690951942188) (lf 26940786663461) (lf 26940786663461)) (node (lf 1613893) (lf 1135030261601239136) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 7822320312737077985344) (lf 7047258181) (lf 7047258181)) (node (lf 3514795) (lf 1098986071620747332) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764852231) (lf 3342661) (lf 1044942872669356040) (lf 4764852231)) (node (lf 35737416605737) (lf 1008911876090257472) (lf 35737416605737) (lf 35737416605737)) (node (lf 1974477) (lf 8855401012569777553438) (lf 1974477) (lf 1974477)) (node (lf 139104396091597) (lf 137999849668616) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 47830836371475) (lf 3539325) (lf 7969876235535350530084) (lf 47830836371475)) (node (lf 135802102669463) (lf 711654513232298012) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164759) (lf 7527082324569524437036) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329169461) (lf 130852286480398) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 352291) (lf 1080971123422527516) (lf 352291) (lf 352291)) (node (lf 4094074909) (lf 1144013271600185396) (lf 4094074909) (lf 4094074909)) (node (lf 16980353237) (lf 9298059828740921819182) (lf 16980353237) (lf 16980353237)) (node (lf 114852565098911132447113276) (lf 1071947981182058534) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 31339370061833) (lf 1144008871808360492) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670172895966150788) (lf 8855220867485170778140) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 1135012667535769664) (lf 15369543845) (lf 15369543845)) (node (lf 3277077) (lf 1107994370387132486) (lf 3277077) (lf 3277077)))) (node (node (node (lf 24740957888523) (lf 3375445) (lf 747687700647411724) (lf 24740957888523)) (node (lf 12148170899) (lf 954875276826345539) (lf 12148170899) (lf 12148170899)) (node (lf 16309182611) (lf 6715398561528040243240) (lf 16309182611) (lf 16309182611)) (node (lf 69826438324303) (lf 138004682096648) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7896026202252887867526) (lf 95668451606574) (lf 9076861025044543668262) (lf 7896026202252887867526)) (node (lf 35737953558569) (lf 819742003801014302) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288969) (lf 9371810775139363586092) (lf 6510288969) (lf 6510288969)) (node (lf 7986667575) (lf 1062934734143586324) (lf 7986667575) (lf 7986667575))) (node (node (lf 99517145063557) (lf 1008893184392585246) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592303) (lf 1080969473886650432) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 864790089736650804) (lf 14967038111) (lf 14967038111)) (node (lf 9408965512754617893054) (lf 138004279394352) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11611234443) (lf 1008901980485435427) (lf 11611234443) (lf 11611234443)) (node (lf 1035945575395639430) (lf 9371864809538799108124) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 7822338331533634011208) (lf 16040911047) (lf 16040911047)) (node (lf 3178789) (lf 1071984265065775208) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335431) (lf 3244337) (lf 101158827950088) (lf 1335431)) (node (lf 1062952877763674276) (lf 1080962874132160564) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15638012101) (lf 7895981169550786134046) (lf 15638012101) (lf 15638012101)) (node (lf 1080992019110232232) (lf 1135030259721961550) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 7748434236364146507923) (lf 3514795) (lf 108856349163534) (lf 7748434236364146507923)) (node (lf 134702859493557) (lf 1008922871206674499) (lf 134702859493557) (lf 134702859493557)) (node (lf 121510330671253) (lf 900812289685913640) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584211053) (lf 118757658394636) (lf 7584211053) (lf 7584211053))) (node (node (lf 33537050976269) (lf 117657945423939) (lf 8560181064089500958776) (lf 33537050976269)) (node (lf 833265998702641304) (lf 900814493675225132) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1810643) (lf 9298167914032467279916) (lf 1810643) (lf 1810643)) (node (lf 7986913337) (lf 1130534358420930582) (lf 7986913337) (lf 7986913337))) (node (node (lf 100616656707719) (lf 1008913530189774888) (lf 100616656707719) (lf 100616656707719)) (node (lf 11806208975238779568176) (lf 138548666662990) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990887) (lf 7896107283534492270646) (lf 1990887) (lf 1990887)) (node (lf 7584096321) (lf 1107986673805738040) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 4630814725) (lf 3473723) (lf 1044926379994693640) (lf 4630814725)) (node (lf 131403384971431) (lf 900827140743299136) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832738501) (lf 7896071241543333707806) (lf 14832738501) (lf 14832738501)) (node (lf 68726792429645) (lf 129752774959212) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 99516339626117) (lf 3482023) (lf 747687701318516772) (lf 99516339626117)) (node (lf 65424767508519) (lf 1144037461594194016) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 9298239969427482083368) (lf 65426780905495) (lf 65426780905495)) (node (lf 111830139851395719213236274) (lf 10402267150) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12953313433) (lf 878297595318222876) (lf 8707836089169320017990) (lf 12953313433)) (node (lf 2056383) (lf 1008901984243941422) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 7822284274044454305838) (lf 6510321741) (lf 6510321741)) (node (lf 7047159865) (lf 91269867372582) (lf 7047159865) (lf 7047159865))) (node (node (lf 31339370061863) (lf 918828892922937388) (lf 31339370061863) (lf 31339370061863)) (node (lf 97926090784102505085681668) (lf 1144052854018785404) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564549) (lf 9298059838636526469184) (lf 7852564549) (lf 7852564549)) (node (lf 3227913) (lf 1130538759554515012) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208417415) (lf 3293511) (lf 1044943972181000200) (lf 11208417415)) (node (lf 11215908654132681343016) (lf 1080971125838446656) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1974497) (lf 6420241649148895789096) (lf 1974497) (lf 1974497)) (node (lf 139104127590573) (lf 138001057775624) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10256777044238822162438) (lf 3441023) (lf 828753594659766310) (lf 10256777044238822162438)) (node (lf 135802505322663) (lf 864776900563173404) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571222) (lf 8855247897879028072492) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664461525) (lf 738675560972320788) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1400995) (lf 1144021518205829148) (lf 1400995) (lf 1400995)) (node (lf 8389107741) (lf 954863186761908278) (lf 8389107741) (lf 8389107741)) (node (lf 1826911) (lf 1080959575597367342) (lf 1826911) (lf 1826911)) (node (lf 1139548161054572732) (lf 1107976778201088038) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 101716168335525) (lf 864786796906020910) (lf 101716168335525) (lf 101716168335525)) (node (lf 56630687948871) (lf 7527136358968959959068) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274567) (lf 8855392024062220468288) (lf 7047274567) (lf 7047274567)) (node (lf 3375389) (lf 1130531064315183192) (lf 3375389) (lf 3375389)))) (node (node (node (lf 42333143932933) (lf 3539285) (lf 1071946878649925644) (lf 42333143932933)) (node (lf 16308920467) (lf 1008918479804039244) (lf 16308920467) (lf 16308920467)) (node (lf 64327403610133) (lf 783718699374067752) (lf 64327403610133) (lf 64327403610133)) (node (lf 110621361578709332567834670) (lf 138005219033096) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 12416393367) (lf 98966247596084) (lf 1044936275599491120) (lf 12416393367)) (node (lf 4362543157) (lf 954849992622374942) (lf 4362543157) (lf 4362543157)) (node (lf 119311441666201) (lf 8855337969871575646252) (lf 119311441666201) (lf 119311441666201)) (node (lf 113039213249465437307715638) (lf 1098963531162615828) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 6641602578041397330052) (lf 1135014319085289502) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228309023) (lf 954873082366558280) (lf 4228309023) (lf 4228309023)) (node (lf 15101321433) (lf 8855301945472603127860) (lf 15101321433) (lf 15101321433)) (node (lf 8523849793) (lf 138004682096688) (lf 8523849793) (lf 8523849793))) (node (node (lf 8633859947400709554314) (lf 1080959575597105187) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 40136939708425) (lf 8265096193911231774748) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 9298167929425630068808) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 1108013062084804712) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 1130537662727225452) (lf 155653)) (node (lf 26941055082509) (lf 1135014320159031342) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933166948361) (lf 9298167905236374257692) (lf 48933166948361) (lf 48933166948361)) (node (lf 108807456308923179341512744) (lf 1135019264605536332) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 25840603750411) (lf 3539287) (lf 882806686598234124) (lf 25840603750411)) (node (lf 31339638464533) (lf 1144026468625399884) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726246480931749908) (lf 9297942731852075089960) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140203907735727) (lf 85222217662476) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 119309428007061) (lf 107215269855296) (lf 972886377069330480) (lf 119309428007061)) (node (lf 101717107974313) (lf 1144001176972279838) (lf 101717107974313) (lf 101717107974313)) (node (lf 1008925627905638552) (lf 9298077842039919706156) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 140204310323383) (lf 828744803063103510) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1368103) (lf 810740295393411107) (lf 1368103) (lf 1368103)) (node (lf 12953575599) (lf 1144024266716463176) (lf 12953575599) (lf 12953575599)) (node (lf 843877) (lf 1008905279020580916) (lf 843877) (lf 843877)) (node (lf 8523751489) (lf 882806692436803640) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 1597587) (lf 3506485) (lf 747680004065902600) (lf 1597587)) (node (lf 1433647) (lf 878307492667850806) (lf 1433647) (lf 1433647)) (node (lf 99740291179273090748661770) (lf 8855220868584682405918) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040960235) (lf 9372081013107238862932) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190509573) (lf 3178857) (lf 7969876226739257507860) (lf 46731190509573)) (node (lf 134702322458773) (lf 1008923975214694486) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 9371846801737359360040) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584194665) (lf 130852286480396) (lf 7584194665) (lf 7584194665))) (node (node (lf 990895282651873428) (lf 131952335323248) (lf 7969885260326791331908) (lf 990895282651873428)) (node (lf 417835) (lf 1008900884732313644) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 7379508373079091216430) (lf 1827019) (lf 1827019)) (node (lf 7986815033) (lf 828752501791981604) (lf 7986815033) (lf 7986815033))) (node (node (lf 127005875298439) (lf 1144006675268616232) (lf 127005875298439) (lf 127005875298439)) (node (lf 581699) (lf 1135023664531472468) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 1008906378532208694) (lf 1925283) (lf 1925283)) (node (lf 3227907) (lf 1130522266879852612) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3506497) (lf 127550328537096) (lf 1105927)) (node (lf 130854635823274) (lf 954868685058244672) (lf 130854635823274) (lf 130854635823274)) (node (lf 61028197523471) (lf 8265060166213724373022) (lf 61028197523471) (lf 61028197523471)) (node (lf 110016824881924623227781164) (lf 16844439560) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 7822122132367603810436) (lf 3449251) (lf 972867685371478052) (lf 7822122132367603810436)) (node (lf 93696104730989123407855638) (lf 1135039060579942512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215052822) (lf 7379481350381815316524) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9224480056519836713138) (lf 138001863180302) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1843357) (lf 954848888547205148) (lf 8707908156658962727000) (lf 1843357)) (node (lf 2056363) (lf 918833290231250996) (lf 2056363) (lf 2056363)) (node (lf 6241820701) (lf 9371810776238875213870) (lf 6241820701) (lf 6241820701)) (node (lf 1007731) (lf 1130511269750145062) (lf 1007731) (lf 1007731))) (node (node (lf 57727112241161) (lf 1008900885470511148) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111478853765) (lf 8264898035527627112476) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 8855355995265201438784) (lf 15638241477) (lf 15638241477)) (node (lf 3195149) (lf 1130531063107223622) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1188989884648439812) (lf 3457357) (lf 1071975465952673800) (lf 1188989884648439812)) (node (lf 11216124835161333661736) (lf 1144019866924638272) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 7718232147) (lf 774711500119310376) (lf 7718232147) (lf 7718232147)) (node (lf 9298240007368015970476) (lf 118757658394632) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 118209782161559) (lf 89620802109470) (lf 8560118003799113007142) (lf 118209782161559)) (node (lf 9076626847213796245654) (lf 1080949682677350428) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 7527136367765052981292) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135041812513849524) (lf 1130504671472320532) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 88255274414894044227608610) (lf 864780749256523806) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12685058205) (lf 1144014371111813174) (lf 12685058205) (lf 12685058205)) (node (lf 6376054863) (lf 8855401021365870575662) (lf 6376054863) (lf 6376054863)) (node (lf 115457101795695841518534718) (lf 138001863180336) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 127554691580068) (lf 900815587818102830) (lf 127554691580068) (lf 127554691580068)) (node (lf 98531217821735768159698950) (lf 8855301932278463594524) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986798631) (lf 9298122889031309770816) (lf 7986798631) (lf 7986798631)) (node (lf 3522845) (lf 1098997066737025112) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3457325) (lf 1130538762238869612) (lf 1106053)) (node (lf 59926403915789) (lf 1144021519413788718) (lf 59926403915789) (lf 59926403915789)) (node (lf 13490512069) (lf 7084306415907579953182) (lf 13490512069) (lf 13490512069)) (node (lf 132506789388457) (lf 9298167931624653324364) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9961593105863866925062) (lf 3473755) (lf 1107986671322202124) (lf 9961593105863866925062)) (node (lf 93091568025198314593337380) (lf 123158389325902) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 117112149942421) (lf 7379517376979811090472) (lf 117112149942421) (lf 117112149942421)) (node (lf 9372026984762366017710) (lf 137999849668620) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 237595) (lf 112163273506892) (lf 1108013059601662000) (lf 237595)) (node (lf 101717107875993) (lf 1080956279747117096) (lf 101717107875993) (lf 101717107875993)) (node (lf 761939) (lf 1080958476085739564) (lf 761939) (lf 761939)) (node (lf 1144050111280234678) (lf 891797948437413910) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 88858040197222780681601030) (lf 900812289282998307) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819292319) (lf 1080976070956417100) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 9298167918430513791028) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1024065) (lf 1130522266074546232) (lf 1024065) (lf 1024065)))) (node (node (node (lf 1409359877) (lf 3424567) (lf 828752495148040200) (lf 1409359877)) (node (lf 61026184060943) (lf 1008906383028650038) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679437) (lf 7084369466302363254814) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 9298239994716249522262) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108257235091) (lf 3342697) (lf 7305658333195195957270) (lf 117108257235091)) (node (lf 9002839869819446395028) (lf 1135024762163740739) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 8265096200508301541416) (lf 1761367) (lf 1761367)) (node (lf 132507192107241) (lf 135250333057036) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10551960982613777399830) (lf 138548666662979) (lf 9002902928456405270596) (lf 10551960982613777399830)) (node (lf 1548467) (lf 810743600639279150) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 7379517380278345973806) (lf 2056403) (lf 2056403)) (node (lf 958521) (lf 1130512369127571492) (lf 958521) (lf 958521))) (node (node (lf 8486322021408760414342) (lf 783720897659125804) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630403) (lf 1135024764043100246) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 8855446061760190873654) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 1130533261996294212) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 1044936275599491080) (lf 4764803079)) (node (lf 62125695688749) (lf 963877535526600768) (lf 62125695688749) (lf 62125695688749)) (node (lf 100949364644899552838074382) (lf 8265096195010743402526) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127639725) (lf 137998775795720) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7822230220957885309060) (lf 3391869) (lf 8707691955289546227748) (lf 7822230220957885309060)) (node (lf 105015777091751) (lf 1144052854756982908) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415303) (lf 8855220876281263800364) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566549) (lf 127553751547918) (lf 8389566549) (lf 8389566549))) (node (node (lf 1008911880251736216) (lf 1008892084880957468) (lf 9076870070726705397868) (lf 1008911880251736216)) (node (lf 4362575917) (lf 1008905282778824756) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 7896107279136445759534) (lf 15101305045) (lf 15101305045)) (node (lf 2056427) (lf 1044926383417786406) (lf 2056427) (lf 2056427))) (node (node (lf 31338833158153) (lf 1080971124496269356) (lf 31338833158153) (lf 31338833158153)) (node (lf 7822338331541218279556) (lf 7084333436405832597532) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 963875879145553984) (lf 15906676901) (lf 15906676901)) (node (lf 3244303) (lf 1130534361642156102) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1188989886728839172) (lf 3408207) (lf 1108015258624950280) (lf 1188989886728839172)) (node (lf 7717969971) (lf 1008916280780783688) (lf 7717969971) (lf 7717969971)) (node (lf 14295916691) (lf 9297933724652820332584) (lf 14295916691) (lf 14295916691)) (node (lf 69826572574799) (lf 129752774836232) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 6715326495144419672198) (lf 107213659242536) (lf 7969885243834116915238) (lf 6715326495144419672198)) (node (lf 35737953558581) (lf 774706007527227422) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973401673) (lf 8265006130714777223212) (lf 5973401673) (lf 5973401673)) (node (lf 7986896951) (lf 1130512368053829652) (lf 7986896951) (lf 7986896951))) (node (node (lf 99517413531813) (lf 107212987547678) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980091037) (lf 954868684320047168) (lf 16980091037) (lf 16980091037)) (node (lf 8523603999) (lf 9372026949020989390894) (lf 8523603999) (lf 8523603999)) (node (lf 1148555360443678910) (lf 118755510911024) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 3154485291) (lf 918841538044854318) (lf 3154485291) (lf 3154485291)) (node (lf 963880284776317062) (lf 7822338307344378200092) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257863) (lf 9298239982621621616704) (lf 15638257863) (lf 15638257863)) (node (lf 3473695) (lf 1130538760896692312) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597573) (lf 3522863) (lf 1130538762373087342) (lf 1597573)) (node (lf 90673421238057828838834188) (lf 1008905283517022260) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638012103) (lf 7084324430306089467934) (lf 15638012103) (lf 15638012103)) (node (lf 1080992019110461608) (lf 1080981565829988430) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 82814444134824463330082835) (lf 3375457) (lf 91262686642190) (lf 82814444134824463330082835)) (node (lf 134702591025331) (lf 139651063988302) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704738771141) (lf 8855301938875533361192) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144045712696983726) (lf 107762541953036) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1269907) (lf 116559172534356) (lf 8560172056890246201400) (lf 1269907)) (node (lf 106115288604825) (lf 810742501127651372) (lf 106115288604825) (lf 106115288604825)) (node (lf 1007691) (lf 8855401020266358947884) (lf 1007691) (lf 1007691)) (node (lf 974965) (lf 1130531059885998102) (lf 974965) (lf 974965))) (node (node (lf 100617059377319) (lf 1008898681950502947) (lf 100617059377319) (lf 100617059377319)) (node (lf 17114325151) (lf 117657945423950) (lf 17114325151) (lf 17114325151)) (node (lf 1876163) (lf 864791189248278582) (lf 1876163) (lf 1876163)) (node (lf 925793) (lf 1071957876786708536) (lf 925793) (lf 925793)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 882796790993436680) (lf 2483134469)) (node (lf 91276186993368266130636814) (lf 1080963973643788342) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12249124504285601153036) (lf 7527136360068471586846) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68727060930637) (lf 9372081028500401651824) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 99516071190661) (lf 3309933) (lf 7231952421693516349462) (lf 99516071190661)) (node (lf 31339772796967) (lf 1135030262339436640) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426915254295) (lf 8855446054063609479208) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507124990184) (lf 90170355646478) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1302685) (lf 139651064201342) (lf 9002983993249698086980) (lf 1302685)) (node (lf 1564851) (lf 95667712802862) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 9297978763947629002798) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 860249) (lf 1071946881670430756) (lf 860249) (lf 860249))) (node (node (lf 31338833174565) (lf 878307491996762156) (lf 31338833174565) (lf 31338833174565)) (node (lf 46734412161093) (lf 1144037460855996512) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 7896107289032050409536) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 1130537660042870852) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617434119) (lf 3162439) (lf 1062957271447273480) (lf 2617434119)) (node (lf 62125695672361) (lf 1008913531800387648) (lf 62125695672361) (lf 62125695672361)) (node (lf 16175079625) (lf 8855446048566051340318) (lf 16175079625) (lf 16175079625)) (node (lf 139104396091565) (lf 10402267144) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 30238650327047) (lf 3359103) (lf 7969885242734605287460) (lf 30238650327047)) (node (lf 100617327796375) (lf 756690509506084892) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 7822230229749414133804) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576213) (lf 138004682096654) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 417827) (lf 1134992876326379548) (lf 417827) (lf 417827)) (node (lf 8389107765) (lf 864791194214334518) (lf 8389107765) (lf 8389107765)) (node (lf 14832803997) (lf 9371846805035894243374) (lf 14832803997) (lf 14832803997)) (node (lf 139104664527037) (lf 1130534359494672422) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 57728186064937) (lf 1144021519279570988) (lf 57728186064937) (lf 57728186064937)) (node (lf 1630279) (lf 8264952078723155656732) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1144019866924728384) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 1107994368239648838) (lf 3293461) (lf 3293461)))) (node (node (node (lf 42333143932939) (lf 3391829) (lf 90163174998028) (lf 42333143932939)) (node (lf 16308936883) (lf 963882476215304259) (lf 16308936883) (lf 16308936883)) (node (lf 1744981) (lf 7084333443002902364200) (lf 1744981) (lf 1744981)) (node (lf 61030076637231) (lf 134150821412872) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 7896026205551489900678) (lf 95667712712750) (lf 882806686598234160) (lf 7896026205551489900678)) (node (lf 4362543159) (lf 864778000074801182) (lf 4362543159) (lf 4362543159)) (node (lf 123709622509781) (lf 7527172396562072010796) (lf 123709622509781) (lf 123709622509781)) (node (lf 69826975260759) (lf 1130533258775068692) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 125906229469349) (lf 1008913529518686238) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592287) (lf 1135012669415194688) (lf 4362592287) (lf 4362592287)) (node (lf 17114587295) (lf 7822284277342989189172) (lf 17114587295) (lf 17114587295)) (node (lf 1040509) (lf 129752774836272) (lf 1040509) (lf 1040509))) (node (node (lf 15772000427) (lf 1008901984982138926) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 963856087936253980) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 9298113886230101524552) (lf 16040911015) (lf 16040911015)) (node (lf 3195173) (lf 1130534363923857512) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597575) (lf 3309873) (lf 90162369511432) (lf 1597575)) (node (lf 129753983303844) (lf 1135006073083625524) (lf 129753983303844) (lf 129753983303844)) (node (lf 128107668906181) (lf 8264916051025648255006) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992018976014504) (lf 1144037459110920270) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1220629) (lf 3162467) (lf 882806686598234126) (lf 1220629)) (node (lf 101716973625493) (lf 1008922877850550356) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206549) (lf 7822320299542938452008) (lf 134705007206549) (lf 134705007206549)) (node (lf 62129856946225) (lf 138003205521420) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 51129237020685) (lf 123155503644707) (lf 8781541992974418231352) (lf 51129237020685)) (node (lf 864792845495894168) (lf 918828892184739884) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1810635) (lf 9371954890327439704108) (lf 1810635) (lf 1810635)) (node (lf 974953) (lf 1107970730551590934) (lf 974953) (lf 974953))) (node (node (lf 127004935774343) (lf 1080956280485314600) (lf 127004935774343) (lf 127004935774343)) (node (lf 12953559225) (lf 139648178307150) (lf 12953559225) (lf 12953559225)) (node (lf 1892547) (lf 8265042165009354391606) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 1130538758749208632) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074183301) (lf 3506491) (lf 101158828245000) (lf 11074183301)) (node (lf 131404458746023) (lf 918839882200670272) (lf 131404458746023) (lf 131404458746023)) (node (lf 15906480325) (lf 8265006123018195828766) (lf 15906480325) (lf 15906480325)) (node (lf 68726792429613) (lf 138005084799003) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 117108525670533) (lf 3506547) (lf 6789149506826970382372) (lf 117108525670533)) (node (lf 65424767508503) (lf 1144037459110920259) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151174) (lf 9372026945722454507560) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577896691) (lf 8254783502) (lf 16577896691) (lf 16577896691))) (node (node (lf 1581215) (lf 864780749122306076) (lf 8781623065464292442182) (lf 1581215)) (node (lf 1466539) (lf 1080959578282000430) (lf 1466539) (lf 1466539)) (node (lf 8389402717) (lf 7896071250339426730030) (lf 8389402717) (lf 8389402717)) (node (lf 13872483031964266987576) (lf 137999849750566) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 26940786663433) (lf 918841537910636588) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681079912863791333380) (lf 7084261378811794538524) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 9371846814931498893376) (lf 7852564517) (lf 7852564517)) (node (lf 3260681) (lf 972886381565771846) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13355901063) (lf 3342663) (lf 1062958370958917640) (lf 13355901063)) (node (lf 91882494649641645491191848) (lf 1135012670153392192) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 131956429390024) (lf 6641602578033813061672) (lf 131956429390024) (lf 131956429390024)) (node (lf 139104127393965) (lf 107762541953032) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 100615582834835) (lf 3473791) (lf 972868784883105830) (lf 100615582834835)) (node (lf 135801968320663) (lf 918820096091717660) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 9297969755648862617644) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664461493) (lf 747682760227078164) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1466531) (lf 774708756708950046) (lf 1466531) (lf 1466531)) (node (lf 12953559221) (lf 963870386016665654) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 7896161322331974303790) (lf 6510338135) (lf 6510338135)) (node (lf 1139548160517701820) (lf 1130538757541249062) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 128104447402149) (lf 864786790463569966) (lf 128104447402149) (lf 128104447402149)) (node (lf 47834057990151) (lf 864776895597117468) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274535) (lf 9298113881832055013440) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 1062968269717995608) (lf 3391773) (lf 3391773)))) (node (node (node (lf 42334217805837) (lf 3359063) (lf 1107975676205760524) (lf 42334217805837)) (node (lf 8929043885775664726162) (lf 1080976068271767619) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 7822203205952626606120) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203907735787) (lf 10401988620) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14563877015) (lf 100066498117686) (lf 1107986671322202160) (lf 14563877015)) (node (lf 3825639465) (lf 963857191877132318) (lf 3825639465) (lf 3825639465)) (node (lf 123709622493385) (lf 918828887218683948) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204310421719) (lf 738675561106538518) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8412526040113757855906) (lf 1144001175226966046) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228243487) (lf 963880281621315656) (lf 4228243487) (lf 4228243487)) (node (lf 1843423) (lf 9298023803242437673012) (lf 1843423) (lf 1843423)) (node (lf 1040497) (lf 134150821412912) (lf 1040497) (lf 1040497))) (node (node (lf 1417261) (lf 1080959579020197934) (lf 1417261) (lf 1417261)) (node (lf 57730333745223) (lf 8855392004271011168284) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266164902) (lf 9371954905720602493000) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162407) (lf 1130538761970434152) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90119) (lf 3326247) (lf 1108015258624950299) (lf 90119)) (node (lf 59926672416805) (lf 1144009971319816227) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259970569) (lf 9371954881531346681884) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 8265096220299510841420) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 43432789794827) (lf 3359067) (lf 891813885987192844) (lf 43432789794827)) (node (lf 64325255864357) (lf 116553870327875) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400518164) (lf 9371729708147047514152) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140203773485231) (lf 137998775795724) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14564139161) (lf 109964250251336) (lf 1044943972181000240) (lf 14564139161)) (node (lf 101717107974297) (lf 819747501359153192) (lf 101717107974297) (lf 101717107974297)) (node (lf 1008925627905540248) (lf 9371864818334892130348) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 140204310192311) (lf 1130504671606538262) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 30239724216359) (lf 819747494782369827) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575583) (lf 954875281389813836) (lf 12953575583) (lf 12953575583)) (node (lf 827427) (lf 8265096207105371308084) (lf 827427) (lf 827427)) (node (lf 8523620417) (lf 1130511270958104632) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 7158066364012550996100) (lf 3522869) (lf 891795194289242120) (lf 7158066364012550996100)) (node (lf 26941189349415) (lf 900827140072210486) (lf 26941189349415) (lf 26941189349415)) (node (lf 15772262603) (lf 7084360459103108497438) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 8855446079352376918102) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801187861) (lf 3211625) (lf 9002983966861419020308) (lf 46732801187861)) (node (lf 6936804533563976614036) (lf 1008923970718318659) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9002984002601856041108) (lf 8265060171711282511912) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129722695729) (lf 138004682096652) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1302559) (lf 131951596798019) (lf 8560181070686570725444) (lf 1302559)) (node (lf 1007667) (lf 1080958478770372652) (lf 1007667) (lf 1007667)) (node (lf 2056415) (lf 7527082325669036064814) (lf 2056415) (lf 2056415)) (node (lf 7986683961) (lf 828752499644497956) (lf 7986683961) (lf 7986683961))) (node (node (lf 6715398561535624495238) (lf 1144021519011135528) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 614467) (lf 1144030863786229844) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 8265096208204882935862) (lf 1990851) (lf 1990851)) (node (lf 3260675) (lf 1044942876092203076) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 882806686598234120) (lf 1006706695)) (node (lf 130854635823270) (lf 954868679756505152) (lf 130854635823270) (lf 130854635823270)) (node (lf 12322920488879339946054) (lf 9298077834343338311710) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104396091627) (lf 85222083428360) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7822230220957885309074) (lf 3187075) (lf 1044925280483147812) (lf 7822230220957885309074)) (node (lf 93696104703966975552176150) (lf 1144046257687216240) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038389123694614) (lf 7527055302971760164908) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007157) (lf 108862053597198) (lf 2007157) (lf 2007157))) (node (node (lf 1581209) (lf 954870333855924252) (lf 9076861052532334362712) (lf 1581209)) (node (lf 2056347) (lf 98966247686196) (lf 2056347) (lf 2056347)) (node (lf 8389369933) (lf 7527172397661583638574) (lf 8389369933) (lf 8389369933)) (node (lf 2072827) (lf 891803996086911014) (lf 2072827) (lf 2072827))) (node (node (lf 31339370061861) (lf 1008900880973979692) (lf 31339370061861) (lf 31339370061861)) (node (lf 125907571875973) (lf 7527046286976412385308) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241445) (lf 9298077853035035983936) (lf 15638241445) (lf 15638241445)) (node (lf 3244301) (lf 1062958374113345606) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205152082650513412) (lf 3490125) (lf 1098997064119549960) (lf 9740205152082650513412)) (node (lf 1466419) (lf 1144021520621748288) (lf 1466419) (lf 1466419)) (node (lf 5839151123) (lf 7895981175048344272936) (lf 5839151123) (lf 5839151123)) (node (lf 9298226494919463764140) (lf 138003205521416) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 100615985488019) (lf 86871619690526) (lf 9076626837863919976486) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 1134992878205894684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 864785691690139692) (lf 48934106603593) (lf 48934106603593)) (node (lf 1103514964915290292) (lf 882790749048438804) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 88255274378863047984037892) (lf 864777994370547742) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980091061) (lf 900825488791502912) (lf 16980091061) (lf 16980091061)) (node (lf 6376054815) (lf 8855446057362144362542) (lf 6376054815) (lf 6376054815)) (node (lf 140204310388959) (lf 108862053597232) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 127555698237606) (lf 900827139535339566) (lf 127555698237606) (lf 127555698237606)) (node (lf 127008023060679) (lf 9298023790048298139676) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 8855446067257749012544) (lf 6912794663) (lf 6912794663)) (node (lf 3359007) (lf 1130537661385048152) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3506477) (lf 1099009161364930670) (lf 1138821)) (node (lf 90671650296583557193433100) (lf 864790095440904244) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 119310502125765) (lf 7379454321087469649950) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108474212521) (lf 9371954907919625748556) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1543675923) (lf 3490139) (lf 1108015258624950284) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 131948912164931) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510599237829) (lf 8264961092519480180776) (lf 121510599237829) (lf 121510599237829)) (node (lf 1080995317913796782) (lf 10402267148) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 253979) (lf 10939990094) (lf 1108015258624950320) (lf 253979)) (node (lf 106115288703145) (lf 1134999475275661352) (lf 106115288703145) (lf 106115288703145)) (node (lf 761931) (lf 7896161321232462676012) (lf 761931) (lf 761931)) (node (lf 1112522164304265398) (lf 1130512368188047382) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 88859811084653856798556166) (lf 900812295390167080) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17114325175) (lf 1135019266484961356) (lf 17114325175) (lf 17114325175)) (node (lf 1892581) (lf 9371954894725486215220) (lf 1892581) (lf 1892581)) (node (lf 8389533793) (lf 1044936279022436408) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 2483101701) (lf 3506487) (lf 972867685371379720) (lf 2483101701)) (node (lf 25841409253391) (lf 1008906378532118582) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551661581) (lf 8264961087021922041886) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 9298240000213807661152) (lf 1941613) (lf 1941613))) (node (node (lf 99516339626131) (lf 3178861) (lf 828744798566744086) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 1080987066810892384) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106587207) (lf 9298113868637915480104) (lf 48934106587207) (lf 48934106587207)) (node (lf 16175194349) (lf 138005219033100) (lf 16175194349) (lf 16175194349))) (node (node (lf 10551960982613777399822) (lf 138551552573564) (lf 8560262135479863541828) (lf 10551960982613777399822)) (node (lf 1548459) (lf 819750799894036526) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 7896026214343152943150) (lf 1728667) (lf 1728667)) (node (lf 7852597337) (lf 972867689868099620) (lf 7852597337) (lf 7852597337))) (node (node (lf 8486322024707295297670) (lf 878297596391964716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 1144031963297857622) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 9298167919530025418806) (lf 7315726437) (lf 7315726437)) (node (lf 3449251) (lf 1071964473856475204) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1543626759) (lf 3227973) (lf 891820483057057800) (lf 1543626759)) (node (lf 35737416622121) (lf 1008911876090232867) (lf 35737416622121) (lf 35737416622121)) (node (lf 1679561) (lf 8855392005370522796062) (lf 1679561) (lf 1679561)) (node (lf 139104396091621) (lf 90170355646472) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1237015) (lf 3416479) (lf 9076626836764408348708) (lf 1237015)) (node (lf 101717107859607) (lf 1144052852273938499) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 9371729710346070769708) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566517) (lf 138004279394318) (lf 8389566517) (lf 8389566517))) (node (node (lf 303139) (lf 1008913529384468508) (lf 9076897092324469669996) (lf 303139)) (node (lf 4362575901) (lf 1080962876816883764) (lf 4362575901) (lf 4362575901)) (node (lf 16980386013) (lf 8265042160611307880494) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 1130531060959739942) (lf 2072701) (lf 2072701))) (node (node (lf 57728185999397) (lf 1135014320024813612) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412634141899923931268) (lf 7379481341585722294300) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 1008911876090347584) (lf 16443547845) (lf 16443547845)) (node (lf 3424531) (lf 1098987171132375110) (lf 3424531) (lf 3424531)))) (node (node (node (lf 1006739467) (lf 3457359) (lf 882786895388639244) (lf 1006739467)) (node (lf 92487031301390908245950482) (lf 1135017070347386952) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309215443) (lf 9371720700947792756776) (lf 16309215443) (lf 16309215443)) (node (lf 69826572574767) (lf 138004547862536) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7895918115861830975622) (lf 94568939978796) (lf 8560181054193896308774) (lf 7895918115861830975622)) (node (lf 31339772813353) (lf 783713206781984798) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510288981) (lf 8855301941074556616748) (lf 6510288981) (lf 6510288981)) (node (lf 8523800663) (lf 1044920335634071572) (lf 8523800663) (lf 8523800663))) (node (node (lf 95119098552453) (lf 954849988058832926) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564735) (lf 963875883574804544) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 8264961099116549947444) (lf 17114603743) (lf 17114603743)) (node (lf 1148555360443547838) (lf 138003205521456) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 90068884478223274941366282) (lf 107214061289518) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1035937878814244998) (lf 8265060165114212745244) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257831) (lf 9372026958916594040896) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 1062977065811017832) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3178801) (lf 1130538762775740532) (lf 1138823)) (node (lf 130304812884133) (lf 1008905279020490804) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906183) (lf 7379472335485979164702) (lf 128107668906183) (lf 128107668906183)) (node (lf 8855486620552901755048) (lf 1135024762163740750) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10134659219) (lf 3408225) (lf 828753594659684366) (lf 10134659219)) (node (lf 134702322573477) (lf 963886874261880899) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307415701) (lf 9298023796645367906344) (lf 119311307415701) (lf 119311307415701)) (node (lf 1974385) (lf 108862053597196) (lf 1974385) (lf 1974385))) (node (node (lf 1269899) (lf 116558433779779) (lf 8781532985775163473976) (lf 1269899)) (node (lf 864792845495992488) (lf 819749700382408748) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 104576584825608356753915930) (lf 9298122878036193493036) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 7986913385) (lf 1062934734277804054) (lf 7986913385) (lf 7986913385))) (node (node (lf 96218610196615) (lf 1008898686447255592) (lf 96218610196615) (lf 96218610196615)) (node (lf 1581121) (lf 123155503644750) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 8265006136212335362102) (lf 1876131) (lf 1876131)) (node (lf 925761) (lf 1130534360702631992) (lf 925761) (lf 925761)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 891803990382395400) (lf 4630618117)) (node (lf 91277957943850287122169870) (lf 1144014371850010678) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939107644646129676) (lf 864777995108745246) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68727060930605) (lf 10402881544) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117108257235077) (lf 3162479) (lf 9076770944255903072278) (lf 117108257235077)) (node (lf 31339772796951) (lf 1135030259721961539) (lf 31339772796951) (lf 31339772796951)) (node (lf 47834326425623) (lf 9298167911833444024360) (lf 47834326425623) (lf 47834326425623)) (node (lf 1990771) (lf 91269867290638) (lf 1990771) (lf 1990771))) (node (node (lf 12953313437) (lf 756694358065217564) (lf 9076861041537218084932) (lf 12953313437)) (node (lf 1564843) (lf 954858788715397166) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 9371765740242601426990) (lf 1810525) (lf 1810525)) (node (lf 860217) (lf 1098968479434702884) (lf 860217) (lf 860217))) (node (node (lf 22542605918217) (lf 900827139401121836) (lf 22542605918217) (lf 22542605918217)) (node (lf 55531042086981) (lf 1135039057694261360) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693637) (lf 8265042170506912530496) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 1107993270875504708) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764917767) (lf 3227975) (lf 1098986069003108360) (lf 4764917767)) (node (lf 62126769446957) (lf 1080969474624847936) (lf 62126769446957) (lf 62126769446957)) (node (lf 1843401) (lf 9298167906335885885470) (lf 1843401) (lf 1843401)) (node (lf 132507057627309) (lf 16844718088) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47832447049751) (lf 3383707) (lf 8560262117887677497380) (lf 47832447049751)) (node (lf 135801968418983) (lf 783712107270357020) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571270) (lf 7896017206044386557996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664576181) (lf 134150821412878) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1351843) (lf 1135014318951071772) (lf 1351843) (lf 1351843)) (node (lf 4094009373) (lf 918834389742878774) (lf 4094009373) (lf 4094009373)) (node (lf 16980353229) (lf 8265060175009817395246) (lf 16980353229) (lf 16980353229)) (node (lf 1139548161054703836) (lf 1098969578946330662) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 57727649128457) (lf 819750794189783086) (lf 57727649128457) (lf 57727649128457)) (node (lf 47834058006599) (lf 7084369465202851627036) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449944167) (lf 7896161332227578953792) (lf 7449944167) (lf 7449944167)) (node (lf 3162391) (lf 1130538759688732742) (lf 3162391) (lf 3162391)))) (node (node (node (lf 42334217674763) (lf 3424597) (lf 828752495148040204) (lf 42334217674763)) (node (lf 12282388627) (lf 1008918477656555596) (lf 12282388627) (lf 12282388627)) (node (lf 64327403610181) (lf 7379481348182792060968) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826438291535) (lf 138005084798984) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7896026205551422750854) (lf 107214061895726) (lf 891813885987192880) (lf 7896026205551422750854)) (node (lf 3825655849) (lf 900806797093830686) (lf 3825655849) (lf 3825655849)) (node (lf 119311441764553) (lf 7822320301741961707564) (lf 119311441764553) (lf 119311441764553)) (node (lf 69826975260727) (lf 1071941933398343700) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 99517413499013) (lf 1080950779504255006) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523358271) (lf 1144019868669952064) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 7896071253637961613364) (lf 1843297) (lf 1843297)) (node (lf 8523849841) (lf 138004547862576) (lf 8523849841) (lf 8523849841))) (node (node (lf 11745452171) (lf 1008901980485607470) (lf 11745452171) (lf 11745452171)) (node (lf 48933166964805) (lf 1008892084881047580) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 8265105225299742343240) (lf 16577781959) (lf 16577781959)) (node (lf 3227941) (lf 1099005862830047336) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204363) (lf 3309875) (lf 91262015356936) (lf 1204363)) (node (lf 129754989961386) (lf 1144013272338382900) (lf 129754989961386) (lf 129754989961386)) (node (lf 15638143177) (lf 7084333437505344225310) (lf 15638143177) (lf 15638143177)) (node (lf 1925227) (lf 8855446078252865290324) (lf 1925227) (lf 1925227))) (node (node (lf 29139004465171) (lf 3195235) (lf 891813885987192846) (lf 29139004465171)) (node (lf 134702591025317) (lf 1080980466318344259) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 7896107275837910876200) (lf 134704470204565) (lf 134704470204565)) (node (lf 7584211049) (lf 127553751547916) (lf 7584211049) (lf 7584211049))) (node (node (lf 10478164998020038606868) (lf 123156242301024) (lf 9076770962947600744504) (lf 10478164998020038606868)) (node (lf 864792845361676440) (lf 94568201175084) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 2056413) (lf 9298239971626505338924) (lf 2056413) (lf 2056413)) (node (lf 974937) (lf 1130538756467507222) (lf 974937) (lf 974937))) (node (node (lf 100617059360903) (lf 1080971124227833896) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115624304824) (lf 963886878691082324) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892515) (lf 8855337975369133785142) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 891820488761327684) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 107756703318024) (lf 13221666949)) (node (lf 104465350082726) (lf 918841539252813888) (lf 104465350082726) (lf 104465350082726)) (node (lf 1062970472097464516) (lf 8855301933377975222302) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792233005) (lf 10401972232) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136348821) (lf 3252619) (lf 7969741127546529169444) (lf 117110136348821)) (node (lf 65424633159703) (lf 1144037463741677664) (lf 65424633159703) (lf 65424633159703)) (node (lf 103366625961301253300994070) (lf 9372080988917983051816) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662515) (lf 16844718094) (lf 16443662515) (lf 16443662515))) (node (node (lf 1843359) (lf 864776894858919964) (lf 9002983994349209714758) (lf 1843359)) (node (lf 1466523) (lf 1135002773810544686) (lf 1466523) (lf 1466523)) (node (lf 6510321693) (lf 8265006131814288850990) (lf 6510321693) (lf 6510321693)) (node (lf 2056315) (lf 828753601303609382) (lf 2056315) (lf 2056315))) (node (node (lf 57727649128487) (lf 94568939372588) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681115941660810297348) (lf 8264852999531353325596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 7822338327135587500096) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 1130522267014070342) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13356032135) (lf 3457353) (lf 1098987168514752520) (lf 13356032135)) (node (lf 11216124826914795126824) (lf 1135012667535679552) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 5839167571) (lf 7084324435803647606824) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368016167116) (lf 138001863180296) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 118207768879251) (lf 3506559) (lf 1044926379994775590) (lf 118207768879251)) (node (lf 7010591510958326464662) (lf 954848893110747164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 7084369473998944649260) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664330421) (lf 1130494775867523092) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1351717) (lf 878296495940796446) (lf 1351717) (lf 1351717)) (node (lf 12953559213) (lf 1008906382290452534) (lf 12953559213) (lf 12953559213)) (node (lf 6510338127) (lf 8265096203806836424750) (lf 6510338127) (lf 6510338127)) (node (lf 9335178535360133824700) (lf 101165472088112) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 128105521160359) (lf 878307492130979886) (lf 128105521160359) (lf 128105521160359)) (node (lf 98530627489893313900199942) (lf 7822284264148849655836) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927751) (lf 9371900858127027437632) (lf 7449927751) (lf 7449927751)) (node (lf 3440925) (lf 1130533263338471512) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9887652997285959254020) (lf 3408215) (lf 828753594659684364) (lf 9887652997285959254020)) (node (lf 1482805) (lf 1080976073842098252) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632900) (lf 7895990182247599030312) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192090799) (lf 16844439564) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 119309428007063) (lf 100065759223862) (lf 891820483057057840) (lf 119309428007063)) (node (lf 4362543145) (lf 1008893188150919198) (lf 4362543145) (lf 4362543145)) (node (lf 123709622493337) (lf 7822338316140471222316) (lf 123709622493337) (lf 123709622493337)) (node (lf 140204310421687) (lf 1130494776001740822) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8412490009117514285188) (lf 774711505823563816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341871) (lf 1008916277895102536) (lf 8523341871) (lf 8523341871)) (node (lf 15101305049) (lf 9371810779537410097204) (lf 15101305049) (lf 15101305049)) (node (lf 1040481) (lf 138005084799024) (lf 1040481) (lf 1040481))) (node (node (lf 26941055131661) (lf 1080959575597277230) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933166964745) (lf 8265105201110486532124) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 9372026963314640552008) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 1071986464089030764) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155655) (lf 3244331) (lf 1108015261108060268) (lf 155655)) (node (lf 33538393350157) (lf 1144009973803499566) (lf 33538393350157) (lf 33538393350157)) (node (lf 57730333745161) (lf 6346436652957855711262) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789404841) (lf 8265105227498765598796) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 43433863667727) (lf 3391835) (lf 972878680487821324) (lf 43433863667727)) (node (lf 64325255864341) (lf 117653516173379) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771155) (lf 6715425583125804515368) (lf 134704738771155) (lf 134704738771155)) (node (lf 140203773452463) (lf 90170355646476) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 972878684850667668) (lf 112161126023244) (lf 1044953867785797680) (lf 972878684850667668)) (node (lf 106115288719529) (lf 954855490180513832) (lf 106115288719529) (lf 106115288719529)) (node (lf 1008925627771322520) (lf 963864884029276204) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 1144050111280365782) (lf 882790749182656534) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 30239724199943) (lf 864783498371137576) (lf 30239724199943) (lf 30239724199943)) (node (lf 17114341567) (lf 963882480644571212) (lf 17114341567) (lf 17114341567)) (node (lf 843843) (lf 8265105214304626065460) (lf 843843) (lf 843843)) (node (lf 1024113) (lf 891813891691561016) (lf 1024113) (lf 1024113)))) (node (node (node (lf 1089541) (lf 3359031) (lf 747687700647411720) (lf 1089541)) (node (lf 26941189316623) (lf 100060793167926) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758980235) (lf 8264952079822667284510) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 9298167937122211463254) (lf 16040943819) (lf 16040943819))) (node (node (lf 10182981059645083369476) (lf 3228009) (lf 9076861015148939018260) (lf 10182981059645083369476)) (node (lf 9002857885867424759972) (lf 1008923977362178134) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 1008898681950814248) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7584194609) (lf 134150821412876) (lf 7584194609) (lf 7584194609))) (node (node (lf 34636696838159) (lf 131954482806896) (lf 8707755023276515573828) (lf 34636696838159)) (node (lf 94905178124558540946620442) (lf 1135001674298916908) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826971) (lf 8264952088618760306734) (lf 1826971) (lf 1826971)) (node (lf 958569) (lf 882795697320525860) (lf 958569) (lf 958569))) (node (node (lf 8486322024707362447522) (lf 783720896249823267) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 680003) (lf 1008923974476496982) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 8855401025763917086774) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 1130531062973005892) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 891813885987192840) (lf 1543577607)) (node (lf 26941189365801) (lf 963875884313002048) (lf 26941189365801) (lf 26941189365801)) (node (lf 12322848423038629232654) (lf 963857187447881758) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 132507057873069) (lf 137998641561608) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7822230218758660702340) (lf 3219847) (lf 7969822192339821985828) (lf 7822230218758660702340)) (node (lf 93696104730989123407757334) (lf 1144046255204073539) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748167) (lf 7822203208151649861676) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566579) (lf 138001997414414) (lf 8389566579) (lf 8389566579))) (node (node (lf 1843353) (lf 963856087936163868) (lf 9076897081329353392216) (lf 1843353)) (node (lf 9224227824150015983770) (lf 954862087250280500) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241755165) (lf 900815588220796974) (lf 6241755165) (lf 6241755165)) (node (lf 2089211) (lf 1130512369261789222) (lf 2089211) (lf 2089211))) (node (node (lf 26940786647049) (lf 1008913530458210348) (lf 26940786647049) (lf 26940786647049)) (node (lf 125908377247941) (lf 7895981168451274506268) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 9371864829330008408128) (lf 16443613413) (lf 16443613413)) (node (lf 3162383) (lf 1130533262130511942) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740205152082650513412) (lf 3539277) (lf 1108004263508508680) (lf 9740205152082650513412)) (node (lf 3691421747) (lf 963880284506996808) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 8264916056523206393896) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007367613317292) (lf 127553751547912) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 100615985488007) (lf 107212988153886) (lf 7305793449980110340134) (lf 100615985488007)) (node (lf 9076653868811560468630) (lf 1144000077460652060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401685) (lf 7822284272944942678060) (lf 5973401685) (lf 5973401685)) (node (lf 1135041811574325428) (lf 1130511268542185492) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 88255274414891845003001860) (lf 878307491057238046) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12684992669) (lf 918839887301017664) (lf 12684992669) (lf 12684992669)) (node (lf 8523604047) (lf 9298167915131978907694) (lf 8523604047) (lf 8523604047)) (node (lf 140204310388927) (lf 138001997414448) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 127555698237604) (lf 918829986595848227) (lf 127555698237604) (lf 127555698237604)) (node (lf 127008023044231) (lf 9371810766343270563868) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040927463) (lf 9298167925027583557696) (lf 16040927463) (lf 16040927463)) (node (lf 3408159) (lf 1108004265991782488) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 1130537662861443182) (lf 1204357)) (node (lf 90673421238059478307651620) (lf 878307492533633076) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128106595147973) (lf 8264898036627138740254) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789159081) (lf 1008922871206674510) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3422724115) (lf 3539291) (lf 747687700647411726) (lf 3422724115)) (node (lf 93091568025198314593222676) (lf 138546787237955) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134705007239381) (lf 7379562412976084877352) (lf 134705007239381) (lf 134705007239381)) (node (lf 1144046262788374702) (lf 16844718092) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1286299) (lf 10201186371) (lf 7305793459875714990136) (lf 1286299)) (node (lf 106115288703129) (lf 1144006674530418728) (lf 106115288703129) (lf 106115288703129)) (node (lf 778323) (lf 8265096202707324796972) (lf 778323) (lf 778323)) (node (lf 1144050110474928310) (lf 1130522263792844822) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 88859811120682653817520134) (lf 900827139132686376) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819226783) (lf 1144026465739718732) (lf 12819226783) (lf 12819226783)) (node (lf 1925349) (lf 9372080995515052818484) (lf 1925349) (lf 1925349)) (node (lf 8389533761) (lf 1130531062167699512) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 4630585349) (lf 3522871) (lf 91262686642184) (lf 4630585349)) (node (lf 34637770711055) (lf 1008913531129298998) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124504285601153092) (lf 8855256897381701435422) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68726792478797) (lf 9372026976508780085344) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 117108525670547) (lf 3195245) (lf 972859988790083606) (lf 117108525670547)) (node (lf 9002857885867424645268) (lf 1080987063388209219) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254343) (lf 9371900844932887904296) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175194345) (lf 85222083428366) (lf 16175194345) (lf 16175194345))) (node (node (lf 86441664369572064459407374) (lf 139648916717694) (lf 8707836088069808390212) (lf 86441664369572064459407374)) (node (lf 1548443) (lf 864786796167823406) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 8264961095818015064110) (lf 2056395) (lf 2056395)) (node (lf 7852597305) (lf 1044925283906158628) (lf 7852597305) (lf 7852597305))) (node (node (lf 1384489) (lf 864785697394393132) (lf 1384489) (lf 1384489)) (node (lf 1728707) (lf 1080987066072694880) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 9371954895824997842998) (lf 7852597349) (lf 7852597349)) (node (lf 3482023) (lf 1130534361507938372) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617368583) (lf 3293509) (lf 972885277557686280) (lf 2617368583)) (node (lf 62126769446959) (lf 1008911880586788928) (lf 62126769446959) (lf 62126769446959)) (node (lf 1843405) (lf 8265105202209998159902) (lf 1843405) (lf 1843405)) (node (lf 132507057823917) (lf 91269867290632) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 30238650327059) (lf 3506557) (lf 7305793448880598712356) (lf 30238650327059)) (node (lf 135802102669479) (lf 1144052856904466556) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415255) (lf 7084360466799689891884) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852433461) (lf 129752774836238) (lf 7852433461) (lf 7852433461))) (node (node (lf 319523) (lf 1080949679992627228) (lf 319523) (lf 319523)) (node (lf 4094074925) (lf 1135006072345428020) (lf 4094074925) (lf 4094074925)) (node (lf 14832804045) (lf 8855337970971087274030) (lf 14832804045) (lf 14832804045)) (node (lf 8389566573) (lf 1062940781927301158) (lf 8389566573) (lf 8389566573))) (node (node (lf 57727112224777) (lf 1144008874291871788) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670170696942895236) (lf 8264925057125391384604) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 1080969471202017344) (lf 16443547813) (lf 16443547813)) (node (lf 3195157) (lf 1130537660177088582) (lf 3195157) (lf 3195157)))) (node (node (node (lf 111062084173963) (lf 3539279) (lf 891794094777597964) (lf 111062084173963)) (node (lf 12282405043) (lf 1144024269602144328) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 6641611585233067819048) (lf 14430134419) (lf 14430134419)) (node (lf 62129856700463) (lf 130852286480392) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7896026205551489900690) (lf 107213927677996) (lf 8560262118987189125158) (lf 7896026205551489900690)) (node (lf 3825655861) (lf 810734804546256926) (lf 3825655861) (lf 3825655861)) (node (lf 5973385289) (lf 9298023798844391161900) (lf 5973385289) (lf 5973385289)) (node (lf 8523800631) (lf 1130531059751780372) (lf 8523800631) (lf 8523800631))) (node (node (lf 125905692598437) (lf 1008895937332641822) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592311) (lf 1008911879848591424) (lf 4362592311) (lf 4362592311)) (node (lf 17114587351) (lf 7527136372163099492404) (lf 17114587351) (lf 17114587351)) (node (lf 1148555359906676926) (lf 127553751547952) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 11745468587) (lf 954858784151855150) (lf 11745468587) (lf 11745468587)) (node (lf 8486466154191170060422) (lf 9298077833243826683932) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577847527) (lf 9372081002112122585152) (lf 16577847527) (lf 16577847527)) (node (lf 3522847) (lf 1130533264412213352) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204359) (lf 3211569) (lf 90162369495048) (lf 1204359)) (node (lf 103365704237220) (lf 1008913530995081268) (lf 103365704237220) (lf 103365704237220)) (node (lf 14564270277) (lf 7527046288075924013086) (lf 14564270277) (lf 14564270277)) (node (lf 1049465172316979368) (lf 1080987063388209230) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12013723795) (lf 3473761) (lf 101158828245006) (lf 12013723795)) (node (lf 103916265447589) (lf 1008922875703066708) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771093) (lf 9371810772940340330536) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856946281) (lf 138001997414412) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1286173) (lf 117658684162134) (lf 7969885253729721565240) (lf 1286173)) (node (lf 864792845495992472) (lf 864785696656195628) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827037) (lf 8855446056262632734764) (lf 1827037) (lf 1827037)) (node (lf 7986913369) (lf 1071941933532561430) (lf 7986913369) (lf 7986913369))) (node (node (lf 127005338443943) (lf 1008898681950724136) (lf 127005338443943) (lf 127005338443943)) (node (lf 4362543153) (lf 131951596798030) (lf 4362543153) (lf 4362543153)) (node (lf 1925351) (lf 8855301946572114755638) (lf 1925351) (lf 1925351)) (node (lf 794689) (lf 1130537659237564472) (lf 794689) (lf 794689)))) (node (node (node (lf 4630683653) (lf 3440955) (lf 972868784883023880) (lf 4630683653)) (node (lf 91277957943849737030778894) (lf 1144021519950659638) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 13758980293) (lf 7822284265248361283614) (lf 13758980293) (lf 13758980293)) (node (lf 62129722466349) (lf 10402881548) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117110136316053) (lf 3285391) (lf 9076861016248450646038) (lf 117110136316053)) (node (lf 31339772698647) (lf 1135030264486920288) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426781003799) (lf 9371954888128416448552) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986913395) (lf 137999849668622) (lf 7986913395) (lf 7986913395))) (node (node (lf 1302681) (lf 783712100156727324) (lf 8560262136579375169606) (lf 1302681)) (node (lf 1564827) (lf 963865987970154542) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 7379562416274619760686) (lf 6510321749) (lf 6510321749)) (node (lf 729145) (lf 1107975678689460260) (lf 729145) (lf 729145))) (node (node (lf 57727112241189) (lf 918828887084204067) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412128261) (lf 1144046256949018736) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693605) (lf 8855337980866691924032) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 1107993268728021060) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4765048839) (lf 3260743) (lf 972886377069330440) (lf 4765048839)) (node (lf 62126769446953) (lf 1080969471201927232) (lf 62126769446953) (lf 62126769446953)) (node (lf 1974473) (lf 9371954882630858309662) (lf 1974473) (lf 1974473)) (node (lf 139104127590605) (lf 101165472088072) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10256632915856606773254) (lf 3408255) (lf 9076861023945032040484) (lf 10256632915856606773254)) (node (lf 105015642742935) (lf 819740904289386524) (lf 105015642742935) (lf 105015642742935)) (node (lf 8191327264458147414166) (lf 8264952087519248678956) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 134706483601589) (lf 135250333057038) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1368227) (lf 1144000075715338268) (lf 1368227) (lf 1368227)) (node (lf 8389107757) (lf 100065759313974) (lf 8389107757) (lf 8389107757)) (node (lf 16980353181) (lf 963865983540903982) (lf 16980353181) (lf 16980353181)) (node (lf 1139548161054703804) (lf 1130537658029604902) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 57728185999369) (lf 864786790262095907) (lf 57728185999369) (lf 57728185999369)) (node (lf 43435608825863) (lf 8264961085922410414108) (lf 43435608825863) (lf 43435608825863)) (node (lf 7986815079) (lf 8265096213702441074752) (lf 7986815079) (lf 7986815079)) (node (lf 3277079) (lf 1044953871208480856) (lf 3277079) (lf 3277079)))) (node (node (node (lf 24740957888517) (lf 3490133) (lf 1044925280483049484) (lf 24740957888517)) (node (lf 16308953267) (lf 1008918473160097859) (lf 16308953267) (lf 16308953267)) (node (lf 48933972254741) (lf 7527055300772736909352) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826438094895) (lf 135250333057032) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10268893333) (lf 98966986489908) (lf 972878680487821360) (lf 10268893333)) (node (lf 35737953542185) (lf 918821195603345438) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311441764505) (lf 7896107278036934131756) (lf 119311441764505) (lf 119311441764505)) (node (lf 69826975031351) (lf 1130534358286712852) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 125906229502117) (lf 1134993975838007326) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309039) (lf 918844285347528776) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348696) (lf 8265006135112823734324) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 8523849825) (lf 130852286480432) (lf 8523849825) (lf 8523849825))) (node (node (lf 15772016811) (lf 1008913530592428078) (lf 15772016811) (lf 15772016811)) (node (lf 57729259987013) (lf 1080949679992717340) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 8855446071655795523656) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 1130537662458789992) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597579) (lf 3391797) (lf 3221340168) (lf 1597579)) (node (lf 1062952877763674276) (lf 1144013269854871604) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044953874296258756) (lf 7379481342685233922078) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7449976939) (lf 9298167936022699835476) (lf 7449976939) (lf 7449976939))) (node (node (lf 46731190509587) (lf 3309923) (lf 1108015258624950286) (lf 46731190509587)) (node (lf 134702591025301) (lf 1135023667417153620) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406084) (lf 8855337967672552390696) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856913457) (lf 138004279394316) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10478164998020038606860) (lf 123155503644739) (lf 9076861034940148318264) (lf 10478164998020038606860)) (node (lf 516147) (lf 954857689203769388) (lf 516147) (lf 516147)) (node (lf 1810587) (lf 9372026947921477763116) (lf 1810587) (lf 1810587)) (node (lf 974905) (lf 747687708499165220) (lf 974905) (lf 974905))) (node (node (lf 127005875364007) (lf 1134999476013858856) (lf 127005875364007) (lf 127005875364007)) (node (lf 1597507) (lf 1008922874964869204) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 9371846809433940754486) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 1130512371275055172) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 3375425) (lf 108856349163528) (lf 13221798021)) (node (lf 1071961176664260774) (lf 105558351306816) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 43435743043599) (lf 9298023791147809767454) (lf 43435743043599) (lf 43435743043599)) (node (lf 110016824881924623630630956) (lf 16844423176) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 117110136283269) (lf 3309943) (lf 8560036937906308562980) (lf 117110136283269)) (node (lf 93694038668630720082395158) (lf 1135039058432458864) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151126) (lf 6641611587432091074604) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880275) (lf 101165472088078) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286297) (lf 918841536836894748) (lf 8707908146763358076998) (lf 1286297)) (node (lf 2056371) (lf 1144009973065302062) (lf 2056371) (lf 2056371)) (node (lf 6241820749) (lf 8855301942174068244526) (lf 6241820749) (lf 6241820749)) (node (lf 1024123) (lf 1130504672680280102) (lf 1024123) (lf 1024123))) (node (node (lf 31338833174537) (lf 107213927071788) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115943859833552900) (lf 8855148809891132719132) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 7896125303430559924288) (lf 15906709733) (lf 15906709733)) (node (lf 3326217) (lf 1044943975603830854) (lf 3326217) (lf 3326217)))) (node (node (node (lf 108862792450183) (lf 3162443) (lf 1044953867785797640) (lf 108862792450183)) (node (lf 11216124835161333678124) (lf 1135014321366990912) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7718215763) (lf 7379472340983537303592) (lf 7718215763) (lf 7718215763)) (node (lf 9298240007368016167084) (lf 108862053597192) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 100615582834823) (lf 89620667891740) (lf 1107976775717486630) (lf 100615582834823)) (node (lf 9076653869361651925158) (lf 963856092365504540) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 7527091331768779194412) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135041812513980628) (lf 85222083657748) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 29140078370853) (lf 783713199668355102) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980123837) (lf 1080963976328511542) (lf 16980123837) (lf 16980123837)) (node (lf 8523620447) (lf 8855392014166615818286) (lf 8523620447) (lf 8523620447)) (node (lf 2089087) (lf 138001057775664) (lf 2089087) (lf 2089087))) (node (node (lf 128105521160357) (lf 900815587817930787) (lf 128105521160357) (lf 128105521160357)) (node (lf 98531217785703672605851654) (lf 7896071240443822080028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927719) (lf 8265105220901695832128) (lf 7449927719) (lf 7449927719)) (node (lf 3473693) (lf 1071975468972752984) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9887797112474035109892) (lf 3424599) (lf 127550328537100) (lf 9887797112474035109892)) (node (lf 29140480991253) (lf 1135019269370642508) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632852) (lf 8264925063722461151272) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203907735783) (lf 85222083428364) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12416393365) (lf 105564056256576) (lf 972885277557686320) (lf 12416393365)) (node (lf 11511056563710617616424) (lf 1080950782188978206) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 119311307448473) (lf 8265060173910305767468) (lf 119311307448473) (lf 119311307448473)) (node (lf 135805995245751) (lf 85222217875478) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8412526037914533249156) (lf 783718705078321192) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341855) (lf 1080973871933161544) (lf 8523341855) (lf 8523341855)) (node (lf 1843421) (lf 7822320306140008218676) (lf 1843421) (lf 1843421)) (node (lf 1040449) (lf 135250333057072) (lf 1040449) (lf 1040449))) (node (node (lf 59926672416811) (lf 1080971124630487086) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729259986953) (lf 8855401011470265925660) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161833) (lf 1008918473160114252) (lf 7584161833) (lf 7584161833)) (node (lf 3227943) (lf 1130534364192292972) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p32766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x231c45747c7918a1f1a92bc2090b6a10b492b47d78096023415e84b90fae48fa931c14f24c548e62e192388ff71fec46292818f6a018291cc495247120ce46a8833064d490e1119242a4ff053c113800123f2062a93ec477006e029a93dc74f1a0548de0a781bb246d49e635d8706a4ef16fc31186ab0cc149d62ee844307bd49ce04391eca4e3055c8c244a9a432022a252c4a50a3212a292fc05724bd49be1ae8216a4db17a48d543cf87520f3a935c3df24d3022c3e58854a4cf17a430952658c2616a40fb867d0485498e0c6826123df47bc3fd47d5918a1f52930c0f905a20c6a92fd231245601aa92ec0f7017501ae0a7806aa4b71d8492cc2291909495e30f8640a4ab023406c52178bd60eac20a9216a4a7166c2ce8024a4a30e8c15e921f247e48ae9158858a37f0eac2f48415237d47a68f48000a49f012c91842d98d7a0d1a16ac2d505b20d1a45fc6ab24910bfe1cb82fe913b231c44e858a8df317841d1921f0972216437c8891117d06ae0ab81aaa28f212c03145e3829e0124035c5e3228d01a63118660800301a4000806aa49b0b3c0d5524b874200bc1de52498c461a32923c6ab0bce1a32922c1fb0cc1490e34a923aa4730ea491c51f58fb61f9a425d1f51095490601784dca47300f491c523f829e17940c751c58bda471291ec8950aed48ee1cb8260a473106c1e75237844e063291ac3a3029e17940c783e1056212ac386523390b248ac0c652318746178425783e0a45f002c00d85cd09260f3a916c00b002e040424a80c2a457224440152298452063226ec3a10b7211d41de44db89b6148426e522780ba465a912c4f708ce1362911c6bb0b9a16a2910c477077945661d49158916f0af445b521f8bc212e41f0521d9152019c172c8910f790b8e171833305c9486e2e08616916f053c45b52198ffe1f2e45e87caa42f13341f75215801e002c0755213829e06fc0c69211a3f2019a45bc5db00a6063a1f4c3ab07d120060a7808d056e063c3ebc0d910020abe45b87d685570abc19582aaa30b01748c2520f89960fa2373c4190b861842371c6e30f221e1465e46e3996a1de465b40f38a3a145c1c6876c81df03cc00b80ee8ccf1b9c2c886e28cc7199c2c78662901722e4405520d8ba20602905c48b0a65482635d86e0a40f1aec2e686e0a40b0e2416e52038b4e0092455c83d115505960a6803304160592387c6bb0dc91c2e38585990e1d06b62fb81ac9057230c41551098e121c1c16d84d688d311a436150f7a1ee4422900c15903e200928f6c04b23d9451e15c818ea24317941efc3a307bd4476890872f0e5a4472890d1210e72451a8ffc3a300ae0f828fec32f0682085a8fdc1570be616a2876c049009643b28fcc6910f6947de03287f38fe647d646387b6903322f440c51f38c0606348f8c691114547be4628814a3db0e8c1ef91eb80ca47a642988c50f6921d646188748d7f16a43a486bf0a65479e20d86109183179c30947ad8f5a23021ddc3a1077547964628852a3c705340b251e1847a1a328efc5e70c21477636e8758812b0254061476f8ae60e4c3b751db8e8e15bc382876ca3b31dac1678244a3af04341bd80870259475636c86d30b51474e3a383870edd474625f91cf91021fa23adc5550eb5032e3a287590eb61aec2e385a8818b031400780caa39b00f41e5510b810a1e863db879f80121e843cf5109a20e43e4392910aa1ef473487b87232211473639c872121f5472e1c88770a393170c1e451c78b8a076c30a51c582ae0b340ee81aaa38716cc0b251c187561fe23e9c38d0ed51ea63d487d2a37f132c1f751bd85b646aa8ddc277068d46e61d584130bd60fba8dbc26f05bd1dc63a38770906322dc41843eb87560faa8dac3a902aa00fc01251b3881e469a3e7c8c70f9d22d646288b4a3633b4c7688532a35f174401f83cc909f224442751ad918e1fca8d5c6bb0e190fae266841107d546a620991a78bd6468a3fcc4cd08220fba3d5c7ab0ff101be08a806ea34b0eac1f551a387560fb28cbc3ab232d1f961c1839c816b02d43f251a1888e467e3d787eaa33b15bc8cdc7470edd46663a381ad0be617dc3b851978bf20fb28cac5f70355464e0ab81ac8177025407540b591aa224a057c0bb015e0092055c0ab016a00928c8c1ef04850fc61d583f0a31f0eac2fc83f0a31b055c2fc81aca31721343e2c8bd0f8921a646a88688fa322dc3e848b1917a22c2412c6bb0dbd1ece3d98824a3131d143ad5187918e212a8c2c5f90355460e449887b91aa21ea436c7db11291ebe3d7886c91031eb443f482d910222644165181909e22443fb517f86ba45b28bec82111861f723b5c7470ed545ee42588c7114945e62ff815f218945de311865ea2eb07bc11f461b8bd2184230cc6190b1a186a8b9c58d0b1e1a228b8c5ef0e1145be0ac815b068d45b60f7821ca2d70dbc8ad516990821f6e46687daa2cf05ac1b08216903f233440f5165875a0ebc299516389ce117423f516184de457e0f78361068d457608585490239456e13382c2a2b317341e7489b8fe21a4646287fa8d1f1a3c2cb8690908b1ecc42248138f66204a3cec79d1136162a407c8b9101d455e23384a2919723344655155907e454e46a87e48fdb22643f648d391aa234a3f0c36104311ec63d887e0a2a304342b083730255453e31583410a65) (ReplayFast.packedGroup 6 0x103c90d52f584620194979d1f9031946e697a92f922924bcc8dc53058bda171430b51b9a5f24524013800b035e41ac88681bb03a2071c878911f21ae17b48e2803b0b8a06ac85b90a70562011c04680630f6a1f5406c84ab237245042589145083a185a981c41d0c314bee2f584150c2d4a7694e914ca5eb452c835908d25ea4bec979d2f321ae17141f981af20d644340dd90f125fb17b430b52f3a5e641aa97ad06b25fa450497d906b25ea41ac0d7900b200e44340dd90f100ba4b52980c40f07994be697c906aa5ff17e40d452fda0d64bdc84f52fba2924be60ea910ca5ef00a4977c04525dd4bd686b92f3838e4432978c4570c2d4bbe4299274a5db10ac22d52eb8066080c8f152e989560f8a973c053056e063a972c5ed24354b8e137838905c14b862c691a2a5bf0d848b65157816e455a06ec0dd01314b762e2817ca5b746b44528602a5b3080c8c052d788ee0ef28c0c5bd23c646041de52d58bda17148b0c1ab035205fc8b0817ca5a717440bf52d1866a0872967c5d102f94b362ed81c3031909fe3db87b5235a1a440b391e3031a063c1a7827f03d60ddc3d2849190520b0a1dcc03707711226248848881af023406b522980aa48a28dec5f723794b2e3f1811ea59310ac32e52c787020e723e6c21310161f32934c05124ea08ac93452c584de0a92961c5f703514b0613b8468a57f07dc2d452bd89d22ea28c5c5b500da00d4104808123160eea95dc73321894ae609292b18aea052a948c5e70b7e1aac309528b8b7e184a1dcc477077149fe1c68346911f188c44752798b720ef292bc18f24560f82928c5b1118548de113818c8953179411384a8a333089c8cc52358bd2185a919c5e924f1488e85d81bd2181487e2c183baa2b312748ac52198ae604c2795cf291e5614ca909c33b05cd2dee2748b7aa3e717641ef51e7809e089c2ed818ca3bb16c430151d9a45648fa8b5d16b2241470e2e483cca333022c90c818ca2d7216c402818ca17f43140dc90be895312a40c847d18fa200221f7c5f907dd453e2f583ee8107020c3cf510980ae48d246ac5f7221123360dd927e918f012490948c5871a4762461c5db23e522f62d6928a9177177491946f980aa1be245cc157233122863a5914e913f011494848998d36495a448c049246d223e1d49222911b015c928488b8746487a443c14d238522163a291dc90ef170c8f3411d82160472094c10d025104b6086812c8ea31cfc3a84163829a058a0b4c14d02d105860a6816082cf05340b3411f8216047a090c10b02410ee61d083b8877f0e841df486585d645aa097c10d025d04ae086812a8323053c0c8418b829e062a1f0c3a307c106360a7818c8ec71d043b143dd87460f721f1c3a307c5211e20092b0905f211c41747ef908e1fba3f1c8470fc520d644c883490c7226443b483d913221923dfc83d0f7d1e9e44887a690b3224442c485f9172218a42ec8b910b9024e46180929043230c410481d919a20723d2c8cd0f4920de46a8836904f235441341ed917a07b23e1c8c70f85108e46284228f3723143cd46b991761ae22c5c8a10b1520ee44f858a8a2b223c28a48399116145241bc8850a2920d64468514903b221c28a442390be108a193c83b064d201e41b83268f9b20e419347a5906a0c9a136c81d04d907b640381ec81271f3404940098f4a00223d1c7a300111e6e3cd80088f4f1e9c00452b78be20fa293ac05124e948fe02b923ea49f0ff4927520d82aa4832234c74908d105962db8164a243015c890475b8e8a1d6a8ebc56923ad47361d491cc87d7016c1f551c9875247228e0c05b2381471e2f691c68133044c04c46c38e921b0a0fcc15903f11da63a387688edb1d1c3b641a982ae06a20d3c157034d10a61d684288247043c091418182aa06020bfc15502fd05ee0aa817a82fb05540be41a582ae06921e5c3a907950f461d483d08c571d2c31547598e8a1d623abc7450ead1d563a2875487df0eac1f7427b82b609ea0bcc15502f104c608881308ebb1d143ae43cd87520f321e4c3a90791465602c919489a717d426951c580b247128edc38d23b51dbe3a3876ea31b01748c651af875246ba95ac33b066a0b7a959c46709a9088616891aa8437086c1968220a443100491052b1806e48828f9c1bd23e54abe2f891a2a2c30e248b04805907a2012945c1d3251547ce0a782290d3e47ca8f8d1f10c054ab642c8891255722a4954c6a90c054a9e2f786230b5121fe28a887f097d46560ab82db2329366615d84b91b314a963db8062a547055c16785f7034d214e42988c50f6a018a926c1572499483e2fa920ea54301748d14873919a21ca910c3a10b62488294fd169073148a61d19228a41717dc16791aa89331264905529d88f60ef61d083bca5371a74301418f829e063a94cc365068d48ce0a79275046248ca0d6c05902ae0b6c0d65297907a1efc000518582ae461294ac02b00cd48a625883e09113053c914487f90fe230c4445293881a468a8c2c2cd23094a462ed9236a51f16c42ea869f0c051ef645488910f7a0002926c5f724991fe61d585f90ff122ae3df88ab0c054a3645587bea5171a9430152899096019a943c7bd04ba224440d521780b6485a244c4890a654a162f583ed87560fb2269c3ab00b6134c1f7480180a62002941c54f09450fb61f983ec915f)) (q (ReplayFast.packedGroup 6 0x98488f910d20d64cec86b81c726254cee01d9316a62708ec8a48261223e077498c801720d6427c02293130fee0b9403283f30c314c4e214801704764524130911f130645342dd929da50e4432130c23b229241ac88681d104c2435c016909f008a4c4c3db91ad261a45342e08017085217cc308908d25d616f420c913484c308ec8a4801704c210a294dc5c511814476005817e930717040ee88c0891b076c0bf42a187e61842130c5c503b6230211dd09f04c2123494d906b221a075400087b7235a0114846806d2656435c11d90a7020203fc955911c8477443483581d5253600043db91ad211a4cac86b8029230e10a42f9929d13060a841948335047608740d4800b02f90a8694d906b211a00a494e84290be60a8489a803f02fa0d8496f821d0352069c19d8059060a0b82150d29b085217cc80590070b620ef423d8477229a4514150829d052a03ec1a382e10472069a4c1d18720d600a494e87c302f605fc0fd803f00fa44d41d085b1077a029404f89830f3d4a762d585d10b9e4a7489a531da63a1e7a99cc059059a06aa94dc4290be64a6c835533782ce4cd63fb82e500c14aae01d85cf054605fa246c26120d644340ea80170d522c2a130d06b221a075400b909f085217cc0228261228201741f6848d226a00bc2d880650f6e461c1de91a30822451491090a70d521ce4276911f01fe11545d7529390fa12ea246c4290be609848a0805d0e664a4a130d06b04c2451499a9135091a00a4846448d882e4aac2d585b30b5e435c246914ca55741ac1ff85d9213e011488681d500ca0b9495553358bb241ac1ff910d03aa427c0229333805e4ca603282e511520b2e35491dc84c341ac1ff910d266a1edc8d681d50e72447c0ec90d72656423200bd06b213e011434a8017035e0b2c994933322824cc486b81d9223e098483580452662435c01f85d1266e105c1e7533789261cbc8a65333a666423299ac1af000241aa999c4290be601741f69329035e4434835802900ca1edc8d6932b21ae076488f873925254cae2d992ea87a3174401f83d0a65306bc34a84290be641ac89a8405005e019417288a923ba17648a0805d0e664514983c41123450b2e1658428802f427c8868429002e0b2e3579148802f1cd400b42618e72451200bd06b03aa1a5421485f3008a402c803911f04c2069c93881ab047608e48a080170016016499890b721ae4cac1a3829104f616440bf4261a23e41ac0ea8695085217cc022900b200e0b3416582c9216e4c1c1118239033a0d1c13080272652435c01f803b211a44d4853806d074210142d8808d00ca1edc172879f115216243015329804e41ac0ea85b3266245048d183f300ca1edc8d69287a5d64232130d11f20d60754022932b22820fc48d183f3250e435c01685b300ca1edc3dc91ad1032059c130827d072a0c7427c9328a50f41ac14b908d02f24c940fd9286a65741ac022933121ae0a5c846817903f64caa998c5d907fe4cc2983c2cd216e0b2416584290be641ac02281a9002a002c02e914107fe176498390d7266300b42d98436a60f402c803930703f64234995c5d920d60ffc014806d264a1edc3da82e50f864794454808124524774301842b228a44d42d5841707994c1e0bc817d052e163c0fc8346a54318a40fc529b87e60ffc9509140a37300bc03344c78b3e163c3724429898e10a484691b920d622a41729325213d452e2d985d50d3e4b6c97544c7a29646e421493072292131c86b85b30baa4a6a992c029008a0192263d14b260e452434e9325228a4cac17288a9098d4c9699587b50d22452c8dc906b264a43c4024888922194c96983914922964c9499582e5115210a48a59307229217548dc91dd0c0644d42d585af0e7200fc8a6911f053a07640bf532f83b24612995d06b2656011484f532d899a10341f7532b885241ac846802923720192994c73322894c9e14e817ea64b1a7c88644c78852452c98391490baa46e430191dd0b5616bc89a914d082e12362498439807e0f3a21bc8ab00c910a69839149091a42dc21b90d70b6610a221bd06b091a42dc023908d07e64c1c8a483ff2282101c8a28405226a00a48dc900b200e46bc21b8439098e01848d287b50d224c92246d307229241ac1ff9141080e0fac8a24429a11a41ac01491b9008e018483593072292101489a8407228a0ffc8a083f3211a00a48dc900b200e1edc3da91ad0d22059c9929327091a131c21b91a30b1a165c1e6800d0851123621c848d079247342e690a705124532992d3072292452c835805d26494c9e835930722920ffc8a083f323494c968789325213d131e26484c70a654c9611892cca5274a4c8a2532385360302990c5b110714c7e01e915890730ef41dd853f08ba10cc42f8838a36746cc89a52d583b64b52980c5c3260122262ef8888a60f4c1c84f531d80da423298dd3190b8600f498b83cd21ae10ac1018080a63341ac013802d0056435c853931783be171498ac29b02fd4c1e983908ca623177c448530d850a4c32983d06b221a452c1158045237200a403693130f6a1f1c0458443260e4c42989c06120d54c46835910d008a46e48a584432282469c02e806121e21ed42ef869111214c3e02d91a6a5eb177c01492f4a61b16ec0b3530b88321852212c4250c554c2613782e0a60f104c8a052f98bd6) (ReplayFast.packedGroup 6 0x12c804538b840a1a940e4888713961fd422c8819138e1e5c13149b58b260eac1d4938b041226ec2168f271f3a05f40ed8e5b1f4a0ffc35289b508ae272a9c5ce931d2a3a1c2da817d035e076c71e8e9d005e101402586a5086f176421b49ad9d463a842d6832f068208747468113066e0454744823f045226a41028e8702aa46d40128e9307563a5402b83f7118526a60898115135a26a40125389840a3a1a9c3c115022646d47498e3d080a4e163de8602910b15441b28884a7070a740bd538180f6047a9bfc193061607929b8c53900f6047c8869370a6fb17242e3849ea6f71d2c313c6270a654de60ac815704794dde26d84df08ce141a9bac46709ea12829b1c2a326c54dce0fa8242a6e314e49a3536f8c9a19142d4536d8daa1b6c2d4536b8b32163437253698abe158462040698d5a01a29b3c19304814d961b58758a693155c9a4535f869609249af53638b9e06029b0c30b03320782122c56f0ed90906122833504814d7e0f58210a6bb117441b535b8d064d6295ac193256a08fa9acc391233537ce36686cf1be54d5e2fb81a6a6ab0d7c8c448138ade474a147c34f02be0bec14744498b9605f211ac23510261122245c48b0cc145e6129917881770b3402c80baa6a7021c097534da69a08d29a8c05903494d3e2e5817aa69b1fb4408534b83d6092c108534986d646229a3c42108654d162e38068a687067490253418f4e20ea99fc6fd0e064cf6327931d8c8e16a2943c54d06d215b41c691890eda466c3259286a63707bc1c88242a62f17b4308530f82d60782973c5c9079d4a8614687b38f6621e2097c3790aca0354378812f05864a7641587e8a53317cc0d352878bde032a92bc15d043511ae2358098a1bb06d486e51b38fc621e28d2c2170b9605fa8b9c16b054d456623384d6a29b06141605149816e0aa28a2c653231121be32a821c90d7467c22444b7810e15a43a08677089221ac43787af103a1fbc46d812f096e1d8a41ac83511b9121e2438532a2830f5426142818502084a89ac34f0a7e01ec090c0a50241447e1968183047d204e409886ea21b217c3ef50f18b9e05ea86bc03d238505e601d8178a157033437482e0a04b064c11e4e01860e186268fcccb0cee347a685c5c502f52fde6858e0100f62fda654cca9010e3202811c05b2349014e855805300ae01548114053a15640d40299024a157011c024804b215542de02483fd0bca402a853c5bd25d5427e02280608fe71fcc000508d8bca0632835c6e50dbe09bc94c500ba3d60f82804d1f725d540169508346919b00b48fb932a89930e4c2b9876c893315b43b643cb8d5e1852116c02b252a212c91040d788f649e2049c41b0c2d020e25582b124ad005e835801721e2020c04981b5045a00ec86b4093879641ac84f8045012644d401780650f6a1a4400b90f10932035a256c27d02cd126624c83cb20d6427c0228093226a00bc03287b7235a020c00b90f10b06176c8a4933b253a435a24cc01721e2126425685e50bb645049439148895b0f2c835909f008a024c89a802f00ca1ed4348801701ae43c224cd11f079641ac84f8045002e43c485b82b7119a4432245c59f0dc910a6036818b0112033c3cf43cb812644d483583f92282100c8a28429080a45242f383f307d2132435786110b1e45cc34683910ed9024e049908c845f20cc4048210845b020c00b90f120d606d40df81c321ae447c98b91488127020c01e8093229208bc8ac914d045a1cb48a2422d81264524041803d045e45648a685af002e43c42ed906b0386427c0368495079e0f2c2e8842b21ae122c3fe822c891741ac01487c3235a01fc9868167022e447c134c27d0477040c062422f87e6005c878906b213e024c8a485db03864c943da8691045b224488640938832020c91c914520d608ec8a083fd002e43c42f283a30b8610a42f3909f00da00a401e809b029e01148029009079a10ac3578615035e4c943db87b50f861e7c34891e5010201fc0c6923f24520f841aa822d045e09a42568093100d08ee2e18083247210a42f3803d081e0f3c245823b0a46469c1f4805b09b108ee04185c3007a103c1e784290bce427c835806d00520114805900709321abc30a83e9035e15bc347822300c244343db87b50f861a4498d930f223d020e00b90f120d6427c02290a7005608ec88f81bf00c21edc0419187216e4b9c2c185e50bb645048a4805b242e45148d993198056100c96b52e7a13e41ac022801721e2429c015823b223e06fc03087b50d22035e91b910c81071ed43ea86910f6e053c97382b7011a161c0c5808301ad4c4e1418160a61f005c878906b037e427c022818d0316179415b9141216e4a1e209930e8477429c11d9149250e443221cc5d108714a6e41684bea50f005c878906b038600ac84f80450ff6479a130c6af0dcd08ee00b90f120d608ec86b81b50056427c0228061002e43c4835823b21ae06d484f80450f6e1ed48d68691221a48dc2c192868477443484f801721e241ac0dd81df0b8a00ac02280610f6e1ed48c38691246e160c2c385e522824bec8a2823b011a42dc02d91a707e6103c96b9134847741ac015801721e2053c84f80452639005e835909f008a10a4886801704764524130911f263207744c1914d2626429c99b929b21ad4cde0e385bb05124cda989c23b2292))) (q (q (ReplayFast.packedGroup 6 0x22ce459884f077547be35a879c9a3f16a4682d3830d852fde8d688169373396c01f8e4c8c830d0419b82430c812576166921492b7107490d464192ba19044ad8e4d127226e434d930b17ee009c84f8eb299f73c9c1fc8f2897ef1ee440c8ce31d65256e72681af273207540d485ed1e5d19064ae8641035e4e640e381c9035217b4733464192b624e44ae89b90d364c2c0b287f51032338c720895b127225744dc861f26161a6c2db81650fea22c4320881919c61fdc12e82291d6a10ac172930b065e0d0410e8bf71272009c22b80610096465c7624bf7821e149c19b8bf72336347a4adc93912ba4c2c71e8e870b6e009c0e391e312b61fda671c22b04b926e67998e6f1d46009c0e3816513721fda662c42d18c126e617289b893d706bc4dcc5310a4e147c296909f2361257649c832f068208742988113021e147c2968115236a00ec21e895d1f5a3a8c7378ef5085a08245e289b902e233440528cfd163612840a2810519c60be47c949b998c206ec0ea8f511fe226a62f681a892bb147c2988115022646d421e8939004e0cbc1a0821d0d3626a44dc8e931c7a16d44ae8e890352174c2f68e9d03aa4e1a4aec1bb12b926e610489b9085a33144df8cc50a4e0cdc0d485f70ee2341433b8cfa9373082434d8e5b135a3d040d485f90bda3e747d283ff03aa317c22b8c68935b08a40dd8c5893531a6c01d8115022646d401381af02e226a410489ad1cb626e47a082290bbe012412e91ef031926e60d78115022646d40ec81db1f063e942ea89b90f7a22f24dcc337067a0fcc1ff84071f3a3e848c683ef0bf247044dac4cb05c126b6104810f085a16d444c8cc5178a33444598229109e0eec1df80a51db639140ed84051dd926a60d7869b022a044c8da80271d2638f42da895d1d12076c74e85d5270d257611485df00920634401895b85ca427c73d4939865e0d0410e853102260cdc28f811512b626e40aa815d236a4de49c78025087a0eac4ae8939041226d47518e931d2a3a244d6823f0d3608a474e89ff0c1e38f41fc89e492730eac28f8531087a0d0408783371d423ff47d48fc5135208fc7a7822913d601ec49c49a98bba00d40d781db1cd63fb41fc804b00ca1a7c94691dc92bb0cbc1a0821d13724e3c4ad833712ba3ff49c4824313514e261158ece92bb0cbc1a0821d0a3e14c408a8113137246d421e8155004a4e3c0ae895b066e26d411f895c9373256c1978341043a0cdc4dc938b04864c2c089811513524e244ae8ffd1e6208a47a78157004a166c0d481af271925764d48113022a26fc0ab8025075225729c4c9a91d4608ac73d530ba6164e24750538b9372256c1978341043a14c408983370a3e045421e83a9004a055c11f89bf13524c2c9c58ea0a617080c1048f30937f26fc11582271ea126fe29885270a3e14b475a8229236126e64ad832f068208742988113066e147c08a8f731d1a3ddc79089b9041610f41d4802502ae08fc79c89a9137b08c475c495b865e0d0410e85310226147c08a8111137e3dcc746938f1e42082c4dc843d075200940ab859d12b63ce498581af273605947b287f10bca015c348818d137a021c75c530b82ae3ce42ce859512fa06dc7b786af261526e6790820b022604544dc842d1ec20ea401281570b2a3ce41e684191ca6078c0da897ca71f3a347b9832f06820874089811502aa46d49bc80251ec206bc1d5842d0b6a00d47b293930776214472987bf271d4e4e1fc8e52a7173a2473d8e87044e08144d45379822604549bc49bfa7260cbc1a0821d2716044c08a89bf040a08247438155004a082408a8113040a3a1c8da851f0a6210f47448341066e08f473d9397044e18f44f553979d120d0419783370a3e08f473d82272312280a9bcc17d02aa164c01249bf865e0d0410e938b27264de428f8531087a26fa4dcc113022a26e44dd8024937f0d040898337022a044411e89a912ba00944de895b272e26e24aec111137e26ec4ae9397810e3b042168e7aa6f30cbc1a0821d2716044c08a83a9236a00949cb9378a7334e640d881c71c9d4e6678f81bb1c994e5e20c81e312fa4e5c0e481bd1e3d4e5e79781b11e954de61978341043a045408983a9004a46d49c59379272e25f40f1859d0b2a4e7a9cbc59d0b2a06bc0e481b107963d2a9bcc115022646d478f811502260ea401291b5066e4de4759822713514e4e1978341043a4e2c08981151d423d3c9c9802502aa16542ce8f31040606c44be93991f524e6c7e2939d272e1ff48d6932b1fda4e7e3578610a73b055420c81e2a737468c20781e2a7330cbc1a0821d1e9e055479881b11d42080c4be90a70fe21a449cb8fc52352078a9cbc5e500ae4e429c9c32f068208749c58f4f1d420ea41d58fa91f8a00d42f28057272e3cc410185bd0362478c9c987f0a72f3d3c1d58fc500ae17941d48fa9006a164c0be81af1cd60fe49cac0650f6a4e4e3489391a46e3b3a9c5c113022a055c01283a90756164c9c58ea11f523f1401a93911e6205f40d781db1cd63fb42029329809617649945391a71a071c735538d87523ea42de803507563f1473583f927194e3e0258064a717147c29883a9087a0eac4da82050b6e26ec9c58e931d2a00e49c78e9d0d4a17641fb81c925b6221a9c7c205271d4e2e10283a9006610b49c58fa5271f1abc35389caa71b) (ReplayFast.packedGroup 6 0x11847e2804b07f201920b4c1c7214e1fdc172840502d111860e390a70fee0b949428169a64a3b3a0b0cea1004e00fc01e930b1e6239ac77881c702d205841e24423808e01821e2d09f1d9d058675081c70f6e1ed48d6869123ca478c0b0932b2626160c2d585bb04fa3fb47c8900108463f6c1e28fc525f207747a780492721108e197849307921d6c33343c580960ff49278c5f07c22c64803830b095649b20b4ce6b007e3cc40e38027078a0f0c4ad87b70f6a46b48f291e302c24cac2dd827d1fda4004207841b1f8a3f6c92786e50d76401a002c423127219040028e3d004e398c23092af1cbe188421689b91cb616dc01e8e4502d246b445282611cce1a940e485d907f6180a310c0050c8224e41978341043a38f42118461255e397c7318209004e18844dc8e5b007a39140b487f50f8a390440dc06d01011886298851f07620fd421e8cf288c324e40028e3d0a62147c31083b1085a10f4230462187e626e472d85b70832102c7338e5f0d4a07242ec92db02c911861f98939000a0cbc1a0821d1c7a108c73182091c82462c72d83c319fa2c6c0a384ed19fd108e002832f0682087449c86411c6a138471e8209004e14c4084810f0a3e044440d83b1074216d4216843d136e2f1460b858119fe39042b0853d0aee01b48c5889301020fcc3e087c5255e213472f83bf18ba1e6c23088370c4210fc211481b865e0d0410e89390c82001471e8209004e26e472d815d029a00f420b8e4502d2105c9578e5f07463174720806d103531760288e40915706bc0e48e670d5e4c0a0b4c5b702ba08240b28169035e4e640e482890be6399c90d8e7290373914197833d0fe21fd43cd87c5011a01f4724809f013a03ec58f8b1309260ab221bc4a108ee33f2143c5c10c2100163208939004e001421b8e950be2206c74e85ad03aa22ac14387f723460b944adc3f3000122ae0138113022a46d401d8e931cfe10140ea85f12346104474c922110ef4a5c428481b800a10dc8d48e94886f00143208939004e39ec21b8e9d0bce206c45583f907fa3a4c74c86af10ed22ae01384371d3a012c03287b70f6a461c8d6869112b622ac0ed8e890bca48da4adce870b6e0a1a455c027022604548da803b1d2639fc2da931901ae3a644ad8ea690373a7449c801100260cbc1a0821d066e06bc0dd81c703a23a247438d1f035217149c34287a616478c74340058c8224e4013832f06820874002828710363b2c21bc04b0d4a16b40ea83ff086d206e0258027103622ac7d2803f1e5e071c99a816491570fe48c5481b8d4a16b40ea83ff0bb222ac9924287804e0a1c7df81d510361edc84f8ec4903716b429881130a4e147c2968115230e46b40b28f2b236a3e74216840507750a1e298851f0be2468c1f9840b082210f462e820923160a1c7d282230d4a075412e932505ca206a62ec2091d823b2c21686a508ae3402143c04523163e9414381d5044e4b34321d1f926490a1e0228fa51e823e842d681d50352402479381d90e723e0a002c287038e16dc97587f705ca190449c802723520014804932509fb012c76240058d5e147c19780050eba179c1048341043a13f41fc83fd18ba190c7f14c5d8d5e179c62e88771f613176357851f065e1d74321c6a70e9e347227ec51f065e1d740e385b725d61fdc4278209004e0d0410e8fcd09fa14c428f8877087a3e7421683bf0d96340a27ecfcd02ba0cbc28f833d0a5a3eec2018f9d007a0ab477484a3051211e46694005838e16dc97587f510321f144588209004e13f4040800520120fcc2e085e70412184434a86430f16098a27ec02709fa09862f3826089fb10b42e085b70bce1abc27e861093070e5c67644fd838e0fcc209900900963e72143c6410bce082449c8027065e0d0410e85310226147c2968115130631740d78c6b236a00ec2e2817103be10f414384fd085a3e0c7a086af009201843da869100d63ed435d86e50c22107425044fd865e147c8c484fc8da3043c5e2851f0a5a029467e8b1b09fe128227ec10f178a334428f852d1a061b440528cfd1636128427e878919fd1b466688337067a3b8437082ef0d760b7c66f42878a3e14c421e832f021e14b43ae84a7050e33445e28d0319fa1b440528ef8850f10b47c18fb11dca1abc1438cd90c66336a635c209004e0cbc1a0821d0a3e3c7c0248cc50eba3cd463585e70a62147c357927b0dce10f2662c1af0b8231ac2f386af0dce184479383f30b6a4a241dd4c6b8bce10b41308f2698bb260c1048641065e0d0410e8c5d27324a3262ec2090c8224e41978341043a14c4089851f0a5a04548da803b0b8a10f462e8cc527061d742538c6b03763d0476d8f55085a3c8e23d8cfc98d7318463586330d5e31a2662c2091e7a3e0c0dd8cc498bb0824197833705d207441ce839718b9260e1048641065e0d0410e898303a23c8c946c6af0d4e31a2791c1db130619042f382091272009c759806d0d5e3c8c3db87c3010210b43738f269e470744013909e9307260c0ed81dd1e45260e32085e712720044009832f0682087419b81a91306171494693878b3e49928c5c42d2315260e791924d1e6e1abc98189831e5a1c5c79a528d8bce004c0898115236a17148fd8d051d7e3e0c216918b07e6185a682c33d0a5a49346824d1f867a14b47438e9d1d2217142f6924d1a3d)) (q (ReplayFast.packedGroup 6 0x16842d283c3000a16fc1a0832f0d6205947b483f5109e085c79086610b7a10ac1dd884910a21a448f287bf1ca6493c42b8f7f1eba184c0d781dd22123ce242bc04b0396019a427c3ab1eca0ea47b08f6907ea00d42d28e530096184c0d781df03b63d7479c87f924be1ed47bf869123ca44223fcc1bf00cd058600383c3000a16fc1a0832f0a3e05542d1821702c23da4358841d0cbe1906143875882c33a340aa8f2100660cbc1a082170b46001c1e180050b7e05843e7860f0cc210ac1f981551e4210642098f611eca16f4320884907751f3e2df86d18d6218420b0c1611ca519060ab8f3900ae17940aa8f210226044434891e5245248c41f08eff1efe12ac07a82d105623d740d9923e82c33a340aa8f2102ae3ce41978341042e001c1e18005021e06d44be893502c2105603d844d13210f0e089811524a5001e0028027000e3d841e181af1ca610547b48403091617b42f585e91e723d947bf804910a6493a245c6b1251510de1188f38882b0f0c00281af0d624c0a1f2c5970cc90f0e72983e50bce00142df80110026188c2d483c31ed2001c7b08e8d080646a47b284150837012c20187b70f6a461c8f2924124623dec35d8f7e81773bfc05d8f3887cb001c7b083c31ed2394c2018027000a16fc7468341065e1ac41f2803b042e3c842de84150f6e461c8d6924107760ef40b38f7b085611cc13e848a882b4c9475c43e5800e3d841e18f691ca6100c7bb80271d1a147c2968edf0082128423b80010f6e461c98c858307ca077c0ed8f5d1e7226f446343e59936104c7b292f71d710f0e0038f611d1a0f0c2f385ed0bd63ddc79c8f651ca6015c1fc92f51d710f0e00281658b7e1ac420e8610800f00142df8341065e00fc01e82171e42394c76f800702ca0f0c1f2440f8d5618421f2c41b065e147c358843b050e0f163ac866287873b7c72981110ba6179c2f685eb0bd23ddc79c8f651efe01243eb8eff041612ac1e180fd242a0ac491f880310b20f8c2218eb887873dfc79c8edf1e420cbc19b833d1eba0a940f082df05060ae4643420b82260cdc19e811101da03d407e82de82cb394c0138f6902ca17b42f585e91e723d947bf84af216d059635886e682c316fc049c6b10c29001e293852d035e072c0da8f5d1e7249348e285ed03563dfc77f82b1008e024c7b484d9096649541578857249e3d94207914e800b0d04197821d127200147b98e8d000e3d8401f8f211ca605840b281af039e06d47b78f390b86106c97e4165865e0d0410e8939000a3dcc74680071ec2058401f8027078a3dbc79081650fee0b94729820b02d23d9402583ff00c905a68e0816884173dbc79081650fe21a441058e530a4e0cdc2e983c307fe3d9423085f90bea3ce40f18f7f0ee201240c786ef18d90f0e79083c31ca50f1601f8f211ee63a340b287f705ca1fc4348803d1dbe394c013801100260cbc1a0821d02220f141f28f650bda17a40258f391efe48fc3eb806b05623bfc7ae80fd24290f9620d85c31e423dcc0b287f705ca1fc410585b7029a3b7c197851f067a0f147b283e50d5e0a1c3ae8f7b055a0a243a78cda87cb0e8c7b985310a4e147c29688a11eee16a430f85dd23dd0f1690b816988463bfa0b0ce531ed205a41f983fd080e05820b4ce53007a3b7c7b4803f1e42082c08785270a5a0f0c0d781cf039606d40b48f6f1eba3ce492691c50bda3dfc26c8eff035612cc5e38b211a1a02941828cd487871fcc0b241699ca600fc790803d0a3e14b41e184a318be073c0da8f6f25ca3ce2003c0051d1a3dcc49c80270a62147c29683b10b6a10b421e800704163c8401d8e531dbe05a47b484a108064c6423b8b8510a237c43df800100c606bc0258049008e3d9479c8eff231e0f9407181aa82d3394c013816907e610141fc816182c23dba0b4c3bb10a21efc031804b0092011c7b28f390ff23bfa003c51f0a620ec421e80051d1a3dcc21685b51272009c1978341043a001c01d8e5302d20f147ae8b1b0c8233440b88c6103ae06fc7b78f390bda1b4467983bb10a21efc21b84151eca012c03144379dbe0ec428f852d086e3da2368c3f32435190676f810f178a0ec428f852d0da202946798cfd080a0fe425084f71ede453c7b243c582d2173c76f83b1053a4e0c66881df0da23dbc2028cf282d33b7c1d8851f0a5a3dec2538f22800f147c29883b1087a00147468f731272009c1978341043a01040038e531e4210b42da8f5d0396059463087f703ce213c1dd83f307f205868d38f64800f03fc2168b1a800b00147358005065e0d0410e893902c23ea40098011004e3a840b48f310076001c7f6840503aa16c47788ecf008a4c9411687b505ca3f6c34888a923ce3d3c1e292a888c3104495743c58bae17648038fc5099610441f740079f5205a479883c5000e0fcc1fc91a71f890f162e28337035e06ec0e88f4f1f2217b40d48d0524c9001e7d481691e62171477883c50f6e1ed43dd91870f9e1a4441880d72002001c2308fc50c423d3c0ed85ed02f64e0c0d5827d1f220bfe15882fe8c4317944488ece88c317142f58461082a46fc30b801703b6077c7a7806b1f2111867788fa9021e147c2968fdb09420ee423b841319ea01ec5f440078b8a001c0258049008e3f147a78f1503b6485c0bd8fdb04fa49f20b4c1c7214e1fdc17281691fda) (q (ReplayFast.packedGroup 6 0x3f7c9478fa097d3045408991b503aa3f247ce87bd251d13f63998bcd17d2214400385d7000a263408a8113236a318431185cb02aa149c19b84fd1f760eac2f885a907e21a2437d876c89fb16c431180290b96075423086a909fa174c34682231d8a4c943db87b9230e20641dd825d08564912630cfa108c23e725f4c851000e1ccc5e685d70052045408991b503aa176402580650f6a0b9434891e5115210542558be918c216bc7d889b70e6a1c6c7c18fb50bde44249058f4098c317649544be990a2001c3998bcd0bae075401493288baf045408991b5000e0754002862d1d323a4c01785d71d4611845f48e950bb2012c80545d7800e001434f85d697d300bc2308be91d29305e749884f8b92213a5f4c04b0bb238dc0ea810923da01942b187b7230e39ec21f9320979b001c354898d000e21440ea87330bfa001460b802918c22fa46368bcd1e5931b62088c9f18d7465c0f14c618bb2012c4dc80651e5a0b94454860323ba16ac2d78f271e6a105c21d8c5d89260f2260bc00703aa3a6474385b3178a001c0ea84611d4617549c24be983aa14c4293851f0a5a3cac46680451d892f360ea88cd008a3b224dbc71b0e4e3ed435d8fb08baf07544db83ab022604540aa85cb236a00947498027007639fc00087b705ca461c45480d7251e47747538ea30bae176c3118eab1d121aec8fd49b78226045474a8bc50bb2012c8da8e93005e264690e91dc931b1a544288733000e0014356898d132200143568695000e075429885270a3e14b44db8bc5179a3cac8a58fc8979b00a434a81d50bb2012c4dc80651e660b94454928f0c063c9c39385ab08ae11441e484931e692f167438e951373012c99849b7800a1ab400381d5022604548da89b71d263a8c74a802f251e012c90e49b7822a044c8da869503aa26dc7d68fc90bb213f24dbc115022646d434a81d50baa13f47ce895b1d8113f601491dd11520b9499284fd00c926460ea8113022a3a647ef8fbb005217548a5804b1e5a01948da82e51f4222a48ee498d800a1ab434a800710a2075439985fd022604544c68e991fbe17548a58f2d236a3e848ee88a905ca4c94764498d800a1ab4003862d08220d04087833708b211448d183c30bf208fc4df8bcd18ea35346a28d4703c605c40b68d2319860d449b848518e66001c1a08527066e398c4288e6f131a0eac2088e410486466c1158d530ec2483c73b498d800e21447378e3d1cbe256c720495d80ae230a4adc06d088649a249cc4ab01f603b2463c05124d5214600286231c7a214472d80350b621ccc731800706820cbc28f86a908c21ab472f85d9118e477445288a3230e46b434883bd0776214c239842b1c9a05542e586610cba1d6449c85ef01961aec3729167133924e62ec8527066e1db4344868f0be6088c72780570319231e2938337035e06f40e98e4f1cae17cc92688578eda1a22429c1c9265521463998e631c7a001c002834102260cbc08a91b5042e39342d981c92656452c8d68e6f114a188c42886950c06175c2ec85db0e4e1cd473b8e5f1c9e39cc72b84cb241521462e4843b0cc1213e21d80688f571eac2f985ef1eb11eae80885f71ea1105602583e0859b0a8c06442698c4647ea0b4cf610177172442b40078176001c3998f6e82c313641f840bb800e3dbc7b48161017605a47b28e53035e075c1ff81c31eba3ce49268f7f020a012c013811112ba3bfc11dc853111505a605d8f69000e3dbc72981c31e7217e498340bb800e3dbc0b082cd0176009c7b4800506820cbc28f823b07e6394c20283ff1ec23d9401f843b042e3c841e48493109e059c3fb82e502d2165c3ac86648477001c7b78161059a02ec0138f691ca608ec032873504d23d72166c5b10b663d8401f8f2084d31edc8d69187004e1c6c7bf82cd082a3d84134803b1dbe035c7bd86bb053a1b92134c027021e3c84020826902cd1056013803f007a3c8476f816704fa0a243878f7a859b46b48c3802708e60ef47b0803f1e42213c0b3423b822604440258049008e3d9479c8eff099a03d416d82cd1efe1c8c7ae40bb82c2009c00880131ed2001c7b78005022a04442d5858d0b92172c2e38f611e423dec20a8e530082101411d847301560ef442887bf0f564c347ae80650092011c05d47f3809601240238f651e72461477f423b9ede394c2028f21021e1fcc3fb8167261a09f411d8f5c8fe70b94032804b008e3d948e08efe882b3c840e78e5282c33da40898115082a00942c9811502263da420a802507563d940038f6f000a22847b083f71ca6012c2d88e8d006a147c296816108e60ef442887bf00ca06bc0eb81cf0fe63d747909327094d1fce0d781d7039e3d7498a8f2082c33da40038f6f000a22847b08115022610540128e53118e3a343f98f7b127206bc0eb81c31eba3ce4926816092730eac7b283f71ed2394c01a89351dbe21dc06b49358226043c08080c2882b00144508f61000e3dbc7468341065e055410b8415080a394a20acf6f02aa3c840ab8f39036e043c0f1898d12fa105449a47f39ede22847b083ab1eca3a343728e530fe61cd47ae47f384fa0fdc2d88035053a3c840e787f302cd231e08981150b4a480a450c5c9082e215e21d83cc909f12542498edf05123dea0b0c7151efd001e74681150226001c0b0802507523d8401a83ab1eca) (ReplayFast.packedGroup 6 0x1ee440c89eb1d461a8491d49eb8f7220643db91ad04061f5412e86a11f59260e00286b10b7e19842cb8983000a1ac42df86610b2e184c5e68413083a06ac19b8527000a1ac48cd8115022616fc33085a10b4600942cb859f0dce147c29689eb0e1248cc46a84d705a2078401d817126ea1b924f5c34103560cdc1218bcd082610741f980050d62045408985bf0cc216842d180250b2e1b9c1058007065e043c293833d0a5a044426a845501da0e744f5814a81db14b429384d5004e044c087811103ba077c4df804101fe052c076839500a601943db87b9235a206412c8be918c23a6411d8e9498c3080c7998eb325ea3c7a5f4ceab1f6a1f5479b49eb93d60b7c0f080f50076041a4f5c337067a12cc8c989eb00812f3600286b10b7e19842cb861093d703dc17049e9808a224440182e52352263403246e78d6216fc21d86610b2e1b9a105c0070356001471e8e5b1cde1ac42df8341066e147c296820b0966393c11f822913d2077c9c1933b1ce63914253847b198e357c1298c7a93d316fc35884b31c9e279e11488579cae0cbc19b839d0d420e5c69f44b38bda27a2105ce6f0d6216fc10588570966260e0d7861289671ac4726820b040612cc72b832f066e0e7435089828967149c29681dd249a4ce49818e771c92136473184b318c9215e72682031cde0d0419b8e4f047e08a43508cca841739342e985ed0bd6393c9cc8e5f0452015c853889b031906ae00286ad0356215c105498d931a0ff41fc8fa0931b3e742018fba8c830cbc28f8640927300b40148e8690af16fc03485e7089a18423eac1c7214d082e00281ab109e07240038e9d1cce3e94014820b0faa3cbc85387f705ca215c9928eca90af0fcc1fc92af1f7d1f56733820b0d5a172c4c687d50ba617c42f990ed1e96019442b87b48fab188c35685cb0cbe01a410587d51272279c0228eca93cf172c034842b0c461ab4105884f1f4a149c19b80650f6e1ed48c391e50776160c2dc8ff513ce3bb41dc8fd708c23efc20a84ab0d121a343b681932355279e01d936292733d2c2268049255e01947df87b50bca215e34888911d951f560aa832f0a3e4de40bd80130bc34db43ac420b8c4606bc0dd81c703a23d2c7978f8d02ae17cc2e593791a0a004c2d441ab800a1ab40e480070682044c197811503f6085c2e591b5131a279c4f58e9d1f4a00a41058fd70bc206bc0dd81d118b63d2c7c68ff90be606ac99c8ecb05623c4402284b300c61edc3da91870faa137492a8ff525563bb22f0c1fb0c461ab42e5898d04163f5c08a8113236a3e94014815506820cdc2f085ef10ae3efc20f804b14122fa403287b7230e08f426e8ff50d7616a44c781d9072e3e3242bc5ef07560fc42d486fb0d1117867eb86ad0c46149c19b8ff904763efc2f888568477012c8f5924e841700a42308fbf009608ec2e983c30bde17cc01d8ff91e963bb40dd87d700ca3c443da820b23ca12ac20a423b88c23efc0258029179a3fe42f081af037607447a58f8d267208ec78845e18bc2012c089811100ca1ed48f2888b082a24e47884bcd88c23efc62d8bcd17d1316e0d781bb03a23d2c9268f8c97d3012c014806514121ee4111881904b12f360878111072a0e5c7c68581020a052a504c6ad249128162f3868893d7179c00286ad065e0d0410b85cb0c26076c35686230bce0d0419b91e093cf0724002832f0682085c4f38e6693d3076c30949e78bce172c356861313ce398c0ef87371cad279e2f38164931b045408991b507e64abc16591df1ccd0b2e1f982cb07f2477c7df42cb87e6477c7d241c9800a0d04089832f022a0b2c0e4898d236a085c427498d87e64abc2eb8407080a0ffc63045d79cbe0fdc72d41c985960fcc003800506820cbc2eb82170392101c20283ff131a3a647438e93005a172421d90d7079239fc2498e7b1d4e011499b498d83aa0cbc19e802910a226347998fdf1f5a080c99585c90876435c1e487f71dea124c172900d055a27ac4d5c28918b526360ea869f13ce263479689ab1d91279e34f8f2713563b024c6c69f03aa0cbc19e85c9114210ec01e83c909260ab44c68ed91d5e26ae101932b17ee338a4c6c341066e090c01481d50bfa043c4c682031d6601b4022822b13ce01ec69289ab09f9279e6358bc0935701ec04e89e713d21e7a4c6c69f005207544c687c3235a214c759806d008a08ac03e89a7135632fc04e879e931b00a43db88170846338c12e8eb1265a26fa428c02903aa14c4293851f0a5a3cac7ce8fc91f76080c99585c908760f2434f87f50fee124c40c82e51f9a09742118715044608a47858fd1035a3d120e4c5d7000e38f47378e4d0d3e080c0e4932b0fea20646718e408baf0b2c1f98113022a46d42eb8e5b07ee100472f8e630756483c38d8e768baf045408991b502aa0fcc00383410a4e0cdc20381d5080a0ffc7d08e931f5a3e7401483ab004a00ec77282431d8201b4022822b23360eac90783eb1f6a3c1c3b08423011a282450287a089fb1edc03042cb800e044c08a873310a207545e691b50bae00a427e898d17d2176402580650f6a0b948f288a9059631b694792751d810b2e1658fac931b13f442880070e662f3408a8113236a26340ea8c870f7a31b2643c3ab000e0d0429383370822483c8d187710bf208fc4df85811aa635343c08d4e98db))))) (q (q (q (ReplayFast.packedGroup 6 0x1e861a0833704861ab431180070342065402c8e49096238f402180190016006c197851f03f6085c2e5817f0dce17862f0865c8dcf10ac21d8e5b006a0fd440d87c10f8a4794426921f07c1098600380591c9212c427085270a5a0f4c26b82611cde110c6ab4261800e016472484b109c2149c29683d309ae394c2f982611cce0fec6a584571ac649243528e6a84c317cc00380591c9212c427085270a5a0f4c26b8e3d1ca609843738d4a844313841e98e53000e002c1a083370a3e14b40c18227047a017c11081af273206f40dc8e671cae171407c933b02fe391414e8e73094611e459a422187a6001c0c1805f066e0d0411e8e53044e179471e806d008648dc8cc880308862164737826107c248c42558e770bde1e84733872d1ce6088439a8e568f4317bc35786e72492353c3538e6a84c30fec1fa8e6704c2396a373c4190d5e396c331d249231639aa320c4b1216d186e089810f005624e473f80ff26450fb674e82031e5d06ae0d58e92878714c4293851f0a5a3a541018f2a87733b2c1138f4a8393188c92341ab84063c9a0b0c31103c103b62df86230d56179c320865e808b3ccc7c9933b1de9010602487fb1111001e0e480070356010474e8ff11cce03b402283b91e9606ec02488890ffa200c8d682e51d9605841e1803d00763e943ea8f2e87730eac089811502ae17e4012803d00763e9479781c7214e1fdc1728ecb02c30fb4992404581da07240208e67000e3a740d58ff10682044c1978337022a05841218ecb04560ee402291b5042e3cbc1018c6b18b1011600381c90082399c076834103560cdc0b0824307723a747658ff11dda3e9402291971e9501161d0806d008a00a40a792f51112100c3fe8fd70f3e0fac0468f10877306bc0dd92ff1e95058677680070a4e147c2968411081612841dc81af0376074462d8f4b1f1a17e48c281608773001c74e83f308163e942088fd708ee186c7978ff1021e00043db87b9230e20641dc866300f6115c3508bfa8cc7045408983ab02aa00947f880070cc63b2c1158cc702da31ea331cff1000e088c350825c8c3700a40e392d881db072402081ab06820cdc7df824301d909660e88f8c81db07240208e6703563fc474e800701da055c12c8fa507f2198a12cc0071d3a00140898115075217248da843b004a00f412c861b1fae0ff4331c95b1d95186e20b8c5c84b33bb4797804b00524cdc7fa40ed835607240208ff10bba399c02580071d3a00a41a08113065e04547a581bb0452063440182e500ca0fe47d291b5042e3cbc0f18203135901060d58007000a0d0419783370b7e1ac4020821701da39bc12c861303b6077c727823f13cd09667378115022646d41a083370bda17ac2f483c31c9e08fc01d822904b21e8442b42599c8a39dc72f8e5b0a4e147c2968e6309aa128423b84af1ab503b619783410082085c00286b10b7e06ac00383370486186c12c841d01da471c30a89bf0bd631d40dd879884b3186c003834103560cdc121811502260cbc0208217236a027400286b10a62149c28f852d0cc6174c2f685eb0bd226fc3cc82590ee206ec4f48c85190231e433591b08cc7186c003834103560cdc121811502260cbc0208217236a02740aa80050d6216fc087851f0a5a198c12c81a9137e1b9c0128175007612843cc81bb00922f04637806518f61ed405286911dea4c4475747999d123d447a2895b1d691b9e4df898113da06ec7a88f4508863ad212cc1ab0c36001c1a0833704860454089832f0082085c0aa81fb000a1ac40d7816d03b6000401289bf0f7227fc4f2881908aa09643cc89f68cc7055408981150756104c331461b822a044c19783410082085c8da8155000a1ac42df83f30c3626341d585eb0cc700940b686148c3706ac003832f0682010410b80050d620fcc8e389bf066e090c08a8113236a16fc19e87a101da18542f585e907860b7c0ba839d041607446398c6f05d631c2105cf8707f23e0a076c0050d620cbc1a08041042e1e840d58007238e26fc19b824302aa044c08a816d078600943208a03073a16044ee879113ed0276014802f1d2501060d58341066e090c04e86630356001422686b1000e03b410589bf0081082e0d7861881db0cbc19b898280830014373820b0cc606ac226844f235205144eb86b101da27e430d816500820f0a4fcc32f066e0e7230dc6b10a4e044470081650a0a49742f4937681db00142df8007022604544c689e513c231d401281e10c3603b24ebc9d7131a2cc24ebc6b1065e0cdc1ce87a183be4c0a04ec66303560014373820b089a1ac40038113021e0454088844f2352052c6308be9131a138407d8105020227e44ed8cc113ba34f44eb8d3f183a2f2c4ec80250a7a15842bb825306aa009c020889518e6471c0b887db00a6348408f811d00c201c404e87a093f3044c0878337067a04540888c8704a209546118bd11ab227fc4fe89f91aca27ec2b48373004a14f42bb80270082224c8e3915305ba014c8a8812d1a620184067910a990f332c3cc8cc898c3044c08a89bf02ae471c6438249049e272c6308cf8990f26fc0ab8111190e092c6728c130cde021c7684c878226045452c8db718c300944c681010081260e2f681a903ba0e72331c0050d620cbc28f866313061d625f4ccc31a9e095469b4bcd9e663ca42ee91ec93d7) (ReplayFast.packedGroup 6 0x21c6064207931a081c7bb8fad1dea3f7c0ea822c840f4bbc7b281d5045631d20fec05d25fd07b60f68f3903aa3d2a0f6c1bb03863dba08dc32f068208743298337000e017411e85270d5a26fc8cd8c83190a11643bb8c7e82332f1474e40ed83a23cf2001c0031c8103662df807f8bce103a019c6a904b9000e71e8e53000e002c1a083370006397c02e8e4f047a089c01981191cce06f48f387ff103201fc73580d901da097208cce53000e000c72f805d00b60cdc1a0823d1c9e089c01981fd029e392471e806d0086002c197811b01b216fc08c821703da05fa0fece491c9e0cdc19e8e5705ba06e415b8c7083db09f428f852d25f64cec14e8e631c8a128c7398479011a00c44f781278fa2029a08cd2dd0231046e0198e53000e000c72f805d1c9e089c19b8341047a38f4005832f043a39ac96e820902334e6462c40339ca6001c0018e5f00ba393c1138337068208f471e832f0066046410e8e6b0412046c3538cca8237149c19b84590d5e466c664877d1999046601985bf0006397c2f584130da100ce0d780070006397c729805d1c9e089c19b8341047a38f4021800b065e043c28f81111cce078c0f285db23ce1ffc40c803300fe39ac2e580ed24c609741ca81fb029606042278459053a0f12076c6950d3e39bc2f8924880ff0824352825c806706bc00380031cbe01747278e531cce479c3fe918703ca078c1a0800b065e041407f83111cc639144238e5b08164834004d1af08760872001c00904ae394c001822b1cde17cc11182211cc60f4c1d18e3d00da001c0058341065e0cf401981d903b6399c03f85d11142105c1e7922f043a1254154818080ff0f4c72d807f0bae198a019c5f3000e01647248e3d1ca6010c005853106820cbc28f833d042e393410180330232391408d8e5703ce48e4357841d1cb60a1c0768e73054e39ac21e8285085a334208dc1af0226043c08181dd0186399c23984950bae460472d41198066080c0a681af011a1e6c3f888532626399c0ee8e568013394c001822b1cde08847318e3d06820cbc0888009042e393410188ab00fb301c0438c628013095c7298003045639bc11192990012399c15885f3000e016472482211cc60f4c71e801b00fa396c2eb807f231639ac31185cb0d1647ec3af86b50dfa1be473b4009800e002c1a0832f25ba4a4410e400386820cdc0048243000e095c0ca82211cc638f403e8e5b006a000a03ece3d1ca6001c0058341065e043c19e88a1082e48b4917821d1cd639147398209259e393415688ab1355000e0038e531c7a0f4c1108e6304ae01647248009032a06741a083370486010c00181a10032002c00d8119089a01f208cc3d300fe396c2c0806d08b60fcc20e918b1cce39ac2d8862302321fc4424885304c2393423985cb126a19740bf8e4526da035c73941198bb20e8c8f287c70f360f8404480d50d5228c203fce5b0d5a1abc7358e670bae462a03ece5b000e394c71e83d30442398c12b80591c9200240ca819d06820cdc121804300060e8c036800b0a62147c2158451087a01fc06c881b0f821e6c2c2814d077601f472640d983f61fda03fc849109a1e6c3e2814d010239340fd84488007160403680430016043c0888003011a391449a922d0202125c2398e5b029639cc1ca85b904c2212442687c70f8a2064044825f019e03445af8b0516b6094c27a92ed103501f68e385d71ccd0026003825700b239241108e63074638f40368e351ca6010c0848581077e04140808e571c8a0234018811b0f3600243cf87a30f82205415787c901160224220843f0886049c73781ed00fa036429e853900fd03662bb80d9112501f60188207023201f20f6ce53028a0e5c69e40d98be620dc25a80d905620ad40d38833035e07f412e81ed0d2a1874346411b8212043c088815102a624dc4f8895f0232046c2b08577024e20cc44943bf9666088473185810222043c0a58395000e095c1e983a31c7a01b4729804306820cbc220843f088639bc2f983bf1c8a12a4356825f043a39ac40b8209134e1e82254ce3d1ca60d041979249043a39ac1048b10877f1604005810f126a48b424b84731cb639cc01a85b904c221343e2881904be49247358209085a206a12fc6950d5a097c1048e6a84c3396c1de83bf07e6175c2158e670d5e116a12bc2211cc60f4c1d18e3d00da394c003804300160d0408783370222393c11e805f029e179411380fb0b02052c1ca8257088210fc2218e6f04c21a3c25480ef056206443fe9187166e0f543d08e45126a48b424b84731cb639cc01a92788f431f0c71a810900621e7c3d0807d00fe07ec1048203085639ac72685cb00d11e86048811b106e2ce4373c8930aed12a62938337099e1db2130c6950d5e498c0de8e6684af089c2f284a901160ac43e580ef10aa4ba2110c0070442393c02c8e4909621384293852d07a6135c71e8e5306820cbc0888257044608ac7378261043a39ac1048c19010e341a130c5f31411095e00382211c9e016472484e10a4e14b41e984d706820cdc130819504861b9c2588e3d1ca60d04197821d1cd608246328b21028a33a412b8d130d5e115c73383fb19ed1b9e1a083370486001c0ca80591c7a394c021800b0f421b9c3fbc20308923932373c84f1cb60fd472484b109c2149c29683d309ae33dc3739277083d)) (q (ReplayFast.packedGroup 6 0x149c19b851f067a14b41df85eb0bda137c17380ed053a081c082831b0eb205241ee8504840f147c2968289035e000c1df85ed01da4cec2df8007001605fc14e84a3066e149c2f3877104ae17ac2cb832f0eb21d84103830f07ba4b9c4c68b8287bb165c2df860507b9081e0d7800301da16fc103861907bb113432e40ed87ba03b479c43dd837606fc7ae43bf835e122a166d31d0c250a2611681af0bda122a13fc341066e090c951422da7323ce479081b51ca5089e67d8e4c8317110c46340a18972355a03ac68f0eda00f62f7868c800b39ac01e8fa9044e3cc42de8039029a0e840c583f31c7204240028fc5009608b43db87b5230e46b48f283bd077614fc13f84e1083a3fb42ec81cf23da0f842c281670ac6108422e86cf106e20e4438807508fe02843cf427f807a3ea41138f310b7a00e40c583f3045a1edc8c383bd08e61ed48f291ad08ae00147e28fdb083e49049279001200e17042f486bb0c261b940d784ac845b00147e2804b007a3ea41138f310072062c1f98065038e3dca002c03d1f52089c798803903160fcc2098fed039e0014032822d1de2089c798818b08263fb40e7803d1f5216f401c83f30226043c3db9187235a0ef40b3847304fa11e4064400580860012116c2271e62062c2098fed039e10447ed803d1f5216f401c83f310ee4b5a113c479007a3ea40c583f3044e3fb42098e6b1f8a00bc025822d04fe4aac0d781db0512019a13fc18b044e3fb473584131f8a012c1f98ef104fe06bc0ed929505133dcc7a787b50d22188213fc18b044e3fb420e8fdb045a00f4296851f09421714197817f053a3e4439290070d76462436f422d8316089c7f68e6b08263f14025803d1f5200bc20e8fdb07e640048a39240844f39ac01e8fa90b6217f40aa818b07e6044c0878115005e089c7e283ab0822161c0128fdb077e010c1168ef100ce1edc8c383bd248211cc1669000844f12d42ec803d1f5216c40c583f31d423b3c99282e51152180c3548f72843f012c017806523da1edc3da8441087e461c8f28839082900f6750818b1cd610647f684b5031639ac20b8fdb007a3cc408a8113236a00a42058fc5009610647f685d907e6019c3da91e524523c5402c8ecf0c863d3a01ece6b0052087c778803d031639ac01484191fda105c7ed82270e5a4002113c21f1de2062c20c8fed082e3f6c089810f093a032414f87391f21087e0c58e6b08323fb40e785b308163f1402585d9082e3f6c1f98e3902124a543da872d0e721c848f290011f22401c20a9229095609fc9058f4e83173b3c22d8f4f07ba062c7d4800700160d041978337067a170c78a805b1cd63f141ff83fd1fda3f6c91c922f1de240043458f31043e0ab41448f73047a089c9858cbe8d1748e41a0832f0d160874967468b86820cbc19e81df043a0aa490645c38b8639ac0148ea08b87170c0d7845b1e9e001c0218e6b1d4201b47b98227079f0f3c94045c39cd6116c7a7818b1f52001c0058341065e0cdc7b9823d0376089c10e92cf2616316222dc3dd03163ea40038043001601747e28e6b07fe0ff47f68fdb0b8617b491c922f1d420f3477890010052116c228861488b7076c7b993371e610f760c58fa9000e002c1a0832f0222116c735868b00ba01647678fc51e2a3dcc10e8ea100524c9403687b70f6a479435a819507ba307c60a82491862051457a46b598be4b3c98543dd8746010c0cc819507ba1e7c2c4927313bd0f7606780d11a56021c1ee468b9d9e3d3c735845b000e1a2c78a805b1f8a1794321cf731d42190c448468b9e9e39ac22d800700863dcc750822700524c9403683cf0f69116e73584b508b63fb225ac1d51ee5116e003800b035e0d041978f73043a071c96e8f308317001c021800b03163dcc3458e6b08b607540e381d11fda3cc47c885c5096a123222dc0070d1639ac0178f731d9e01747e2818b008601943db87b5235a479493a8ffd08b6160c2ec8fed0d5e471c798930b23c5116e003868b00ba3f14767818b1cd600bc02180650f6a479493a8ffd05ca22a402c8f15076214c428f92291fb6160435a843d08b51ad634a86af23ba3fb2345cf730316001c0218f4f1cd600bc0dd86b50d163f1235acf731e9e39ac0dd802f0316001c021805b1d9e3c5411380650f6a0f3c0368ea08d1717949ca4663a42222420c5ce6b080a0fe401784031fda3f147ed818b1e6216f4003801b0016161c7a78f31036a016c78a8ecf00863dcc1138ea100da4bac1e787f08317001c02d8f150036002c2c38f4f1d9e010c2e28f7303163e440ef92fa831706ec11382b7213e47e40c5461d9136478a2ebc3f907bd161e089811502ae017401245858b7a00e48fb91e2896b00bc99d829d1de240048a380d68953075c000447980160012207c0f916650f3e0a787c70d2206340c580890b0e033c3cd43c58ad604b21dfcf4f03863fb215ac5ad0386180a157c52704c30cdc8cd425f81aa1bdc78d42579eee06ec7a842219ede0ffc7b24207800e010c00583410d5a0cdc12186b1021e147c296811108a2115c22c80030296041407f91c3094202741038f6f1d963fc47d28eed1fae08ac23b84031a91081e1a08337048614c4293851f0a5a095c03182e5040e22a475c91b11d820754947420784ae0444110820703fa07b212bc405080e3e82110cc9918ea) (ReplayFast.packedGroup 6 0x2740148e8d1cf63a2444f88bb10063a8c42c86230d5a22841f0803d1d3212bc755405f800e017c2ec83ff0086006400d8063000a14c4293851f0a5a044403287b50d2247941f084ab00ea3ae475a8889247e46c4158862301de03f476b85ef0b521aec3938ed481fb01943da8691047601ac76480fd1d7d01d61ff85d9000e010c03180650f6a47941f084ab0d220cdc1a0823d00be0014088927500ea3ddc79c8623247e1ab4158803d01de3dfc11d806b1ed203f47ae407580c60ffc0028527066e479c3cc86230d5a01d208cc42b01a316c41dd4081800e010c0058063000a3dbc74e8ecb005207b403287b50d22020478880591e9617944484081800a3dbc7658e9d000e002c0f6895b1fe201a405080cd00be17cc040822314110206002800b03da256c7f885f30c46010c2e58019003602040fd817d0d5a02260ca868c81030014311806d0052018c197851f00ca1edc3da87b90f86479440c8081111609742158ff90d2a01f6065865c80d30284003804300c600141a08337022247f449c807d00ca1edc3da91ad23ca04641d18069044608f40ce824300b206540448f6f1e5e3a747658f11029a4024101806d0f3e160c60380d107c102261d180070086018c49c80650f6a1f1c8f291fd0bb20f840cd8eb31d0e3bec036808901a203544c2879a8337001c021806300ca1ed48f285d907c20e8c3e387b7029a066c75c8e8d1dfe01b43cf80d10111066e2d980630bb2001408488cd1c6e39ec10f8c1682333efc7b283c3110e3ca2034c00700d2078c0cd804300c624e400280a100fa01943da91e50232088412a89b90356233434f8ea2844328240024119800e078c0cd80590086018c49c8005014201f403287b523ca1edc8d680191ede3cbc74e8ecb1e22429c804895b11163e942dd8ff11ff2223c7fa407da3fa001c005822103da0fcc7df8e95080a101c7ce884f10a101a649c91fd0142001c0058063000a044403481ab023207b41e18ec500fa31620f6c3ff07fa0fe47eb88a11f49046603180a1127201a40d585310a4e47f40038043021e147c29680650f6a47940f682590232095479542599782316463a8455089a0d5463f937118ed04660038043127201943db91ad03560464337824b110e3fc208cd1fd000e010c0888119119a080c03e8eca84ab3acc93a8f3283db24e46318c79179a080c1258118835708847b28eb91ede3ddc2ea844323d901a6050893923fa001c0218063000a188c356884f035608847b78f6100ca16c43db918707761a34215858d00d106ae050800523fa213c3568063021e07b45e08c5919020d541e181ab04aa0fe46398c750292113463f8c7726e231e20f6d1fd000e010c08881ed023231a4608820319523aca0f6c24b0d523efc7978fa507f21612050c00700ba02840f18337068208f4021800b00c60014045825f03da3d2c78f8f391d1209647a0425f881602ea0f6c007008607b47bb8ff11e663a8c7d68259880a23320f6c93923fa001c021820710060b9403281ed0462316412c81ab080a0fb212ccf6f080a3d82103c5df111226f40c640a1866e001c1a0805d047a016c021800b00c6001405081e50116095c1038f771ec23ce475c8f6f1d1a101497a420780c6081c12c8ed11d963ad49288ec084b3046c3da82e50d2222a412c889f26223fc212ccf4b1ea24a3c7a04257881603b2103c063000a0fcc076809d03da081c2028f411e0e227c40182e50845081e0f6809d1d3a3c447a583b900da0f3a0f6cecb080a3b0208dc065264a186a050c11b1ede3a340038eb900ba3ce40218063000a07b497a80a11eed07b61f9840501da3d8208dc007001600142e5817d02fe0cdc1a0805d047a016c0318527067a044405089bf1812046c64081ed04ae320c325820707ce17d463e82e70ee231c412f8c8484af018c3c68c7f02921e3c63942078032006c002832f0a3e17820f6c65b089e320c3c68c7e81db10ec8d740a1866e001c1a0805d047a0014045c6230be21ab43464063800a03b400181ed000e01740d780ed000609642e58007001605f40fd820702fe0a7414d81ed00b2010c1a08527066e14b403181d51f7e3bb474e8f111d9600ac12b808b04fe090c7f884df1ff208ac050425780da3efc2e5832f0a3e110c7f886230d5a1d6432e842b0876020416587c32549018e0768003035e096400385cb001605f40fd820702fe0a7414d8043065e147c1108f651d72095c76f8e8d00da110c0158f7700c6188c35687b70f861d64964808084b309647b781cf1e4109660ea81c71e5d022e31180ed035e0cf429681ed0be6081c99c825703aa071c7df8ecb1e223cbc1d1804b0b96001c74e801b001600a403691fb02fe05f414d829d03f63bb4361808d2546088c04587c90f961f0c3cf88550f72206c2c485d700c610ac7d283f3235d095e0768207035e08847b28f6f0fe617641ef885b1d1a1efc0148062840f081c0eb81d51eb9081e12c8f6e81db03b40d785bf0d62499a076c0ed051206bc003800b25ba16fc0bf801b0006055419e852d040e3dfc0e881bb1f323d6414e85ed0d860b32076c1af0006001c02c805b01da4a4412b840f07ba3d940dd8f44881f3ae40dd8eb487bb001c19b8059068208f4221840f137e10da1dfc7991e710b362df82cc840f06bc2df8289000e002c0bf8003065e))) (q (q (ReplayFast.packedGroup 6 0x2b405c80248c37183c19e461585e62d722f0c2f319190fb630783ec8baf188c10c45c3907e16ee8a991d71c2d16ce45c8059026112c619d832d068212c22c8cba701aa2bf22c4c17303cd161e13986c28b0b0a9c154803b02f9160e4e189c70b5114b65568ab10b5114562a2854917d912d61b0915f22de09cc2d444b3a3ae0dec9a643ef8e060fba258d16f257e0d1a256c37306de30b223cc37108f1127630786b2891b4a74050448b82d6078a23cc36f1a5d116e13983468253035409444418b221634386443f91621fd221bc34722de07cc2d4441386c2104a214c1770435108e8aa839888370074078441384320a461488346817b02f4091440f8d0e16a21f7c6fd0b510fb60c981e487cf1a1421243df8356309a1eec1f30c550f3e3f78168878703542b2812a877f07d40bf43b9907a20321b6c15d03cd0cf60b581e6866f19f434085a881770fdc05d40418376010215ac5db05690c7e1aa937085ff01243fc42cd8096175a165c02b08450b1e1b09172858b13c45bd404f809e48da136c15304d90ace3a186b885470d54105414d86b20532144c5cf27050a1e201924081af00dc06b427f899e46f212fc1bd23cd09761d5920e84b301544454255807e4b3a11dc55726c9089e02e83ee844300fc906421f870e474c953876c8417151c9c042078a8e4a7c9c04203a35e085a0f6c193240906ae341876e833b3a6c74c8532833747440954199866a0ca410c412780da00c4093417f871240920b4c4210a7e14520b2c33b065605ac10c414d8a92047a08dc65b0eb504561c886830ed504262b4876d0ed20db4334886b025903f61c9921881b30dbc12481eb07320c9c1598232817700bc2d885d900ce1edc3da918723ca0ef4273841481430b1c18f82c4813b0124966408ba03a06c480d4089a122424c0da901e810317c4344407f8d3a477203ed1f1031901d621d865c80670c4c0f040038066000a02fc05700bd01a602b88ba808b00e42de91e28067001401986b1000a01a4022807d006601fc2f6808901160fcc03a85bf00c6471c30a828703ba001c02189390102089c10580610f6e27ac8d6822b261a3b52044c3f301b101fe0028033008a0fcc2df807f000a01a4022807d006602740508075011608a404440a19e8a0fe44508f40813b02044c64089808a01f4002803300d2020403a808b00c60224358809d07f201047a2409d86820cdc11f8f9d1d82110c3508d5881173f241fc83fd1f5a22847ef407d800a00cc2f5804507e61f3a022c07500d2001401980630682044c19b81150d62022402283ab0b0e104c11e808b137e27846a780250086016c19b8341047a26fc4ef89e300ca1edc3da86910f8e1a8429885270a3e14b47518f51236210a478b40458a4e011428f85310a5a0014019806901023e7474a80750112018c003804300ca1edc8d687d51e561ed434886b10b7e01f47e4820709663d12022c0690066044c0878045005200ac04e89391cfe48e499d8e991d2202ec06482a3014102ee0198045005200ac73f809d24723a6449c933b1d221274050c7311d4d0226040809c808b0014019804500fb179c31186ab06820cdc8f092910bce1aac3118089000d0116050804b00c601943dd88310f6a479434887b7000e0e8c03a8069000a00cc2df85310682149c19b851f0a5a090c03e85ed00b202ec2c185890bba3a8c8d88f17201201b412a879f03b6123404681a704fa0bfc02240bb809601943da91e523da0f8405d8f17096210747ef40bb88863ac420e84b11d910286002803301b2012c03180650f6a1a4403a85bf0d624c5c03ec3d3077e26fc8464075800a01a403a8f6500fa00cc2df80630d6202047b080a1083a3da40178f650096149c296800700ca08ec3da841b1efe1a448f285e92212184c79c819900b2135c38640a1800a00cc03480811ec200bc03a8f6500fa012c03180650f6a479406c8f7724ea3ae2040c419017501f61f983f902d101d6034800500ea01f47b4840304be3d8203ec0330bd6059400240759d720cdc1d580690b0e0d0411e8f39009200cc2f58063000a3a3497a88bf1eed01a6005800680bf17948b54033814201a402f8fbf1d8a3d940318e95000a01f499287b50d22479c7a287b91032172c0038043001600cc74a8ec500c600147e4807d25ea01d43cc407d87e610140768f9c80eb1a7c11580050b96018c99287b905ca2064454825d251e07ec7ce817d114207647dd87391f0d017e00280690b96028400380430016018c04083ff0bb2017c02c8075005201948f687b70f6a1ee4172918723ca206445480fd1d723ac49148ec900fa3b444508c6c80fb0164758866900f903f60038059000a172c0058063088601f477f8f170067188c2f986ad0d1a088c0ca817d03f600ca03ec5d90086060c00285cb0032006c197851f111648a43d580fd02123f7c7d08fe70c461ab421d807c8213002c00d800511423eb431189b723f503f60c187ab0bb200142e5800b0036018c19e852d0b6247741dd869508561cd407e81d902fe0a7408486c304d24042084c01900360cbc28f827f0c4601f207ec6a91eb901d62ec83ff00c600140848e371cf63a0c03a87b70f6a461c8f283df07c248a421f84411d32228404e93211d2501d608d84a91d21017e2ec83ff000e010c0058063000a0d0419b823d00be) (ReplayFast.packedGroup 6 0x334482f4cd58a52146c251475d86ca1d723f8c15519a91f560e18f3a86c71fc43ea40bd86c602f24ebc65313ad1fc63f881d103aa3e3a2efc2290bbd10fe21f863e8d6b0d840ba86b5052a0a92666cccd225a0fe489b4cd582b20862669cccd209e33461fb9056999b0ffc2029122999714e429b8dbc998f1df46dd4cc58b961992237c62d0005037623780dc9987038c3fa42aba35e0f248e685cd0555177e2ef926299832dac2718b6c97d714f429c853717d50a561b08294997f0d54128820699530d949b6875c855b05541564c79879a00442d44bef89e236ca5cecc1305462eea138c26f071a0b7206ec27101b90f962c683e493b30a6c63c46d78a7614f429c8bee8b0b0ccc234448f8dae1612243c48f090d10de1b08436935f26bc12389d88133036c04c48258622052a156c15703c10a5e199832905590a461c686fd04ed02d605a812a839f13a42768b9c839b0a5c14841cb8e8e09bc93f41b7888220920d9c1b30396488c0db81cf0399072e0d981d7038207320d9cca9197e06cc0e581cc997f438c0da904a995342fc8644c99993232a40db81cf206d32a681681c32179326686a905f036a43ba643c33b065a0ab2640c4e909da375263ec5c5246931ee08284a098f346bc14e84a4881318042044c778b32163436f416182d60582639c36f058131be27884ed1b6131b61bb914c8173233405c441b8ab612ea00ac015083531ae4f58c69a3ea0f0a632c5a50b261b924afc39312bd0dd61ba837318ad082e03d86370415318e11d93452691318602c84d6955b147c556806298bf15448ea875898bb1b3c5fd4c2384ce3032164c347059208f2058c0b1024516462c88b5c979b173c370427584ea2f346c542758d9a308a00ec01d04ea4012176c2ed191a32241758c90978b2f146c549818726043c3a3836b13011c3e387876c98b743c49a7875492bf04443a3916f12bd316695d90c282e30c440b881e093cf0de44f3412186a2150c0904c31821604345de49f981b627e2611c6cb1b09307e878934f0ead30661338bfa851b0d241464c17a082410c1fd903e982b089415f46bf8bea1afa4dbc763136e0b02608c37906fe36ba606c1eb069e1e921a9c3530ea1108e1758422981305bc10d47d18c161f42603c5cb0cb92fee1a889e313d52fa6325865907dd20e61c98747022245bc8c4864b10712f4690384a2979b1b3c70f447188e235dc1798d6c88e30be41778d9484ef09dc16f428b84ce0a2a04cc47101312f161758dac82370da408d4bc1a2d227aa0b6c16d03cd2dee362875693c702944f14b5b84ea0b82599c6510ea9219606686e910c92cc637880a096231dfc6c64af58ebe1e6a556c62d26a929d61af8758860f0e04183839c94630294367828c941317ac2d4438b8efe3012074c38b01d1190e0528b9e84174d2c321820a93f727ec0bf4a03a3ae34224fdc33b03d927e613a81ec93e3171410d49ed8dd248924f5c3510a86029408e43c386f20f0a4f4c03f25a5279e06a856505864a7409542ed85da35b417b8d9485db0bb41788d7693c745f414647f38a920d643f9814c841f0d2c107440f8d0a103a45dc5f30d1105f61b288bb0eb9025604a817c93c30d94009936d055200ec15347ad8f5a1fa23c7c1710f1d277e2b5837f0255275e1b286dd0aa21d721e2c37f078926fe5cf84ef16f9185630a8b6e937b07a4334824293730dbc1cc49b7830619a412049ad8b3e165c38649aba6b21dac2b789a78bee1c324c2c5f703c905f615288cd02f90f062e5865e832f065c12040e788ce13d42a783c1093d039607380e5004924d61ad87e488b71d2422d47998f321a2c6f348c7918e24d24c0d16f1301260e3bf8bb29303155c08793491072188c3b7495f8aaa1d6c32488389273033407e49378d8e1e7249ace310efe379a463c773118d23768eb8dcc91a329d453c8024919b0a942e782a8918f1e2c6f4489f83d6227a45fc7ed064d22ee15385cb0b0922c646e87628423190c10848318b9645da0c4c60f03c9061e0c48187268115c62b881308f371e6c41848ab8efe35a2074c57101d204c244fc66f0965223e378845d09ce035425f420d8c860832445c2f5212d1fce3f187f2910f0e1c1ce485786f60df462b41cda062409c0e6903890ab14ac28e84a08f371dfc3cd48538ae64592428c6f1033711742b2819a902f205c86290dd2085205e40b81c3039e42e241ec8851bad037e06f9342906320c46f2429586760a5410c48398e8a13243b785730bde1e82418c77b1bd1205e81481b7205d20562cd85a10d1120361b086db0cb21d5a3fdc35922b91fe62b793588fef188c20947f584de0b723f9c8d10ea11fc63ea8e5903a639a20bbc36102ed1f5672a8f5f03ae3dc23e8c6070b511f3e0c282f521b105de0bb85c1054d1f2e3b186771b991f2694c93570ed512d61c884b48f8f0e3c8af40bd8aa602f23ccc78b0f3116ce2b983930b651f0e071818305c51f061b287708f771ba433487628f5705ac10d44b58d0e1a1425a46558caa086a3d1c65326911e868b280ca8f371e5471747998f2a38b23c7c0b305491dc6328875a8e8707bc37cc3910d06090a368c74b03e60d1a35cc0d50aca0e648aa812a8d6b05d405982aa8d171e1c6f2467d899e140a32dd35f0c87202c3ef45e185fa1782310c059035102e636f82a8815b)) (q (ReplayFast.packedGroup 6 0x18242f382df00be0cc419c8747073a020c6cf877b1b39020e3a282f31b6e1e1c6dc405f867e0ce416f81550b8a2824292852b00be10e40418fd51002135438c8a6681070ff404184930e3e1cac80a40838e3e3faa02fc71f1451014e0aa85c5141201ac4f280530e961d246b185a900be3e7c01780831c8a178c307c71f1fa9178e3a487471b51020e0d787490e8a1d1c4468f4700923f5490885e280bf020c1fc892d0e3e06bc1a183390e8e3e047ad89330c1e34b411f90130452017c505866b13fd24ce3a287471a6524b63a487450e8e2236383870901c624cc3b9892c87c747644594083835e1d243a38f430bca1c7c7dc87070e1212ac26782b11c8a48fc915841480d722344f2805302aa39a42e28a091cc201ac6b1808280d739442f280571caa06bc1a183390e8e0cfc30385e90bce0b7c73c823f1ce201ac15c8229100634c451b8d3510b212ac33583e2810728247308e510e921d1c38f8e79010639146d4c4cf0e0d020e2f28057035e1d243a3870701061c22504c74b0e920eac5044da78e9614bc1a285250a3a3ee47cf83ab0d7d366639c872f1fc900ae014802b1d011bde2e887490e8a1bda533c4931f9d27964f28f851ac6299c7c48d578bd6079263bc7450e2a36ec7cb849318ed299e4f28f851ac639640d783d3111a3e3c2f486090bce3d7c7cd84391be2200c42c924f1f16124c3898f9693cb079472c8a671f120fe479f81af06860ce43a381550b8a3d7c4f286070c12179c11f8f950452017c6a9866b1a9d27967af8f3f035e1d2c1a1874906721d1c2d48d57047e3e54114805f14162794335860f13fd355e3a287471a5a183c699ca6d0ee629ba696c7471029299e3a5874902aa0eac4468f8f0b8a2822446c5fd03c91bde24986de81031d2c3a380808cdb3ef47d18fe10be2358a320c4052371137e02483ab0e961d243a381551ac616a42e784df1c721c4426587490a4a1d1c295870909b1137e26f87490e8e3fec7d38ff70e2200bc03384cb0f6e3f648c3828689bf1d243a384df1ff63e9c388840309963f6226fc7490e8e101c2028fb91f46132c38844af9fb20ffc7324053867e0ce416e81af068614943a287470a56079472084af0ba6181c30485e70bd608fc26f80531f363d6c7c08f1d20260adc11484b99a661dcc69a405380a60d0c19c823f067e0b7437b8801097219043368d991df919b63a382b9111a367c6ce8a370cda3c62400c343067208fc3a38f671e8e3f2c15c8229146d12e61a18339047e1d1c4008efd1ea60aec25c8a371b5219b46d348018e8e01ac15c880310b2200478c8a3704523c0251bcd2d0dda34d2400c2b90e8e12e46ab8da91b4e2004392866b1dee48e47f046f786860ce411f833f05ba3d7c79f8f051f123e5415e84b91c6d1906320871f1cb20fe47c2464186620ce41ce833f05ba38f47c444af82aa0cfc19c82dd03ca1714720874b0e92358c2d481e5095e149429583ab09be0cfc19c82dd083a1bdc5128641145339e47ea83f91f7119063a3864105720af47824a259ca23d1c1fc8f428c8328dc3768a28895f0eac19f833905ba06bc2578e591e7e3c147c58f890c823e12257c5250a560eac26f8a251dfa3d1c7a48f5b095e0aec5144a2587563914292852b09be289478e8f0f24be3c32512c3ab0e8e0adc51b8a290dda39e47ea8fb91fd6190601786408def149429583ab09be0cfc19c82dd0e8e28945338a6f0dee3e6c7ad82b71e3939167228e651f7a0fe47d14e459c8a39741fe8f9e9c8b0fd42018e609c831d243a385e90e1138f61a18339047e3d9c7a38f0d1f960adc11483971a5137c679f8f951be2222271cc72f202938de1148d2c9c6b1cd438d8f9a9c0313348114df19f12015c79f4dbb8e461c847c54db38e961d240aa8d630b523e9c2e780d71fed358e3a5874902aa0ea42e885a8917b1d2c3a388bd1e7e3e142ed928f23ba3e5434a8080917b0eac3a5852f0e920d14292851d02aa22f435f85a90be2358c6d8c7231f71358e9478d5f8e46404a6adcfff251e3eaa45ec5cb0b9e22f42ed872f1ead22f645e872f2005356639c87211f352fde39a8f8480bf08a402f489b9f863e9c1fc8e688b5f16c42d78fb2808b226c022426397ee098a6abc05509720f8a03ec5db00f922c62b5837d23ae19dc3f688b0913f021c44f44b58e8e12d26a6c02f0b6a0ef24c8c02f03ae17644c847ff8a2e4562027c04f10361f143ff4d49805235226a5c0491a9306ec03248b38bca47fa44cc42d006a22cc44c4d45a22e443c20190469a6f0f5482b4bc197820e62695d03d07ea40fa692d04507ea411a691d03507ea40ca68fc3f921a114a6294851b093d34762a7849e9a270e1c68940c38282030a689c35b07393436830874f20c9341e43685769a0b0d7c3ab4d0384de0c148a44d0186be1dc267ec3910ed533ee2f583e8884b19242124cf9810e21aa67bc351023933d60d381a50b1a4472447c565111d0fb618583ec8177012c05d412986f204a24fcc30b13f10f9e0fb83e68a2b14ec28a48118682000c316832f0439036640880d8896f0dfc25b420786aa081a679c2a7263e0a92672c0bd029533761518cdc81bb02a406e4ce38bf216a25c1c4f11705337e82283f7208d336e66d81d503ae10148794cdb99b6074488083f92209336e88983f9223133666668cd1a09e) (q (ReplayFast.packedGroup 6 0x1cbc7d94051807e00ac0ec81db0e961d240aa8e691cb239841d585f9087616a201fc02b03b2076c01f8e691cb2014439c8e64831f1d2c3a2865d085638fc01a80d080a3097c01581db007e39a42ec8e55035e105c72e85b1255a05543a4874b092a00ac01f81db1cd2097c12c8e4b00a212e42d4802300b203ec0788e43032649d40c78e70897317cc73892751c8501462ec84ab07c201447214259892a097c01581db007e39a42ec8e5503b239643a5874906620ce43a3815500aa09648f983e11cf212ac2fb87110b520e740c98397031e29944ee86771ce1125601581db007e39a40ec8e590877173c3978e74882f00ac0ed803f1cd2076472c8d630bee1c8c73c405f80560764198833f082e017a12fc02b03b600fc73481d906620cfc1f983f707f63974732805f84be10e201fc3d3005607640ed8331067e00fc02f83f307fa226c21c8fd904bf124c24a82a904bd017e01581db007e012c21d885b0f7e017c0148e9e887700fc01581db09721d2c3a483a90ba247ec21d44b98056076c01f8f7103b23e3c02581af1f4e00bc02f87b50f72479440c82db08773fcc93a8ecc85b71d2c3a385f30d26490c344403f805600fc6b185f705b61cbc39c87231fd61bdc80a42db805600fc6b185f703b231dc7cd403f87fe1764025802b03b206bc01f8f5f26663e1201fc727007e0b6c7be83ff00961aa44c842db809606bc3a487450b9e19043db91870dbe11cc12b403f87fe17640d791e9082a12ac01583ff007e3c246d887490e8e17dc16d8710807f12ac3a4874704b200fc7dc40538e921d1c01fc5f70e0d00ae029802b007e1c643938f56833b06747a487191eae102c38a8f5a88171d243a38074833b0eac3a5852f068a149428e81550e423d6c35f85cf0e5a3d5a0c7c74b0e8e1a4a01fc053007e00ac38c87271ce901d62fa84cb0e0d00fe0298719005601d401f83ff00a6063c335880305ca01246a485af033a1c54754419d805601d434888a3035e00fc1ff85db0c061a5402480530cd6230c40182e51a92067475685ef1d4906763a587470d120184809418f8056014c38c880100a600ac03a880305ca1a44451803f07fe1c6442c88b3095601246a484b9031e1cb4754418f8a5e149428e852b031e097c0ce418f9ac60f4c015805303be1d1c181816b0cc61c2c38a85fb109e005a01fc0750d22228c40182e50056014c0d7803f031e1c64024864107c73ecc3968fa284af16c4202924a831f1d243a2843b04ae063c1f1840b1ecd095e12b8fcf0e5a3ef21f1c18f07e6102c25c8fc6831f0d0c198851d0a5610e4251821d07c500fe015805303be055438c818f075200fc2e88d6304be2284186888d0c1219b407685ef1f9e1c547ea466d8d4a0d0c19c8747047e1acc49682291ad61dfc69f46098e9614bc1a285250a3a400c7e386bf0e2a005a0c7c0530e3201d440182e5009200ac0d786410e4e3eca03ac0490056014c0d7807507e6101c20283ff031e1c64336817312663d8c7cf88890c1124ce8d783a900920274111874702aa2234444892d08a21a3a496c74b0a5e0d14292851d201e3f2c35f88918e2a404a446c74b0a5e0d14292851d1ece3df435f87151f0119b6336825f1ec519b6444825f1f3e18260768fae84bf0884041c03f06860cc4041418f9eda2224336407580a61d243a2843b00a600ac03a866b031e22a4172860900a600ac03a866b04be3b0a0c7c5af035e012444485db031e0ac404e82230c061a544488715125a00bc04e824f1a961edc8c3888d249524b63a487471f7245c47d748918e8e1a3c807488d8e8a1d1c36786cb0ef637bc1868d8e90031c9c7be47d7805e487238cc7490e8a10ea03ac02b00a601d4335c7490e8a1c9c21d8f7c8cc70a74754443b853a2f3203ac1af00922224015825f1ac63b4c2f88ec71ac606bc01585db04be01244448075114622a41728d491da617bc8f2818f11661bc47564075835e01244448d630ba200fc015805303be1d2c3a48745097201d42f78fff114210ec7f086650e5a122c5e6900e80eb12e402488890ba21d2c3a286630e36005c35680748cc7358c2fd82571ffd12e635282b48057014c0ef8f711cd23d3401586631ac6174c25c880311223b3225cc0490971198e335802b00a6077c7348f4d00923dc40d7874b06860ce43a38fa7005e08f476686930ba6198a335c02b00a6077c73481af0bc518260178d4a8bc73d340248f711fe6222440184b985ca352474f43e385360882015c05303be39a47a68f7106860ce41f9802b1f4e226c2018fd901da08fc7f982291e9a0ce43a28747067e0fac12e8f1305ce3fec15e84b881db1d2c1a183390e8e17c411e869280570fcc02981df1cd23d347b881af1ac610e48d785d308560f8c2f18fc307fa3f6424a80ed1d3e00ac7f78209009e3b322f1c43900a61474295806b04420a7414d8e0109450f8e6b185d10752014c0ef8f4d1ee21d2c1a1852f068a149419c851d067e055478983e31f8601ac35f85f104420b9c7fd823f1fe60c4415e822916590f8e1f98439007e077c7348f71035e0d0c3a483310e8e0ff47ec88a1092a0874777802b04421f5c18180411ff645c47f9408391420872035c3430662095c10e405380a60792030c7490e8e1c1c38484ab05620f8a02fc1af00c1014e03589e506720cfc02986070bd2) (ReplayFast.packedGroup 6 0x47941f084ab0e0e17bc807895d1ef9040e049802902061c9c7fd410382e61c6401480430e4e062c0818eee83173e9c2dc83cb1e9a015c2f2814f074614743a287470a56026c23d80d7094e212434891e5031622cc89085ef09563fcc38582b1032219dc33989371c450f2e3a487470bee0b3c384418b8e921d1c383870909560b3c4598f4c820700a4021802b00760a6c081858d06320b3c3938e691e9a01840dd8f7082e700a438c8fe50e4e3f62049c09300521c640b94093812600a4015818b0796102c229842d9ee23e3c19883390e8a1d1c1ce839704b3096464b440b8052062c1e58f711f1e010c015833106720e741fbc397191d0f2e014836284b332443bb8c9483b3323c64a84530eee3242049c09300521c6c7f98f7100523e9c0ec8fef0e961d1c12c88bb1e990966353802900561d143a3825919761dcc65c4259837639a20ecc0430e961d142e5865d07823a7c21581fb006a07641dd884d0f8a206c76641d98b723fdc38c871f1f1d024e049818b83b21c6412c403b80764c52049c02903161634021874b0e8a1d1c3b083cb1fee024c7f7865d1ee21a842268dfc81271d8434c809287971d8438c8f8f06620ce43a38f71073a1a841cb8dec831700a4015874b0e921d1c0aa818b0b52076438c876106c6269212cc6e91c6907660148172831700a42e781738e361c4c7fb40938e8a1d1c3a78e32805317140148457083a00ac04186130bd2024c0b9871d202905ce014841d0b8a020c22b802b0c261ca4049c5e91fd61c4c7f2408380561d243a292ab010501b680792ab1ded016e77992ab2005005e7dc8017085a3ab2027cca30ee63282014c02b0b8a05cc19c83430486010c0148e8f1d4a39f411584431a8d00a601585c502e60ce41a1824300b6010c3a5852f0e920cc4292851d0a560554014821d25ba004c00585a91352174c0368f7923623ebc8c58ffe805300a401585c502e60ce41a1824300861d2c29785250a3a1d1429586b103b6024c1e091c70856174c0fd806d1ef23d4c8d881bb009d01b60ec8f3b1d7a01b4118818a83b3256c75b81bb045231d202dc5c500b6076c358844d1caa1714021802b06860ce43a2874702e6471c7388e51047e08a46a98d4f0eea354202dce6d0b8a00ac02d81d91cea1864309841d0bd2399438b8e7883b3171401587490e8a4aac981808390aa1b7a02dce5d0b6a010c3578e551ce2226471f404380560fcc021805b0b8a020c8d79235145207643898e750e321c7c72c41db8e961d14358865c83b30fcc04191af03b6016c021802b0b8a48d451483f903b21c4c7d941d987e6020c8d781db00b6010c01585c502e648d4514833106721c641ce81d883b70fcc04191af0086016c01585c5246a28a43a587490e8a1d1c0aa81731f961d840ed85ed0b52486c0498acf1f9e1d3c7e341db87e6020c8d7804300b600ac2e29235145239840b98fcb0ec228947e5834306721d1c11f8f67037649620ecc74707f23ebc7b18f850ec20e5c0e88c9682e7179c1e5408380b600ac1f980758c3200ac297851d00ea0954358843c80eb0d0c198886e80b7016c021889b1cd23f0c1fe8051095d016e02183f300560d0c198805b1c8a002412a405b80b60ffc1fb80511cb9016e0218e61080a3e7c028c02b01060952021c05b0086019403a80511f4d01d602183f3080e01d421c871b0a4a0eac0aa851d0e9614bc1a285d10d7e3fac2498727202901d63a487471f4601ac03a8fb880d71c8c38a8f850e323eca02fc715201d016e0218e5d00a300ac03582548087014420281550086097c2008e510e921d2c1d585a90be2149428e852f068a1afc73c8e6500560ce419f83eb1c960b9c15e8e711ca20d0c19c823f1caa06f402f404380a2100420283f30b9e172c2d883a125c2010c02d805d1c9639447328e6d1cea390c2ed80ed1ce2187c1188173081639e20b9c14f0d6e0af42c588050321014603280511cd101960aa85c51411014620183f300560d0c19c8fd908163fec1f58f1300a249c47a682bd01da3fcc7b8823f0376017e1148c7080a3102c19c833f244e0b9a01fd271136a089a015c02b00a20fcc9138051007e00ac0ed8e611f86101c2028fbd00be3e7a028c03f005607640ed80651f123f0c02881730951014612c802b03b600fc0328fc30b623d9c21d805109723f1c3a5852f0e92147474b843d113208242168fcb137647ea25cc02b007e01940ed8fc303b23e2419e84a880a301440d787bd007e01940158f6703b63f0c0ec8f8904b206bc3a2928f09523f2c0b586ad106112a63a487450e5e2f347e74047808e1902032c1550056097c2e781d903b601947b88f5f0e5e3df220bc74b0e8e1a5434b86891ef101960aa802b04be173c2fc825900a207640ed81af097212a40d7802b03b60764028815504be172c2e782590bf212e40b785ab075600bc3a28ff71fde3c4c02380650f6e461c6d983bb050e3bbc2158fd90822040420b44a980ba12a47cb8f05008e1f5c947872d1f2a11847c544a98e5e12a417288a9251e1ce480784611fc912e68e084b9005e3fdc7ec887709b912e66cc84959f2e1cb47c54259887600fc01581d903b605547cf8f851f4e097c2e78258887700fc01581d903b605542e88d6304be17dc7c48fc30e463f5220bcb8116ee18f458c425f8e961d241d58ce284b3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdc38c87271f9d00de01487351f1100be00b80010b5a010c015802f0e32014c80786a30e8a01747a981c3056a1cb44528fe1230e104401b8d4c80bb49c41678890807f070c01f40538e961d1c2f886930d12088c34a803500a607543ea40538086067401fc04900f900be00b802f0822017c20885fd008600ac19c833f1f2a075c02991c1007e0b7478c8f5319160aec26f40538bea357a017c3ab002e1d2c3a48155005e174c2d485cf03a6011e39687391f2d00be2fe8363000216b4021802f230e229430186a5082e17d487b402f8bfa0d8c00085ad008600bc352806b0c0500be1d5874b0e9205547bc8f6d0be20a1c2d485cf1ef9005e00085ad0bfa010c015861f0d2e175400b805d0cd63d8c72a8f5f06c60e8401780670c06461c45482e5008e3c040368f6d0e5a211c17f80531ef901b63a38411099a328c4c584d3193a22743798f8080a700ac0aa85cf2556014a033c5d50d2e16b40218155114a180c15a81d71e7e097c2e78f970e5a489c2088f8a80bb00a47b340178baa000434b85ad0086005c72e81d5270900d601585250a5617e4938805d265e0b3c8d183f10822136200bc0010b5a010c44c80171c7e010c2d688990c5a075494788a5230e010c0158343066208741448ea901ae3a0414d8178802f000402185ad113200d42fe802b06c64a3c45288a31152461c34882e51c7e00bc02380d11d0a005c111822903fa3a2a00bc0010c5a00ac0aa809d1d16097c8ca83eb0b9e005c74d87171d51014e12f8edc806b00042d6802900863e7c44c8e96800300a40008f9f1f8e398474b803500a63f0c7b380430e961d1c0ea806b251e3f2c356806700da10ac7a380d11096352a036c6ad117501ae02187bc80a73d9c2e5804303b61ac473080531e8e11348e340538e961d1c0dd80491a961ed43488889140a3f2a000c0430e961d240aa83ab00ca00047d38fef0b963a7c12f85a91ee200d47a685d30be23fcc1148e69037601249798d4a80030eac015874b0e9214743a287470a56055400085f10b521a242e585cf1f56400c02f841108a63f7424f847500a601a66568caf0eee32aa02fd22701d900060aa800100be097c2e5805280bf016c79d81c31ca9016e0de81d51ca1000602f805b00023dd4034917b00d500063a5874500023ffc1e0845101250006021928f114a22a48c382e500d6010c0008e6c80d7010c01584490126009c08c405f805205547d585cb00d6369a02dc3ab00861d2c29783450a4a14740aa805b00d2356c94785cb04be1afc45e90130e32017a034c0431ef2175403f405b87561d2c29783450a4a14740aa805b1eea172c35f871b1f01016e4518691114a461c1d5804300561d2c29783450a4a14740aa805b1ffe172c752825f0d7e00d47a99013116e3c641f58fe1108e1374036405b914a461c2d8804300561a7c0348c9f0822016c2e58067031e10ac01783ba80b700ac7ee88470e5a016a034c3ab06861d24198815500d217d405d40698d3e229c40c81fb00560d0c19c87450e8e040c11f80691eb608a46428c830ef2096a081c3ab06861d2419881550bf202ee99e821c80d30d0c19c823f00ca00ac034874724b5024e3a587451989020e3a78a9e80d33d3439387351eae1c6479f40678e961d14603404f8e961d243a28747009e18142d489a10ee6269201bc6cb194100a601b84e10106024c01b84e107c6024c0338037017600a423a8e74805300dc270852b0a3a127c033802907a6010c01580688127019c01b84e100520f4c021802b0a3a14ac7d38093093e3fdc23a8068812700a47d38067006e13841e9804300564aac42a8eef08ee01a620f8c9a80cf00a40338fa7006e13841e9841f008614743a2852b0106127c7fb8df30e6211d438b8d7f1f1e3fec14d818b1ddd019e01b84e107a61d2429287470a561cb439080831cea40540e188d51ead014e73681d51ee900de0298727006d0186371825880ab460c2bb4053812600a47fd8fd91f4e040c3a483390e8e0cfc029858d0e0e1c2425584cf1e260b7473480551f1e010c0178f7106c6019c3da87b923ca20641f085dd05b63fca029c09300523fec0818fd9008600ac3a5874902aa01842fb80530b520d8c4c784f911d501867c780431e9a39a40df80610bde3fcc0348ecc806f040c01487490e8a00dc7ec8ff70b9e1b7c7c7804300560cc419c8f7106c610b41ce84fb07ed00de08180370b622fda01bc1030126010c39e827f114a228c454918723ca0b940e980371f2e38ec7d981731cea1764017924b008e105416683bb08ba158c210853f10fd00de021802b2556070401b8ee71cba012c94a403780564aac2e780430e921d1436f8473077a095c01b8e4683a7010c015833106721d143a38f8b1eda0e7435481d3072e324c0ec8c9684ff09fc7f280838b9e020a13fc5d90206010c01587450e8e0f2c0e086030f0e1dec65e41c180564aac2e785d90206024c02187490e8a07047cd8f851dc600dc36f8473077a21248f2840b04fe014c78284ab00aa0f82205cf3f038639620e0c1d70382074c79d85cf00861d2c3a4874502aa39e42fb86df00a616a427a84f712090f2e39a8f9682e7074c7be4103812600a4021871902063fdc80a85d90b5e0f2c7ab81731146102c03086030bde1a74807440b837a3df20b9c3cb1eae015c2ec87490e8e) (ReplayFast.packedGroup 6 0x61416587b5005a43ca036c3ab020a0ea4535806b026e25cc07d859b075e13dc2a88069094e2a9c50b805d145e2a2c1ea911924361abc4fd90f5213a446c11589f680d7337c1ff8405221d01a61d483af0dba01862a884a680a30514028405d84ce0bbc37889e680af1bbc17a818521c9014e0a2800914d601462d0859b0b261694529879508ae14b2027c165058d012e31e831e808b00d4529804500931e4c52c40458012115c51c4035808a114c01a40478efe1e2c5674045808a166c2c984550c2101161d583a9083e00d60048035029228e201dc01b000d00d6004801b000e15fc023803f0e8a29bc3bc8a6c805f00bc53e863d139500be3198635137500b62f280570b42166c1d486911112063488a82230d5e1a32004c3a9075600d401c83f30b26166c30b802f07520eac01a8039131a391400d8013035e017434a86af00c2002403481df25aa014c1cb802d07f2012c87491310bca08a4931402d8d2a0eac875913b0092177a004c3a9075600d401c805d00c21ac434a81af005e00b401d81dd00a60e5c004804f07f216f40229138809f0ea41d58035007200ec0ee8053001201740308397005a1ac434a81af005e44bc2db8045840a098c0b3403b806a00b41d483ab0072017403086af0d6206bc017803b07f2012c874912f009e44c201dc3ab0752448c87591392276012410280451111002613e83a9075600d401c805d00c21abc3588695005e01441f982e9072e0a14141806b07f200ec89c913b0e9a187c004406b8b2616941d49133214644bc372849b0dc208149aa918906d226ca034c02f006a0eac1d48d1f21a50186017803507560ea402fd0ff07f2440a02ec59307520eac01a80390b360a82029c02f006a0eac1d4911707f24442017c3a9075600d401c83f30b26166c0178610809f16dc102861d111100be1d483ab006a0ff401787371a8900be01a83fd08060eac1d480390d5e44a487e86b10d2a0ea41fe83ab0806449c30f83f30b36164c2d28617035e07740ef872921ce433c8958049040a00bc3fe8888807333341fe84070806449201ac05300a20ea41d58e4507e6166c2c983ad075e017c01a805d0d62185c27884eb09de1cdc4908aa715363494189855114a646243bf832f157a15bc299403580be1d341d583a900a61a5472283f30b36164c00d8013009e413c82b80610d621abc30b90612082418c0d785dd0c3e00d48248397001240b496a90370452015c93140098b6a00e4102843f001100d630f83a9209e16d41d590570b260e7c0ee81df206e40b401a8205115a18fa02ec3ab07520174032c3f507f6414202fc05100be2adc1d5878b0ee6294c55e8a8b00ca2a9c2758d3680cb0eac1d4805300a20ebc8ed856f145e135426b91d30d061abc0d689f700c2348c39b818512423494189899880bf0fcc2cd859300be185c278806080bf13c403283a900a6164c2d283af209e018435886af00d21b84686805f0f2e1df424f8a5f159e145c8e940698f121e5c3be8a5f159e019e1868d1280cb1144029406187560ea4668405387520eac1f9859b0b26014c669861120bd017e54f83b314fd014e2c9859b07e60eac02983f50802184482c405387520fcc2c9859b209e0eac82683fb0c224142028c3a907563914028805307ea0ff472d804680bb413402dc40120b1014e1d483ab1c8a014c72f804680a70ea41d58e45131a011a028c3a9075639140278047875a0ebc023404f87560ea44c68e62808f15fc2bd853280870c14661403f8e8e15b48b2403b8b261694370803b07560ea42018d450e5644f201dca6d0f1229aa01bc58d0b2e198201ac8b50d2217740a7805704521e7444481910cf206bc37a923520cd00be2db88af235a18fc0b1874d04fa1b82015c6dd1a0500a68c493490a9a052a004c205038a478a000c02b000227a4004829d005200d48d78075005d00d60008009005200ac4f4829d083200be39b87331f1d00a6004802b000227a4017829d1f16358c38f87351fd617a47ec4009805e00ac00085d10a3a14ac004803b094610e422683d0801300bc0008009083200a424a8f8e805300046b180290bee17bc004841900860d8c01a85e31cd100d6017872f008e3f92014c0010012106401780291fee1cc47ec400980560004198825506860022017c051000100a66dd8d591fd5005e08b814a800300a400b80011cd201947304001802e000401480430e961d2428e87450a5605540178f9f1f860e842da85c5006a4cec38c8eeb094e3f3c06b847b109200dc04185a8806f174c2f385e90bda3f2c7ea8f470c3e1adc0a7879c806b1714014802b1f1200d47de80370bd21c947ea403780523e242e28001008600ac3a587490e8e05542d480371ece013c4ce869b0d123f2a01bc02903a23d9a01ac41d246a183a017c065002e00bc7f98fa7000216d40218f7111323a7a017c74b0e8e17c402f84570d11005e0008029008600ac3a5833106721d143a385ad002e00bc7cf8faf010217c434a8e5d00be1a4c7b1845304460754030803f073a00d47a1402f802e00bc2fe8029006e3984015874b0e921d1c0aa83ab1ce217c42d4805f0d120d8c2e7841108a6014a01bc02b0e961d1c38c80371ce217c402f86891caa00d4229805b0822014e73a851d0e8a1d1c295849f1cca11d4034403780523982017c029005e)) (q (ReplayFast.packedGroup 6 0x1425841fd800a0fba0efc005267d076e002826883b3001499e41d5800a0cda0e9c005043d02ae00280aa838700149b741c1800a4db2057c005015d06fe0029286837b001490041ad800a47ea0c8c00523a9032e00280ca831f00142d44025800a00920b9c1df18f903468d4800b2601027696182e10349020600282ad0fa1012619d832d054900fe6608b6e807700142e58268806b1df43cb8dc680470014148840e803f0c149714005800a020400f802300750016002809d009200d42be857904c200fa024c0230092007a04ec0810139012601d804880d70e348cd404b8ade4562011c04b004606f2023c57323a501161c381c280470514011402fa5a20e72011c149003e008c02281490ca64d542a8802e808b05cc0a4801f031e0114023839508a201ac0a280d10aee22543ed819111dd03460c78457028a03420c8c2a3121505ce0a4801f031e01140a08172831f0514025892681a31384068409d813a007a0b9c77d12b1008e01181da813b1e4c04e4163870e1daa04ec77d1591012e0a4818e808f157c025401b86860752002c01b000a082a00dc005003e02740238a650ee6006c52f404782c6011c00dc005003e00d42bc857d00361d14003916482cf42ec86081bb2055058e002801f013b074c01a40818b0200d2035c09d0282064201dc0450075012e2ae8a9280130d6c0354005800a0114004803b8f2e1df45324009800a01142d0859b0d26002400286ad26aa15441af8d050fca15d4632830f005f020422b89048013001422b8005008a00bc00484e10d5a00ec2d0859b0d2605048bf81630eee2a4c54189590096274a0b1c17314fe2b3c4aa89cd0abe018668382a280771144002402f94da1ddc5374023808a1df43c48ace802746ac3b640058076004c40a81ad004600142a681d9065e4622011c02f004500ee00985a10b26197c31688150076007c00181d880770124017c03b0292007c0ed80610292007c0d680130282058c09d84e10aaa059c2bb88950fb606fc01782a3038100be3c989ca800b1d1c2b6857d0b42164c32f83ad0752459421e8005005e2b0c4e6863714fd01860fe88150e8e06b410c80610aa211bc9aa42198076152c0ed801e8417052400f403b83fa20543a3803b22c907f60a288150ada007c28b801303fa16842c9866126aa076a0fec8150ada06b42b7844d0a09076e3c487931585075e2b085768027075c00f8793002507662a6803e8047012400f4013902a075c2d0859b0d1a07bc1c8801f0e8e166c2c980230036004c2d2803b0f122b0c11e8369068e085c8b0817f22ce09ea0ebc5810359074e2b687470036001c0e941d5800208620e9c57d22c901861d683a9075e12242438060838b0d5410541c386be0e720e0c79312a106fe3c98a7c835b00d400f8797035a29640dec145124d06b601a818f8f26007a024c7970091059668389ea82c714f429b894481030fcc2838008808b1e5c3a385750036115c0228081028a001c48280090a0e14142a8856f22c9020602284570aea0514040856f0a0a03460048904810303440928451008a474c9ad86690101034602281450276239a022c4570aea064451c800909e201144b380d10f12297c0c788850ade1402068c04512ce115c51c84f1001206442ba80d10a0215bc0c740d188ae240c51c800909ee292c22b8a3914820f54507804512ce13c42288a3d084215740c8859307560ea42bb805d1126225c511915310d221748eb844513ba19a408a9367118a48d44c48cdb081102060688162808b0204022857502ca13220cec7af112e15da0b2c0fd026e19f2040c11102ca02020c8c53908a228f20c7ca410aba4d6c4ee818d8176475a0c5c32d110d05962a8816482e714ec29c8a7e82cf15742b0896a82cb1e2452f41638f1225e208cc3011a2503462b0890b11ea2444064d1d7084233e205dd1530dcd027629e8539127d02063a3885280db19449a440698a861b3c8b1405386d2194c3ab405186d24512016c15f04a2430200fc921027e034422880d101760204529802d0046004c0298a1705f2007c54d8c6501921b3c08290a0803f0144068894d0102294c01680130046007c00d88d100a6285c17c80bb075613dc27f8aa714d601a41b489c7151601ec1ea908501fe41ba034c0d1017613fc02885510102294c0298a1705f21d6424b806c80a70144029809d153602dc034409d929a00b40408a53069a004c011801f003623442a3811d0fba21d406880bb09c201442d0859b0b26169404e85830ca6046453583b316f6121208cc02d0102294c1a6811d0fba21d406880bb00a213e45538b7b22c502764a680130046007c00d88d101a202ec03d802d01a20ea408c83b301390466080906c820727ac8d9847e80a3020402840ed8492035e0f580870965034655880810f2a294a05dc009013b115c53540938aa2020e329935481030514490402d805a248203fc7950a5901f62ab836b024501d62ab812280d70c04963405386ca0d6c028cab70f16294a016c14514a6014c04d878b156e01443bf8abd005a0be41798a17145e01a48ed8500805b16942c9859b0b42051452987950a5a1dfc55e805114d604fc4a6878b156e014c08280fb01360eac00d83a900d601b454d8501014a476c2b78a17145e4d6c1b289f723261dc453c83b3208a443c85990e12226) (ReplayFast.packedGroup 6 0x82a00dc3310035053e0a7818685931d143d040d990860362089c38905910076089801c877b0e444d543bb821a12da1d7c0b30d69004600889e087570c442c441cd800207321d4c36910710d0e188878e84170d0c105439f8ade472c15b8288872f15bc144876c870b15bc1a2c35f070e0a6e14d91d2857b0da415e415b82b2056c3a38387068d0c0e1c883468363055c0aa81670362071c81842db873e001a168c77b14c10b1e1b9842307850a36175826705190af632987f081db055c0ac80ec855b03fc63d42a7863606ca14fc2fd197d0a66356824084d31dfc3ca8ac482630d342a3811c81db0e441d440c388b20af2060c45d020501d60ac8155042d015e18182da800b001409f814300ae0ab400385950b4e01d43708317072e0e340758345000e00140a1813f00ea015c2ca85a70dc20ab418b8397071a1e5c0754075800a04fc00388ff000a050c13d82ad00ae0a64002829f00e900661248398800b015c15680070b2a169c00286e1062223fc3c58928800b0ab409880050616238c06082ad000a04c41858007029623b43bf892f0ada0e348cd80190f2a248a00cc6690d0623c4076890c800b0014060813100ae0ab4003859d075e46ac00c83110dba238c47d89171226008606a82c68033008400c80f5062e04140a383bd0f2e2a8c51586f101aa017485a84e91425001606081310e8a015c15682e9000e030c0a5800506060a641d780290c5a000c8b7877f0f2a23b446f892f12460e443b883aa818716742ca81570032169c0aa830b062203e408280ff0dca154423384a1273616742d3915904d2136a060c13100ae0ab4003859d0b2a055c00c85a702aa258c47f830b062203e408280ff028e288450686e5149e01742a88a4708ce1284061856f070900162ca80110042169c37280c1000904c6003813711fe04dc0888057055a001c1dd82a7072615cc14c876d062e0b4409843c1938609244f943bb827a0d8e3cb83458efe2ae202bc057068a04f409b891c868b1e5c1b1405786c60ab4174834506160c4408280ff00ad0e062aa8b3280af0eec0a3823b00ae1e5c509405780ae0e041dec79712dd0e06133805d07021e5c4a4438198ba0e042a884a308ce1e5c55143bb828e09ea1d7c37306de25821a2c363055a0ba447688e306e61e5c3c5877f0f2a2474494892f1246050c2a68b33068a237c1d5c90711e2092410343a98d0608fa002c4f300090e063cb8a9686c70ab4003836312c60e0447f4385a73645621c0c2e902ae00440aa830b062203e408280ff027e28840f18a0d1276099c02e8c5d148e290c23384a52506128c98087fe86c704dc47f42bd8f161e5455f42a78e8e0e4c8b7427b8f2e1e2c55942698ade1c220dcc3990f2e11e2075ca4f01871df453040578f2e28aa019c77f125d001e1b18033000e0e0c1c08387070a0ca42ce80190042169c0ad81550e12015c4e78a07018606e4075830f24ba0a920dcc15703720c3c49740c3848e268c18682ac80af169c003838707021674384836300660e0c02b830d061e030c47488f1048e23b2061c8e90dde055c86f818511e1015e2d38007070e0e042ce870906c600cc1c2832902b605541528057018506e60dc827b04d242b213dc2bd04f643620dcd0fb04f642c2061c15700321bbc87d827b24ba42c202bc155000e0ca4019815b054a0a9c2d383870702167438483630706055c15681b90186015c4be41b982ae05544bf86ef05ea43940d890cc81870044010824703721b740614363800e0e041c383a9146900ce003838307020e1c1b18a1d139e28d450383ab075e00cc4d143af82ae0554123818502be42e21d5c007070e24ba1d4c14907510d8e0a4814506c50ea63be8a2a86c71df448e40078292001c3a3836307371e243b98ab886c7001c0a487450e8e0746565877d156506e63b9899e81870514061400782b200640ad81b906be001c1a341b9837207442ca815702b2169c0ad8155068e0e74116814502920e6c18686e106c605547bd8f35040a23b21cdc3ab133d0746001916f03730d6c1d483af0736055c0aa814503720bec0b381b5a07606d486c41b982ae05541dd81670372074481343bb82be23b21d7ca1b02921e2450943a982ae05541d483ad933e05241d5c78913290ea61cd81e08067055c0aa8032873f05640ad835d0fe211bc1a340058a96168c2ce85950b4e119c250844f08aa00121cbc10f0e8a0dac8b7436391ee1b3449443458ada4d6a19fc5610ad615a470d43398f2e1e2452d43378c8a0cdc8cd85170a464624196862a866f0ca419a91890a3618aa189c1fd0fa50bfe380828685cb0bac60c42dd8dba455a16dc193236d076e12181db04790b36032904c8597035417786f106f2456a163c4e710a10aee137830505510ae639f854110390a1614287d8856f07dc21242b58f2e365a150c4ef076614fc242429b84c61db2144c7010df6063a01dc1ef232208f48b6803b042d0a1e2b78768850b454c8eb42838ada15343b68263233509fe67c91d68207150c052810284f70aec15b90de84d342c415c90a884c717bc8c486230195098631185f1031d049e3fd8127029902d62b080b50aed097e38681cb0e0d00160028c7884b7001421b4259800a32a212bc00518bd02b600280ac845700145f440e5800a039210fc005081d086600284b48417))) (q (q (ReplayFast.packedGroup 6 0x219a1f5c1d50a860d4413386cf05de029495083ea852b075413d8a990a8628b414a8a150773099c1778c5c852b09ec33d868513ea2abc31486230ece0e7c55a874703aa0e841d28365037e1d5c3ad851f14ee0d1c14a89c506aa01ec31b843107724d2a1fbc27b07e22a6413d856f073e2ad48e98a510e0a28b437d870103aa1e548cd8aaf065203ac19b875703821b1436d82e514290fc637d870104f60e7c55a855107e203ac3aa80c307e719ec19b43f184f60e7c55a856f068a0eec528439f84f60e7c1f7c27b05a10fae0ea83a1074e029424142d1828a247a0eac27b03aa252c09f891e83bf467c22541d585a207543be878909da13a43cb895712a6250c4a381df12790f8e06a83c3239e1312168c1d505a204fc1c243e189da25b21cbc4ed14890b460ea82d10efa0e5a1d6c4e915550e5e09f892b126213a41f78918870b13b448a42d1827e0e5a131c4e909da2a520eac2630efa098c0ea827b02821dfc528426383aa098c13d83ad05a22ad45528abb04f6155c0e98a51070a0eee3ca8aae870b09ec2ab81d314a215bc1b583a1074e1dc43d183e126b60e144e2823b23b62a644fa834b0d8a28b4124847d05e621e442281b885a30eec0ea83ad0f2e0f8c16883eb07df154c0e983e105950f8e3cb81d505a21e5c0ea83ad07c60fae0a08a5c87c70eec2b7879703aa0e841d385570476074c4c086c5059629144b2935b0a6e11f44ed887122a6475c51f43e1a69208ec32280c3078319fc17f43bb84c60eec3cb8a48877705040ea43ad8f1209ec0a0839f8f1629421cdc55d03390d8e54683a3074a0c4e2ae844485a3050453141d584f6252c1b1827b129625042ae8263128e0e841d383a3074a0c4c4ab856f23a607541c386690eda1e243c987010df6254c4a780eb06be0d143ab89430d8a11f41688444862709ec3be894a83ab09ec4a585350a7607544a9426386260e6c49e814504c50e6e13d83130f2e252a1c2c27b070a2a6429f8a76870b14dc29c8a70862704fc13142cb8f2e0c4a131c8e104f6247c1318539121214ec495827b123e01b43c9892484c709ec48f855b074e0e8c1d282630dd2106c43e82cb12561cfc40e810d11ca1e4409a890085970e14498827b123e0e8c1d382630dd2106c441882f10fa21cc1d08981269208ec47286c50d7611f448a888511f21e4c165892511fa1c0c075438584f6247c1d183a704c61ba420d887d0ab60e943a08785103a2404086813511c9098e1cd892b04f6247c13189310f0a0e12131c27b123e156c1d383a3130223941cf838d04c623f21cfc27b123e1dac334890f033b0e8c1d2819d08890e6e13d891f072f1e441c2c14112010d8e3cb893c868b15440ea431d8f262b1a189c79314ad015602a841a85b30614050423583d608d213dc2d9029209ea115c3a7074608aa141c37b05050a6e1d383a305350b6e09591cf09790b663ca8459028e2492115c22b25250b4643488708507021c14142c9872206ca15ec6cf02050a6e115887d09790a2642f843485070e8c1d28569234204b213dc147120109a61d383a304c7035425e88830fde0f0a130c4810a16121212cc16f0c16079a12bc8c70f2e231c3c4877d1bdd08b621083ba84570e941d3881c843f0e2495a41fd86ce45b20efc55103a500161c3835f0aaa00120ecc39122e90016002829a83ab00141a241d3800a0e120e8c005072d072e002839e838f001418941c3800a09820e0c005051106fe0028262836700141414023800a008a0d8c00504b106be0028256815b00140564191800a08aa072c00501c9063e002821e82cf00140fe415b800a077a0acc0050591055e00281d882ab00140ea40ed800a074a055c005015503ae00281c281af00140e040af800a02ba065c005037d030e002819080ff00140654075800a063a012c0050049018e16c8758800f0cac3a986c2800b01d403f8395000e018c00281af0b3a16540ab815902aa184c0d9831d063609a41b2822d039501fe03f815702aa0014116800700ea0d8c52a81af02b209ec061831d06c2072c168407f800e00140d7859d0b2a055c0aa8613036501d60a28007028e01fa019c67701ad001e03a8063057a0014061800705fa059a003c063057a01d4061815702aa00141168007035e056418e831b06ca072c01940c3800e23fa03ac59d0b2a00140aa815700ea205c0d792f080eb051c03182bd000e001407580ed075a1e5c4d740638186001c1ae80050fe218b4031815b036201d2045c08b0376071c84741b18292030a002c363000901d61cd81d0800b0b6c00280c306d201d2061c1b10186051c47f43ad8782293a16dc3ad0e8a0f844c3800705b60af41c381491336268c3c0899487c30f840a388e887c31e5c4ca43ad875a261c4cf80c30f2226521b1c15902aa49bc00342c786920b1a03fc07f14aa1e4c52740eb86c603aa19cc2f7197d01fe3cb85a30b3a16542d3807e854f01ec32d82a284f706bc2ce859502ae055430982a6836b0d840e541b1867209ec527416782ae05540b381b103690b5e94c93570ed10b4e16b82d3068d0f462e085bf0ea90f2e3c2877716e500ee1b48745071207bc40891bb00750b7627b82dc80430de40104069814a01a21d5c1110f8d01961fe80648497092c44f43318c1a0eaa000c00125a900ae1b2802a841717049044187866a) (ReplayFast.packedGroup 6 0x70c26a40638ade0ca4197919b26f6074202ac56f08ce15443a2875523121b64194832f03a2189c8cd404784f61df4023866900aa0b2c0ea853d00c60c746808a8105124d542a8836307362a42031c2cb0276018c165838704f61e4c023866900aa0a0c0ea853d12ea19fc33d83e103a225a4131839a80c70b2c1c3827b0f26011c334828300c6074433d8685151a077c4fe406384f615843c980470cd2015416581d50a7a018c554867f0cf60f8454382630339018e13d85610f26011c33484e904d203b4374871b00c628cc513868303be2752031c04700aa0b2c1c3876d0a2e4d543118a750a4e09ec274856106be1d1414181d50a7a042c09c829b019a064403181ad031e075c1714191808e0b2c19d822a82730154165935504f613a4023835f0e8a0a0c1d183210272018c35e8191019a08ae17382e10472075e18480470cd223cc0ef890e832309ec2b083a707460b6a09cc62300ea070c2f38fc081db09ec2b084e904d20b2c1c3804700aa0d7c3a2828303aa14f4085822b052a04e43b281670dfa06fc1a280ed0c52147c8358d0482730e841d18fe91f6e3f4c2f8840d07d1011e14182cb04f6064409c831d070e011c0b181d1038e1ba43c9897515520e7c5194139859604e40b1819100aa474c28b93550c5a020c374855905060e1c0e88d0103ae09ec0ea89c114e60c7c54341d7870209ea09cc2cb00aa34040ea827b0a7a0e841d383130efa2a041448d0526aa1b142a88363154211f409c887312f622540eb428983aa09ec29e83a1074a18b43298288862709ec3be893083230154165827b06260c748e981630a2e15bc4d69355032218b4324879304f6075453d8a8d063e272218ec337063a09ea19bc77d04f50c4e2cb859f00aa0b2c68080eb066e34149aa86c50a36154431581f306260b2c13d814507090d8e13d877d09da2a82189c27b0efa075413d853d07420e9c5408aa113a211f48d982a280ab09ec3c483630596100402a867b23a615bc13d83ad0775077e13d855d07460e940ef405585060b2c1b1838703a209ec1f7855d03aa14f408583a7074a0c4c0ce85770cd2224c0b188370dd21cfc02a8aaa86c709ec1f5877d15990c4e13d828305960e1c0e8878907590a0e165827b0b1a163c189877d0f120d8c1f08401159a0eb449583ef0ade04e49ad8977050628021f0c35f035d0d8e13d831309da1e4c3be82cb04c60e145508a9d027215bc9ad83e1150a0a0c4f7431386c60c4c1ddc27b07de15740ea853d074e0e8c3be8789159a0eec4bb82830aee2804449811526b621ec374856f08362aaa1ddc27b0f121df4566855d03aa14f43b7866903390c4e1b1858f0b1a0b2c0ea827b0a7a0d7c3268397035e4d5436280d70a2e1df41898aa123a62a14334839a862709ec3be82cb03aa14f41d083a707460e9423e887110d20fdc50f91d3142219a4189436388020b2c0ea827b0a7a0e841d2877d0f262b1c1dd840514ea341428b862d23a610bc334886110d20d8a202c58f08021634165835f035e09ec3c98a9d01ae0fdc50c440184f61e243c98ac087df2a3c1f5c78904f50eee165827b14f61e24560835f0aaa195c8c443978c9a3412165c27b07760fac3be8a63147e1574165919b0ed615bc3748a49070313a402a42cb87d609ec165877d14c628fc3c48a5d03aa19fc33d83970aa2030c1f18051070218b44d8831f14750e5e13d83eb0cd228fc1cb827b0aba075429e819c87d71e5c13d43e38aa2030c3aa43bb84f61e5c13d877d14c60e4c1c8896513b60a0c51f405583aa09ec29e83a7074601521cfc27b0ab60e9c1d183e2852b051447e41dfa3ae021c0ef428993a201ec15182890fbd09ee13d83ef14a20a543bf8aba85a30c0449a429584f60b440ea827b07762a642a18295154a0e7c55a83a1074e0d341f5897106e6139c010891f145a0e341fb8a1506ca09bc18284010fb221c408e847d01361b1415d44018aca0e9c1d1915310f604ac85584ba87ef07541d382bc87d709ec1f543bb84f60e7c55a855107761b141fb8971072615cc13d839f156a29d452881d50f2a0ea43aa919b155e271431686510d0629dc15389f487ef09ec1dd8295154a15941fb8a2d0e5209a21fbc27b052a2a941cf8ab50aa20eec3628a7514a2247c2b283f7074e0e8c2008aaf080a115c43d8a6909d61c4c25d440184f60e7c55a855107761b1453a879514a10cae2a887590eaa0cac32b864902ce071c234818e877709ec1dd82d185a229421ddc27b073e2ad42a88295154a07541fb83bb145a1bc43ca8aaf110a014450a89c504ce279c4b881ab09921dbc4fa89ad0bde0924061838114ee01ec84043bb84f60a54552840109d629a422b83ba880309ec5448295154a158c1d383a30812454c43d8401097625c437491d713ea1e5408a8aae881309ec1cf8ab507ee247c2a883bb080b20fc0ea834d04f60e7c55a813712e20dcc1cc8051138a092412889f5132e1a0c9b344018ac60e9c1d1887b127212f21fbc27b05f20bcc50a8a2d0056247a1f8c46d0b0d0fae09b891e852b0a542b7827b0eda0e444fa827b099225c413d8283151105663a3919b055e0ca40ac85330c4a462214ac27b0e0a28b4380839f156a07541d083a507e22a642a183f7052a07041f58a1506ca203406b81bf138a1d5c2aa83550c5a29dc03d84352596)) (q (ReplayFast.packedGroup 6 0x6c1d183138efa2e3a074c31300361224242838f0ae204cc074857504320eec264876f04761bec26784d1031e1e4c24e84a907d6112431684af063e12c63cb8be2895f1e5c6e743eb8f2e0faa254c79719d912762a8937d00a9122609d8312890b006c189813b0746103e3be840e88ff0cb48c444458f2e2bca189c313003610041d1841f8f262bfa200c77d16050c4e20f840106260d163c9879716e10c4e00d856f0ac214e420991db0ff2050411d81d3068a19a428c847f0fb21f6c8a98869112a15dc2708313084211141e984d7019a04ac1bc879316bd11fe3c983ac883f006c1d184018efa10dc200840f8f2e2dd2200c01b0ac214e40a08ae708022ca415187db112a15dc22b8b8288030c8421643ad964a0a8c571431d861a1f920cbc681032d0a6e3be879719e106860d082408247064c909817e806f155c9a48037087902be0578122848b1e5c61e423b872215bc9ac876d0df61a1c0f783690536087210cc797075904d6408821925bd006e00d81350f262cea09ac245026a08ec2ba8396848b006c20d413580361df459f401b8476006c28685350a1214e429d82450ebe15bc8e981d3091219a409a8c4504fe380a122c23b0282006c29c853d0efa2fc200dc23b0aea127400d8245072e0a4e3c98b8a848b1df45c7801b8476127418e840f03a6155c00d82450f2604ec5df42458036103c11d849d063a1e4c200856f070e1db438081d30a3e474c1af8745048a49243148d05068e0a4c02244018ade476c1a2813b189a30a41dc8c2e803708ec207849d03a6155c18e801b038b1e4c571401b8476103c18e849d0ac2074c2ab856f068a071400d84010aee22543ed82a30f262c9200dc56f070e1db438086fb03a6147c23f829b03e6006a0e2c56103a6155c2b78345083e07142008577112a1f6c4f582a31625107e2b783870eda1c0437d81d30a3e474c8ed834506be0a6c20f8d04881f10dc18ec49d047615d418e83978ade0e1c8e9842523b6074c1a280450cfe0e5c2e785c10a32120c18c845703c6141c207431d847604ec3be8b030476127409d877d095e0c742548b28863b158409d8093063a02ec24244af8fb2454c242449d893a108a108c2a300f60842140c3570c7a1cfc151807b0fb21f7c3f9883310160a02254c2a302822b9a24ec23b093a04ec250c7891601127611d842d0ade474c33480c909371e245cc40c98ac2032224bc789164d121e2b7848723a5125612a81790941124e1be87411845122629e85350dae074c5f84487890e1092214c64f0851121e1ae864f110e302418c448597362cfc8eb8b02885f13c42768b78883f0914217841f02d6131a200c4ed038b2b745d081c5163d0cbe3cb84008117119c19740898116022213bc38904ed0eee1dd879886430da419040578712015a06cc34b01b1120e1f98365087a035c28c87570c9a03ac0e08586887b0d9406b875884771e5c5978797087a08ea1dbc77d188108ee2218af316ce08ec5ba80f116d108ee57992b104764d242e383b716e212060ac8b68876f15bc1f981c102122da21dac3b7076a08e223fc80d038111f62ae8561186911ee29c8537170911de66e8bd4887b1e5c21e44758f1233ba237c7891bb511b63c48be488d307cc0e8445b8efa350a22ac7931a7d114e3be8be688930d9436d8756887b04cc21e84438f122dca21ec43d087f1df45ba443d95b21e4c8ed84c90ede2dc45a987010df619ec07583e316d60ee45a0836501ae1d5a21dc7931b8502b63be8dd280fb02b403e44398d26127220fc41f0d1910de3be8436884b19ec21243c78a9e0f1c25041a7834e4a642f686b2886f1e4c5db44138f261e245da401b80360d74209839c885f0d743478747070e0e74122831903e61fda216c7890efa2ee2212c38703a1108e3c48b8c883f07cc2eb441b8f122cf2122c68f007a091220bd1890eae15449b541cd839a085a20ac5bf13e10e069248380882305ac024c04922cd0e061c0868c85c30cec0f982e10dfe01d2207c56f11724634630440d843a172c10b440b8f123712204c789187d10161f981c100ea19fc14344018f1237421fbc7891a810fbe3c48d7a82131084043810887771e5c1dd43eb9af237645f183b91b2d0eee3c987891bd50eb63be87931bd90e9e2768dd8874b13b46ee42dd8aa20b721d1c56f26b508662b7864b0cb208640e091ca836315540d843a1831e072a1cfc53b0a7a2f92070c4d909aa0384957439b9bba35f44f58be6865f0da428c846d0eb20cbc8c443858622186a1c0c1f304390c0e3a381ef06050d8e2768d38866f05ac3f040c7878e3472006c00d018e01f2197c6590dc90c86329916c863b13b45d2431389da2e42184c2f518d90b9e3be8bac85c7059c08a42db8f26314216ac1cf174d09de0c9830b04ed025e04b823c8597064c138429b8cb2192c03a429585aa1b044d3428982ae1aca08fc351023d0a0e1d9843084f7475c6e542638c164dfa12fc56104c508e611c825e84d315746e542638aba311a093c7492375011e0238126829f011c0a7425f808e20ea11cc0470f4d08ae023879e83bf454c8eb8b9283af116c12f41d58f2638aa0e1c557010506763f387e90f4a20ac60a41598ad205620c8c63d054d056633780c881e3157c21091d7010e19dc4354097812e01640784139850e0bfc0ac40ed837e) (q (ReplayFast.packedGroup 6 0x119c24e42cb884a0ba417c82fd1b120b2c6594425997e32cc18589fa8647342470883231b450ed609f879518010ea61a9886522b101260b5831100910d5e1a1802486a713dc95943478042017470e88851b110c9e62b8daf1a360c8e63482a2863733ac03d8be0861b059c96042b988ba139c15e415385fa32220a8c15102a620ca141c4210cee14fc3a086ed08ba20d43b1428180d246cc89a42358cee021c11a42398ac64d72118c53f08420a0a109c8d710521d8c11482c0841b17a435941d9864608da0e1c8bf23ad06ce1b8824d036506e62208616835f0ae40d741b385e20e6208fc4d107d1044e17c8206811b27ac17b929e805300a422c808c805302340148113023e0c845d882810746076208fc02902762ce45c481b3176200a40468113023e2d2c1408afd00122d741ae888705d20c345ca8b0923ae06143f4882b085206e4212881283732d745d385911661047e59c8afd04fa047c5ae805d174e121c140411f8d9a0a0408685450e7e246c8ed8141174e2e5457085650842475c04380798fce1fac3ed88cb103a1ebc08f835308c6119403c80730c7218bc11c844683672ce4014808d022604ec57e81b316960a4c0048bb3041a2d720d9c093173e070c57089eb03661f62089c0291712023459181b902262d2c1098bb100122d74266814115c20a8c3ec877322a62ecc1e183a3174d084e48d8885027605040048b9f15fa2b846188b5d0a7e01ec151837906361f643ef87e31766454c469885f0e8215ac3778b9513be0f143b1842102d2033c0698085042319c433a845f076a10c2089c0291712044c5918bb10c7a0504570807b0d9a1fca089c02902762bf40dc8029011a2c8c5c4810d069e09f41c1814115c201ec15187d90fbe1f743d888d3101620840898b5d096e30441338bb30e8215ac3778327137a1d8a089c35f0fca1d141a7830716122ab40af811303d2084c3168d0526aa1b142a88643051d06e601484cd16722c8c0148b8903722ec41ab863d04622d2c10882818ee62eca108c35b03d605044438ae1061a08441238b0884632c8c1bd810d03d60a0426241b9967200a45c4808d03722d2c4428b9f00122d740108ba7072e2ecc106c6ef11622e520dccb3906f604340dc8b5d05de01741338ba7072e2ecc377856b0926235c3f388290ec60f1411882c083730d3c1af81eb060e2c24123815f098a05fe03d820d054500a65c4808d16de06e45b7802902fe06ac4c1417f96de00a457e817f16ba260c18dc3a306362e9a0bfc02902962dbc1b58557090a260a014cb6f03722dbc014817f1646049c4c1417f96de06e459c8b6f049200a41b8817f0c2a081c0998ae082ff09241b8813315c2081c3bf82f917660d1c5a5402996de2bf40bf8b230372194c1b4802882ff2dbc0bf81b98f162ec20bfcb3916de09241a5877f176605fc30a81b9107e06ce8a991d7172905fe0068ae1172a032e14282a2811b05fc09d80cb011a2e2457e81b315c22ebc5ca815916720b24591877b176608ec5d3803b16ba0c6e02e8021169622145cf42c98a8e18dc03d82a3221a4d1a10bc021174d06ce0a0817f81962dbc0a1c795175d032e0a4808d019606cc5b88217164a2e2c2a6817f167609241b8814315c60a9c103862d05f246241b28b4c82ff2c945c582c907220cb41b2836b09322d3457183ad0dd20be43ec8827097e0dcc65f8b0b02fe08f45af818304ce31ca10bc4d703671e545b38b170c6e050c56c8547054601ec3ef885f268e2da2065c08d09aa06cc2408b7109b22c2c5b88b3b049a15b406582d716be0c6c3e741b389aa0234240814316e22cec26c8b7106d215343ac86c501962d7c17983a915fe06cc19a8ae3042e1f9c25e4217869a207c8b38217169a0574145448189021e545b344d98efe2eda26ac08d06d20b2426a84d7976e1dfc5b844d5811a0da4164848116ce1e0c5c742cd99b200e416644d3a0864404201910689a317c41138240899f489c120448189021e543bd8b74890302342a683a906d20b2426787950901133e3ca8b2e8903120457944cd82762bf2046c08d17621e1c5d744c582822b82046c149098a0232265c4e5033513163c5878716e112fe09e8afe811b2dcc3ca8bb4808f023402344bda3ae2e5a087c0211b7900369a4864d0f46155c1f9836b021e1d1c1c683d9090a003225dc797186511263cb8dbe87b71e5c20540158992005438643d987e610f414ac58d05290d1e1f9876f099219fc157c6fd02ce03ac22442958cfe071a11cc3d907b608e20fcd15500330d2c1b8801883ab1e240ea41af90fa12fa093c76f0cfe19ec264865300a60a541f186bb055e1b9200ac76f0cf606ac264839302221d1c35d86c100a600541a3401d86b218f40f58210802b00540fc400d838e19fc00e81af01d6049c00681f88973482c12044b7808a0d7c1f9935b022a145c18c819700fd0f463c48de285c70fcc341935b05c6145c32683d10d6512d63298053096703cc157816683171a0c37c88c50315122609d8256890b0fcc171864d231110ee4d68cfc87d723340b340978726025c07e42af8b9e086a00ac01501f90a5602983f309921dbc2f780d68527014c04183f301ae145c33f91d283b307bc1ae83870e8e1a0c0ec82af0ed60a5418140e5817e039407e405980b24c22074c7970875006e074829301d2) (ReplayFast.packedGroup 6 0x131c1b48653024e30b4625812f1046218c10d821d00d2173c19a81d1189d05be02986c500a21544329816f1aba0ee4697416f869205bc6d28e0f23ae1f9c40f9257051505be1dc89eb050a368a079c13f071604fc5eb826700a215445e7827d00a6131c329836908e2049c5fa8bbd010e4d4c5fe80eb062a2f0c126888a81d7086c10e816f066a0742046c27d0116009c3298029030201440298551098e04dc04684b30efe315a046c0510aa209f4029865306d2105c1b980eb0efe03cc6b48e21011a32da075c0510aa209f402984c701d503ce13e84c70d8a0c2c12c86e50d7603cc7108439014a27ac6fd87dd09de0ecc43a8260830304fc13e805100a61544263838b02f712d402840eb8ca612ca03fc33300830cec13981da804f009c04580eb0052010403f8ce119ae101418683a31a2222140108d0e80ff00a404580eb004e01040bd81810efe081410382f3040e0dbc65f807f196e06ac607407f86ca0c44232811500fe17a44c242079b5e06ac616420587be36320c0c0290efe05ec15187d922a6081410382f305461f648a983c306e601ec65f8181196e0e8c658418183021f7c42f88851c42115c6fd82311c35081e1b98daf0302178465f8c8c840b35b46c683c30746361a0bdc77f02f60d9409f8c0503cf1a0c08a819780fe17dc120417b827e2f4a020c04119c20c340d583a31836017468840418efe065c13e847103ce0c54020846504fa06ac1d1811502f6303a020c12506e6010419c83a3191a017465841e7832e09f423881e7040a119403d854704fa11c40d58c2d1892099c21082a326b6145c08a86e907221a0c3ec87df104e217c6398183047e0cb48c4862d0865081603d8547069204941b9820705461f643ef87dd22a6217c4108181053e36bc71083270aa238a423384f71c36108407f82ad09460ec43628435040a0a2a0f3c28d05461f643ee88271042079c232834903561a0c08a8391185a312c37482670576447c63941e783ce06ac0978c2c851b01ec1a4812506e60a8c3ec87df0fba454c413885f10420a7c0c08daf064e38841338e2909ee0aec194832d067e04ac0668107047a026c0c1828d0e260b0215dc55123121d6432286c50da60a2c040836c853f0dcc0f383a326b60c8c2ac82310256115c6cd80d51be9079e0978dae80ff0fcc08a935b0a2e01fa0cbc77f04fa11c40cb8315027e30145e183a3022a05ee128815f088205ec8604197827e30140c0c3f3022a4d6c28b86f9032e0cb403f404186ea0ce465b40278052022c075877f004d007e00f87f526861ba40cf87630cd2090c9b981f70152035c15d402783ce0b8c09b83751a36315c0138d8d00563884020829f196d0106182826f07120fb40c9805703da37ec02186e9019a132c7144027826e346c03d837504fa0be419c8207196e0fb4185819326fe37ec0f0860b0442060400580272106406483e840307f20104843908508c242220f3c77f05c60f62075c08b005203ac0f388aa87b304fc60241e78052022c07581e707b20c3223cc137184d0f663bf83d908cb04dc62b43d98196386a186c77f1a350236126808c83cf00a40f3813f047704dc5de41e78052022c07581e7027e2f220f3c13f180a09240198bf481d703ac0f38d2f199208ec6938885078235746b0802107b108ee09f8bcf1a5e0f6403d82a30fb2454c1e18d61050208ec6ae41e781d6079c670813f17920c34202c13718350c361868cd7110a0f0468780211a210c3602e8d110502343c4f587d922a6280a140c3f30501079e0758479027e079a153c36507e646243ab851701ae083610687688503109420281d103821b4c2c241e783d609241a583f3026e0a041868365110a0f042328207054e05fc17485e10c5a05743ab81e70c0e035a232cbbd17ae2fe40108bfc861b0c345e94281826e092413e830d05022ef2186c471040d0a065eb82eb003220fc8a991d717e903ae1f991db055e0a54061813f061a03ac6b08d271aba0a045e7430d9792335c68882b91a1d03ae15781370225030e1f983e30186193418680ea82270dc41248465177a044c613446588ca2f4c0658d8288cb09241b8811308c72fd417c81f983f2475a1e0c3c109050f6609b8c20855f0fcc1ec80f30e060aba218cd8113d638121dad1d71bfd022e0458e090f2a3702045caf5011502361a6808c86a30da48b642d98de20bd406a888f105a0b62198c351146104861a881210d9e278a165cddf059304848d98068847704bc8be8120825f029409740b3845613f2054c0a901660092097c6cf0519022e1dd8029027e04dc0458c3b1bca37a45f08dcd02b20b2469e8ceb007636540978d77026a06b66ef8021107904be02e823b1bbd022e01483b50f3600a41658795026e314c045803b1b5608ec1a38e248117314c1b98e1706d20d346b291d7010e1f9c8a987db107e04c404d81c9196601246c482f913d606b470e8dab0aa2099c09791890eb2389432586590da6030c2b7808b09ee0cc20e4c24d05fa0e620d6cd6506d20d3417c89eb073238741268551196646243ac830b0c96196436981c7035a07240f2433181da0bfa165c029026e1e5468b8c531c2e0a8c3ec915323ae35941c8856906e604ac06687df10be01ec1658dab07860bcc7128cbf0ff232cc34281d1084a38741dc82311b120cc46fb442589ee))))) (q (q (q (ReplayFast.packedGroup 6 0x15ac37784930426008a019c02b0286006400b8451002e085c0138c430efe01740f082811c0d00ae0a18137002e11440198113187600ac69e8069003215446e0807b01ce05e462d8c9105f6057c6e0807b0712005c2a8817d0eaa462436c86d3065a055411f86b3033e4bc20becc91002e41d40be907b059e41c40dd901682fb1c6c3b090770d5641e20bcc1431922057c8398c910442342c8788179094a41fc27f817c81cf15ac07382a282271dfc019c0170032030c22881e08057050c00b8019018600ac42b81eb022630ec019824719220c2c6e680870cee475c45887eb0dd21bb44078ddf0f8608da0bec6011b6904868a988dc8227005c061877f005737a462b82f9005501a60a18019027e2f8400b80c3071500660a18145002e044c0348d771ada361400c8d2716221d7c1d182050042361a00cc471028611e46bb81c9003101a60a18137022611c410f8017024201a4089821f07161dfc6d783b91c4101a60898471043e005c0be81d11bae34f45f08d950746099c0348dde83a305f4089821f002e076c1d181d11a5d076e00b8451004e08ba0bec21f022611c400b817d0243375c5f08d9504ce048418d81ac82fb11c40be4113843e050c00b81db1aee04dc58882e31a4e044c2288d8083b7050c09b8223043e050c00b823103da375c69e8de918762f842b581db13d63244073c0e70fb107b63bf8c051c4235a417c86cf0572076c5fd8e29196e0994071830b03d908c617191db179e357415c8d608447050c09b801708a2087c1118231002e1dfc6eb8dc117c21b3c89a80a50fba21d415084571b6908c642b834f1bd23014710824905f22f02111c223043e005c8ed8451046105f6111801902fa20fc42091530fb608ec4f591d7189508c6117808d1bae2f8418d82ca845f2fb470282b91c0d087e09f8142842f36540138da0841f32440138ca483c337a40138e0c83a32f3c1dc8d5c83970fcc264876f0bde0f8a0e4c83f22a6475c6c141ad88a237020a1c01708a200a2061c3f3052a030a019cc3b00663732091c251049231fa073c37f22a6234c4ef80cd26ce1eec091402b83f2386a00bc017005637940a28bae818f13ac8a0402399d62f8418d810b045d005e00b8137002e04ec0e440178056005c011814519d5008e01180170056031a011c023002e050c0a2802b01161e6c02b81b1035a3652011c0170056008c063c1451875008e00b8143028a00ac0458d77027e2f840118d9500ba0ee46ef8dd70f3613dc23380c70ade072c1d086fb0da6039a011c023005632441298d7705f617fc0af81d1011604142268db50c3245e411084d283b71b3c05289eb22fa0a3a011c08b0f360c2c0c980228287005c0a2814283a343e468590c0802f005c3bd8bb2828700ac0e88d3c802f2bf400b81c9028622140148b5d173e15540e9821683a3092c6e64143802e07241808044802f2c8c014802b002e2d2c5b78afd0aaa074c5d3805d16b9005e5a580290286005c1af8307183e2bf42aa93550c92195c0e3835f060e074c0ed8b0902ba094c0af929103a1050e01485550056050c0e4814106be074c9aa83070462192432b8bc3183e05740e388c104a6057c0e8c50318b107260158b6e83031ba467e4143987605045de402b8f2a07440158795039238240a18dab03020e445d7813f18020d1c712856f036246743b68d890d0a07041dc84251c39050e3ca81810f2a0724704802b1a2e083c1288cb30326050c02b830b00474dfc0f085c5043e008c1f381c6841f1e540e48e0900560dcc68b834b028604fc02b8c011b120be41cc88410fb627ac70e815d849e0cac32486570da6063c0e3402b8f2a2ebc3ca8d171aca00ac6d5815d026e314a0aec2f302b900ae3ca802b0303314c09b8bae80571e540158bae82bb170c00c402b8f2a345c6b281eb03020d2c0e48e090aaa04fc600826106ca00ac1828e1d0a8609dc3ec8809023a026c962918902ba083a13bc7950b763592130c7951aca060468b83710696362413082f9073109863ca85c31ac906fe1b2895e82fb2f3c2318bbc80af1554182826f037e1d740be820d00ad06fe1b283910db606fa034c0690f660cc2107c62d041d087e32b820d269e09dc185818f043d093e1f3832b07c61b6434381c681cf039c07041b18362192432b83a103821b541f841b18aaa1d741f381b10db61a1c0e540c78db2031a11dcd8313d6383a0dfc6d5037e063c8db82b7033e035a0dfc555037e0adc0b34231979e092c5fa415385f2054a106c6490cae059a103c6570361076e59c824b172907463bf8e2e83930e54215808a82470e240914181849e092468b41278302049c1578c2681e74d840f880a881d7022c013808d01e600a40e880eb1a5e349c4eb8d5d004235841e088aa81d707241b4865307e6014402985170aa203ac06b867f041903ae1a68d6d1b0636148eb802122a6361c41f81b301d632220e8c0f30052074445581c996221dfc1b9834d1c36475c3f391530fb620fc09881c90136012465b41d1871a476c15780511b0e349c6c185170aca10848cd866904fd020619e81f30daa0202079c029027e2f4c5e7823b027e275c5fc8bf5010e03cc5eb816f17fa0f041c5416f911e473c09440f3827e0abc1c5408d84fa00a4013808b011a11c4079816f025e06063bf8464825f01442a8827d00a6) (ReplayFast.packedGroup 6 0x50456f82a303be1f6208dc0dd002a02ec0028121028a075416d811b175205645c9411b82362e1a090c0bb028a005406e80bb000a0b6c090812f0f1a049c68a412f8f1238aa093c24b0f1a3852090c8850282048429e857505aa1e4c07f8e1282432ffc5e3824b17e5001600281450175001605d80f1000903fe2b0818c800b10dc00d856f000a104a078c451003502ee3cb80ff0a7203c406e8015187215843c48de3110a320405d827a81ff03c4090844881e31e5c0938121003603fc06e8575025e03c409f82dd04ae11b42b781430fce1f6c1518475065e032408486690e021bec8ce815706660cd419b86b30fc2115c30b817302ed050e16e814281e3332c09780f1065e15848eb9153112615dc22b8c6e81e315841e080ad01e2475c6ee915309da1b9a0a1d1d7065d04be1ed83c10069049e3cb80ff002a04443be83c11881048622880fe822715dc2788db882231e5c20440ff81ba00543c982450f2e15d41dd88851bb214dc2768561031a12ba07ac4ed17b903ae364845f0dd609ac15940e789c6013206ec0dd028a036c07540b586f2013606a80b4808f0134023811c81b703740a280e7002a036c07a80e3110a1e5c3be8d3b1a72350c01082af1a51036e07380e30782036a07ac7971839037606e8b2a81d71e5c69040dd802a15d406e8aed0f121e4c3be8b3d16762cfc44282af072e2cd45968021166d039e3cb845481c71e5c1fb40dd8f2e2cba06dc79708b5005609b813b0029035e3c48b4e802b1e5c00a8b40819f1e4c6bc40858efa2d4201ec77d1af9005609b80cf0f2e04ec5b480d706c2021400a803c810b006c228808481af157409d813315b214f458b80db16da13a406b806116cd035e2ba80d681b704ec2ba801b01af035c00ac0150885035e0df83ba817f02fc96240d3875a2e2a01ec39302221dbc264803d0bde07cc0eb40cf826e022a046c4e917dd022e3cb813b087d02161b084c90ede17bc1c04081872a0eea02ac65300aa1d5a034c26706ee3034248404f8356095a021c3890d060a440c3823e805b082c90485c70d6500ae9a78d0b0d65009e06d8b5a801f003c00580f4803f03fc0828bd10559006619a8468802f005c08d8029028a005c0158321002e00ac0148027006600640168d3d19220df400f8d950dde06146e685670cee1d8c46c88db026e20ac4078c3b0612021c0ec401f8032005c0158027005204dc00f856b0ca60c141d7813f005a2f840858d3d06fa275c6eb8dc106d2087421480431bbe0a0c6e64043866a0c1407180dd00860b840d181bc8067194c19b83110102013a013c017004e0c84015402d8efe0062013c029026e009c61d80331885009e00b802b004e1f9c3ed802d0aa20142013c019078a009c07583b51aa900b6014813f005a03ac2188bec80670234613401f803e30ea016cdd71aee27ac5f0402b802e046c0194019805a00a409b802b005200640198069028a37a2034c0170ca60da402980510a2e15449ad8145187636546e68dd71a7a021c0b78ddf0782015610d821d0b9e0cd4387403380520514045402b802e00a400c81451bd2022c1f9817a803300b40158017023600641ca8017011600cc02a8c571c1a0c840754055872a022c00b805300a21b1428b855126b601540758da11c0a00841728e070782360202ac01700a60fcc329812f184e035c33f82a68067005c014813f072a022c5de8c0517da03ac028851726b5006600c802d8236005a00cc02b002e046c00c8395002e022c190805523b6383200cc019022e0e54045802d006601561ca80eb003d00ce01d8016805b383406182af045e360200fc029072a022c00b8c43011a049a00cc01702360e540458029027e2fb46028bbd05c603aa00bc01700320d943b8801e804f37340438d3c803f007c67f8029028a009c675401f803e05140144015855e0d943b783c10cfe005200fc01f005704dc014401f8056007c6ca8c3b005a37a43778dc1005215ac3a08379021a293400c813f17c20c6c2a382a30fb21f7c3f1915311a6217c1e1812b078a1d8c6ef80d3019e0b746eb8dcd084202141088168805b00641b28017078222146ef8dd702de373404381e71a79007e0158c3b1b8200b45f0802900320c1400b82af1bd20dfc2b5826f06ca0a8c3ec915311a604ac06681211a7a0e2400f402d827e00a2015c027188600ac10b877f004e006400b81e1110a0f0470280211c0d00ae00c8017055e1dfc0f0402385ee00b200cc143028a00640118451002d008e675802719fd00660a181450032005c2288d77004e360200cc143028a050c09b801708a200ac0198d9504ce30ec1bc8143003204fc5f08c3108e20d3c2a880171b8201ec0118055062a083c0af806901ce07843a086ef21161c2c27b8467092a431c86590c103fe201c41087290515039e2a8847f0df101a618a8017028604fc5f08dc100f636541bc84710c5a4d3c79287cd03d21be40734055802e04fc5f08dc11b2a099c02a862d00d2039e0f086ef0ad60de415187d911a6209c4db406987e61a0c1f186070d6501566e0813f17c23734210807b0a8e0a8c3ef885f0865008e0a18019027e00cc0158c3b186211c469e8d9504ce0de4011862d00aa07842b586ef0926235c3e5405580aa377c9a98dcc8047005c0f5813f1b82099c1bc834f00ba377c14081e10e82)) (q (ReplayFast.packedGroup 6 0x1863e08061006903963cb845700da03942a8805100660a6c00684530ab612ac04680e708a200d2073c53d00c103960368033001a12ac07285550ca21d543628c81016a114c22e80e681cb01b4019800d0956320405a845d08a6039414d80530d8a039e081803c81cb00340198453016a00d403d877d059235f205ac77d1bb901b62ba803304ad01a63cb83ee806700cc034800d257101a63cb8033001a2b64034806d15e61dbc35681ca80db15d403681ab029501b65b582b9030d01a608e80338f2e00cc072800d01ce1144274853d0ab602d403680c30aa201a205ac55b05c64d6c28b806980a201a42bb406d89d214f42ad806d055e02d401f8576816b372415c8d7080db01b40878d9080db13a42ad806d09d214f405a40e78066039400680e708a22f62073c4e90a72039c5e582e3016a2f52073c4e90ab606345ed40338f2e0394006855b01ce14f4228803303564d6c25d851709d201442bb886d173900ce00680e501ce14f42ad80330aa2014409b8c1309760a8c2748d068067003407280e70a7a042c2558c81026e12ec60e8c370572309401982af185500ce61a86f10ab610842bb8893112a209c11c87db064a2e7418480331815039e09b8bba81cb1144072403f912622548a987db23ae00fa072c79707b600340be86d70ab6039c341832f01ca0a8c18f87db0c7a225422b811281cf0f6c071813702220cbc2ad84e90319039698d847480db34a40c68d9280d3224c44a91530fb60f0c07e403f825a2f2a006c141027e0d140a087970342065c09f803f00da00345ba8b2f16ce2da429c822c807f003409f8133023500360d0855700a2065c4c0800d0186221409f84450f2e2d040348b2e801b068403681970ab604fc006804d039a039401f80e701de2d1c5a281bf1685039e0b48b2d01ce2cd2077c349021a2604255800d01de01b40e880d505d6099c16383c302aa0c5c78141d18ab62d545ab81bf16b100fe25581690aea00fc05a8b52839b06844c0813f088906fe271818d8a7206320cbc197037e06820e4c7931bb106fe09f81bb02820d120ddc36b03cd06860a0819d827e04720cbc797028204fc21f41438786050a009c38706be020c32980530a2e105c0094069962e01a45a94187809a0054577407f89da35ca001c74707220d44316865900fe000c8af40c78ac6031a027c04f077505fe1aa817e82fb1e5c236417b8ad209fa0bcc423005105de21789be82e308643cd416988f600a206dc27d01b505662cb8294809b09f4026400984fa0022002c27d000903b6076918882ab0ddc0ce41518ab6158461c412d81ba27ac69c4069821a0354034412b88ea1f6c151840a812b025467389eb199d025615180951b7a02946b7411993d6372207ec4771b2101a61bb82670ab60bbc27486f100d20b0c288929a81bf156c134406f848e057c861406584fa051400440479192233c8a987b10256454c39f810d025a05440234041862209bc0c989f901be05c41df802480230f943594009809a002400883450e860c84032403787220d8401b8811060500de1b081ef043a1034020401186c207bc1c1893510220732004c27d009a00dc004811526b6145c290868300de006c0088155023a12840338119135a110433286b30bd248d48d58419083a127c07e415584fa013401b8009022a1a0c1b2819682372c0c3c28af2801300dc037801b002210b42008797110a0b9c01080090235008617380210801050e5aa8ad705462c5208ec797088503f63c481691755034e220923480df114401bc41304fa013401b82d1068900de0378437003622140e7801104fa0134069803718c610ea069c05b083e15842bb88950fb61e4c06940e586e60de45a9407d95ee2b441518aea80df09f4026806f082622140e781b1086d01be209827d009a0d943ad85550c9210f403780e50282086403e86870341039613e804d06ca1d6c3248555087a11342ba88850a0e1d6436a801102960564168861907060e7414e843702861a1c1de8c9880df07d4213806e812f156c12f408b8b1a163c103406587962dd43c88bb880b714f429c8ada80733364166803900ca016a008c27d009a00440d5808a812b0d5429e811c802309f4026801102b20d12008c13302ee09f4026876f0d0e1a14264874702760554255838f0aea03f404b9261232a0eac11e832d03ea039404a8011077503960bc80e507d505e6220848f0e1905de09d8218812f0cec137809682ab04ec0aa416f8f262ea20acc35b063905560aa801b0f2e2db20aac451068904863be8ae6809b048400a80dd000a0134216888508020024010c77d174a00845b1404d86b60e1c0aa8067001205043e4888705d2013444284a10f122e645868b6123ae061406a86f10919013625585750a06073c0ac804d0f1205a65d1802116c101361bd84ab039e15d428180ef00ce156c680829317d605a40268b05048e2c520b4c10d1ed642bc06a8b5916ae2d5422e83cf23ad05660338af115d212840c2829321b6091c575415588262214004841f0f262d7c0108ba082871e4c585412f8f122d82090c797068a001400a8af302371e243be8b7316ea22141578b6b00422d4a05dc7930489001605d81450176001408d8121024e051414982e6824302ec0a2811b000a02ec06e80150242049e3c48baa824334045c38afb1642) (q (ReplayFast.packedGroup 6 0x35dc6ef80171bce1b346e68421010e15942a4873f021601e48eb4023800600fa00fc003003e051c00b878b1c4d007e01d8147007a04dc0018017008601440018017008601140018017008601340fd878b07764d6c08a8683000e148428b8cb50056007c01140518f16315402e8dac808b01143c582b91c3d01160018044809b000c17c80170f1631546b381f91c3101163c58c028087000c3c58d8a807f005c12b403b8f2a00ec01f8003008500fe001803f00761e2c0a38e2d1a3238c4022813718a90116001845108ae38647058df9008a1d0c6b340458aca475c21083d5010e4682021c78b028e389a01fc75f007b00ec0a382568077000c0a38016806b476c12b40338006054c6bb82fb192100860018bc480370f7403a401580061e2c6b3401380061e2c62a400d8006365402e8c3a800b0bac00240098aa602c2003c15903260c2c1318042800b0d244dc4003800600140a28437000a0514003800903a6155400d4009800a05140018020800f00140a28413000700140a28003000e00d4680803a800f00140038145000601940a08033001a0d7c680813b060e2e1c0f3801316422b7c5c9831f002a0022019c14501e1003600281450065001e001800500ca001c0068d01028a006c5a4400d800a001c0a2804c800f00f40038437007e00340228004807f00f40038412807b00340028003028a00d468080450077006c1734035800a051407880338006049a006c27d001a001c18c843723b60086001816e802b18b420b400d801a001c078400d8006003400382e6801b001413e800d028a062c18c400d800a09f4003831902b204ec2288009800a025c0018575170e2cdc5c98afb0f1206345d582d507e60f82003c145000b1e5c004857502e2114400180090aea095c0b88035000e003401e80050642221409f8137053602d4229936909da039a006c003000e002401a877d00422f9c006813726d200242ba825702e21544028829b01ce13c422b8cc6801b1df45f3827d0a7202d41d2839b057a1f6c287923c80131e5c2ba80090776000c00680150066033c0d88004806700540018009001a15d41dd80e9068a04dc09f80bb0ac21e4c258803b000a04d444284a9074e039a00ac003001200348ed856f0aea0eec1a2813f0f2612c415a83b903921544233842509ee018c3ac86d301da04e2006c7931bc100263cb80030012003401983a30782005406e8d71184a11f422883c11ade001c0c6828100fd00ce6ba800503560c843e08885037605446748dbf1902039c5ef4009800600cc228800923b615bc1d18007026e0a0413e847d027e014c02b803f00aa1f648a9805b1b260ee46e4405b9996475c1b1857680ab02541b4805480af2f645e58bdb01ea0632029cc2b17760ee461b400988a200245ef8dbf0a72037c029855100a233a407384570119014e64081651ba900ce08e819d02fa0e7c019800307a20e8c07181370222000c1e8856f04fa0cbc8eb87e70fb627ac67b846f0136119c27b844d078e4a0c90480e1050d00ce00183d10746038c00383db026e0444010817d065e15bc064810923ae19a438086fb0fce46740958329066a055c10e402180060022006c06907a20e8c0024009827e001e00d8b6c800715d4010800302e2051421b40038f26001c0108003028a00245a64003800e00842ba83bb00760024442802100a613a401985750776001c01d800309520d9400684b10ab604dc05d80e701d2022c2aa80570eb20ad436a837901aa063c0c0819a80771e5c6bc40078f2600cc00384ab0076051402d835f008a15443ac91890b8e1b4c0c784b902c500ee01d80070042051415c8ba08077001c010800d028a0712003c021068a1e4c0108033026e02ec2ba83bb001a156c258805d056a00ec254800702ba03a427480e6800f15d41dd83910ab613a407380e90aaa014c06086c50eaa1d6432b820d0fa61db40c78521000d014e3cb81c880671e4c010803300a612ac09d800d038a2bfc95e853d167603fc5cb405b8042104a029c14500671e4c3cb803300422dc2019c7970f2600ca01fc895007e1f6c08c8d70806700842578021001a2f8c69f8137187a13a429e80fe8043003401980531a0200840a2835f03ce048419083130ab61df427480e71651014e010803300a605140c5842c80a700cc0368033004206ac0a284a1015a013600480d6804300cc006804d00b60d7403080530126020c3628517028a015404284ab039e1df457380c11749004e049801300410186019845100c205140bc849b083605142ad84ab031a115c162406d828a10b2030c13b028a128202dc03300b601360a2804c80b700cc006855b01b60d7c680813b00b605141838c1f00c203740c38b4309d206345a240619a020184189877d161e2b9c594806d167d0186680855b095615d406181cf0a060184072806f15aa0ae459a406f80de01f2072cad305722c1a03ecb1b031a2c72030cad105722be202dc03301b604ec680800d00fa016c274806081b700cc0a2849b001a036c24b813b0942106c8eb87e70fb60a8c228817881b71e2457240ad80ba04ba03ec145006501862ad80610aed01b60af824703d605fa030c893112a454c3ed814300f900ce019840f0f2e00cc03680e50f8200d4442800d17d6156c2558c8108a6018414d8321026e036c056818d076d) (ReplayFast.packedGroup 6 0x3bc0859060804b416c0669138803b41a48a180fd227d004e009905b20c2038c8294013802644bc07e91268027014c0749138800f048400e8143002e04dc0128041000e04dc00b838d00d2020400a801323b6056400f826f060a0d8402191d70fce1f6c098809b119a009c01f91b680871e2c031404180d2054c00a801302ca06440658062806700541248164804f0c141c680410e06068c013803280830e343109309007f056c37e826f071a059c021867b018500ce1b0830504de1d1c04e81a9102205f42cc81f1037a02a405f80b8800f048401f80070241009600e804101890076090801d000f02048ed802b000e00cc062401d81020074228800c803b048409b80db060a09bc00b80cf071a01a40408159003a02141b0812d0fce1f6c3fd809b102210a496281b50da2010c0ba81f102ce02c404c805900490076090827d026e01a402d81eb03f6005c030808101b60dec067854906b21cfc158812d0182025400e87e700ee08243ed88cb0ff61d4404786cb014e1b1c0b640c5809e005c03480810d061144006801306e64d9c0ae931b02a632fc3c5808a80d301a40a84095821a070a034c145012901160a28028801b005c02280c900d20184210800d00f60212006c3a301be4d6c29181150d061dbc1c89175006e00340cf86fd02b6006c20a86b280f7151c151910d00f500ee333803b018a42920a4c02902871144040401b82ae006a057c553015d003600680b4805f0d7401741038f16036a04ec38d04de0272037c103028601ba00ec4510039050e081815e827b05743c5817e803b0214064801d00b501ee03d863d086500f601e919080430cd4194802080a7100c029412589d6014a085c3ff00a503f61fe805281df0fec02940e987f2014a071c3f500a503661eb8052819b101c02940c78c02014a049c569012502c61c68180807f0c2c01f406ba6b201aa00fc395003d026613c8098808f1524023409386fa08d2021c04304b5017e029805f239205c203cc13f0125000e00180fd049a01e2040c0b10101030e29883dc8183033c06d814d23ea04aa05dc367043902c634a80170776005c3c38186814b0f5402940a182ee141c33380c5022600ec852404f827a005c09d804e807300e402940978986143c260408d89ce11742108563035d014e029808d0186051c0298b65011b05240a2808c80a71e54029814708b22dfa029c0170f16014a01dc095017602940734021a34a00f2002c017031a03a40498081000a0084050806d0076025c09f80ee812f049406782f1022e025c06e825702d21d0c128808a8143008406780e906220bcc04b80dd0de204dc02a80d507861fa4415888100c6028406381830312014a01dc13700a9008609f80cf01de04dc02a80e901e6008403683110216018c8eb80870fda02c4045816100760e140b58259231a014c32a82f3079a427481083f9213502c61248ebb01b100861a681b3028620fa002c017031a033c0748093010202c401080c101ba04fc04b80f3026e03bc13380cf06de01543bf8c5d00a2038c2b7806323ae00143f4882b057e0b0406689ec800b13dc085826706920dbc8eb80870ad21f9c3f587e922a61ebc415883f000a089411487a50a26112c1e983a8812f0e8c04b412783de0a6401e823c8183005c0c680cf012612ac09340978efe0142040c017012e02040604097828a025a093c13f003d027604e8270815b0524093818d028a02b2093c18d028a062c093418d802e061e0a28092830b02d403480ed07720392035c06b05ad06060b382de817f0d840ba80be82ff016c07280df01b60b6407641098212016c1bd80da82fb0b4c9a84179889e00a202fc05f1a56410202fc05f08060ff487e4171982e05c48818407220905c61fe83ff220d05be27380e68083048400b82f905fa1e2c03680410161048600b812082db1ea4136416981de0d341b786b900a90596045878b010904c63fd813082bf0bd4076415d80da1e2c037415580b6061407641538f1603c20a8c017025f04bc0774143a2a6475c031413987d2089c6ab4131826203c209ac145004504be3c58068825b1e2c095c05b23ae0182093c787012d02b63b980ac824704ec090c093023b1e2c06b411b8026036a08cc28707d1000e0018122802f000c00b4029800600a2089c00304e9044600182ec821f000c6184109800612b2081c0030bc103fe0018afc81fb000c66440f580062ce2079c0031acd03c60018e0a81df000c60140ed80063652074c0031b59039e0018b9e81cb000c6eb40e38006387a06fc0031bbd03760018e2681b7000c61d40d780062dba067c0031bcd03260018dc08187000c6da40c18006379205dc003169502d60018d768163000c6c540ad80062eca04bc003175d02560018ae08127000c5d8408d80062df2045c0031a3102160018cea8107000c4c9407f80062c2203ec00318fd01e60018c6680eb000c607406f80063242036c003196901a60018be080cb000c652406380063862030c0031b9901760018ca680b7000c69e405780062e5202ac00318a9014e0018df880a3000c718404d8c9e3022022c0031bce051c5b940438e921d2c03a403f82d60d848b380f3258900f619492d080770d84188816d075e0d0c303827302ad00ae001801f17c204dc0018d3d1876000c00b8de70d16000c0d68003149a)))) (q (q (ReplayFast.packedGroup 5 0x4fc011801b000500ae228802880371a0c33d802b0ade13dc23381c101c100260198459002e095c22884590036000c1b380090051006e98d876f08b2000c019802d0296013400d8311016e104200dc003002e00ac2b784f706a6456438086fb241203dc66a801a805f0774359402d88b2005c2288457244e00d4987825903ca04e406886b10c0e00b40178256805b000c143825d005a1bec294801a806b00cc22b922708b2005c01a848b02d61ac467d8199233a095a01ac03308b2005c01d803502b2095a01ac457006a0fa201dc03308ae489c22c8317099e00dc01d83e90232467437d8157051205cc0cc403b800617ac17f86b303c600ac10a8008806f1164011403388a2011200cc13b003204cc0034019802e1222009c08b049203ca008c3e9256e33ec008400388a200a4019801908ae1404228803b006e010c020830506220c3c08180590092017c001868300a60e4401c86b10025014e12a83c9239a173414b8c8704850126019803b061e0c1400c8457023e04fc02b40338032115c28084510076010c0208d13055601c40298033004e00e408f8048806701c401d801908ae140402080431a26014c081845100b2019c01b82ab0e9a1abc67d801300be0e4401940718076344c09040678076115c22882ab0032140401b80430e9a1ac41f283e90071009e09c80388027115c3a68cfb0ed606dc009874f004d016608680e501be018407680c90de2035404640578076010c00c8041104a01263a6813c807700ec09f80430076050408e403b80861d3400c8049028a00ea024c06900320104003814b003e015a01dc1130a06012401d405781da036c07280df18d602d201bc037029101260b782d4806f04fc0a28057008600640208059006e051402c806902061d3409687e70fb61fec04d80490279016600f818480af05240a28053827e001a021c043002e033c0a2814880871a540028395000e005c03c40198d2a00648ed800480331e2c029801900d204fc06b401980ae014c02180410206045c003854906b215bc3c580ed00c20de436580590fce1fac3f687db1196203c075814d0ff61d4404f80a30c5a4d6c02d808700ce02141b084290031019e03882090c7618c4100814f046501669ad812a80af014c3c580e480a7010c2b78041070e4d6c1ad80670eda0e7437482e9061e01fc22b817701ce03fc02b80f50d96031c8eb87ad0e75010e3a680430282051422b80a08087476c021401980320872021c11d027e1e2c0c24041802e04dc091403fa35e33ca013c027007e4154071905c807f03f4029912a804f44cc89e80e920c90096188801e803b00e48e1801d004a) (ReplayFast.packedGroup 4 0x46743b585ed03710026005801b00121a0c01e400988b2006c0058033002a002400e813f000e069a00ec457002a489c228800b043646bc004801d0072116400d8003006600842d98ce519e9008622b91db0a09006e005821b002a002400d801d88ae4c1200dc4590066002c00d8021002a002400e4021809e07f40a5401d8d66069c2f98693003207cc05d814a8017193c2288457002a002422c9227006618b435686b10c8e008c00b869500064c6c3b781c700d611cc3e48005034a042429085170ab20ccc19483350016080c00e802104fa02f4034814b0a2a0d64156810105521b143a88047023500562288029024e116400b81450056005402d402b827e11640a2802d00c204dc06d808708ae006c00380ed0056037c05280d50de204a409291cf012d00ae22c81450036001c0048003024e00ac09b802d006201bc0aa806101b6021c228845709ee42544ec80888063001c0aa806101b6021c0888315212900b622c8145027e00b4003801a805b116434a878b000900ae0048459024e01f4015845908a2019402e8421002e01b439f85450106115c09f813700d2043c03a91d70ad2021c0bd87e70fd61f6c40e87af0ff605342238031012201cc06c822b01661ff480e8889203d006e22c81348013116422b8009009a1ab43d5802b028a)) (q (ReplayFast.packedGroup 3 0x114422b86f9048207dc91380010cca1ac42e385c9233a466c01c85210a2e129c080850480031be4196868304820e449b984590006013c2288457000e06540058001015e052a000c45908ae114437c86830482001c0058195065a0cec1c89373000604fc055800d000203ec27b846b06ae007a000c45908a2115c37c86830482001c005813f001a0654001839126e602ac9138193002a0d04196833b009e041c1d1801f001e00fc1528001004d0056001804f002a04fc08280f9001a012c0124015829602f418b400b8df20cb43418241005e221a003c683000e02b4409816301a61aca003c0290d060e4409f80070d66) (q (ReplayFast.packedGroup 2 0x5e4000c0810066116400b8001025e04fc090400188b20004019801700120594228878b00c20324210807a8003116400b84510002011406740018012116400b808b0d2a001400080f300320154031808708a203c421084570026024c02891db01ba00440529098800302b401b8683072211640018009002e) (ReplayFast.packedGroup 0 0xc0a380008007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32766 : (runProg 6 (evenMask 217) (s32766,get4 s32766 0) p32766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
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
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h60 h64 h72 h80 h88 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32766 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,Z6678,(R u1 Z3 1)⟩,⟨Z1105,Z4415,Z1105,Z1105⟩,⟨Z1832,Z5183,Z1832,Z1832⟩,⟨(R u60 Z2648 60),(R Z5792 u103 103),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z270 u8 8),Z3722,(R (R Z6979 u70 70) u88 88),(R Z270 u8 8)⟩,⟨Z1316,Z4619,Z1316,Z1316⟩,⟨Z2160,Z5336,Z2160,Z2160⟩,⟨Z2820,(R Z6036 u70 70),Z2820,Z2820⟩⟩,⟨⟨(R u80 Z604 80),(R Z4079 u12 12),(R Z7646 u88 88),(R u80 Z604 80)⟩,⟨Z1440,(R Z4935 u12 12),Z1440,Z1440⟩,⟨(R Z2289 u124 124),Z5477,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3042,(R Z6248 u88 88),Z3042,Z3042⟩⟩,⟨⟨Z934,Z4260,Z934,Z934⟩,⟨(R u93 Z1580 93),(R Z5019 u12 12),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u104 (R u80 Z2479 80) 104),Z5620,(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,⟨(R u64 Z3272 64),(R Z6488 u88 88),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,(R (R Z6737 u68 68) u71 71),(R u65 Z31 65)⟩,⟨(R (R Z1147 u70 70) u88 88),Z4470,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u45 Z1873 45),Z5230,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2687 49),Z5846,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z469,Z3774,Z7245,Z469⟩,⟨Z1351,Z4671,Z1351,Z1351⟩,⟨Z2184,Z5380,Z2184,Z2184⟩,⟨(R u64 Z2849 64),(R Z6082 u70 70),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z696,(R Z4104 u12 12),Z7730,Z696⟩,⟨(R u29 Z1476 29),(R Z4960 u12 12),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2318 109),Z5510,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3060 60),(R Z6354 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z981,Z4308,Z981,Z981⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5038 u12 12),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),Z5675,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3320,Z6542,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3615,(R (R Z6822 u68 68) u88 88),(R (R Z87 u68 68) u70 70)⟩,⟨(R (R Z1197 u71 71) u88 88),(R Z4524 u103 103),(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨Z1995,Z5267,Z1995,Z1995⟩,⟨Z2757,(R (R Z5958 u68 68) u71 71),Z2757,Z2757⟩⟩,⟨⟨Z506,Z3860,(R Z7501 u88 88),Z506⟩,⟨Z1382,Z4715,Z1382,Z1382⟩,⟨Z2213,Z5420,Z2213,Z2213⟩,⟨(R u113 Z2934 113),(R Z6130 u71 71),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4159 u103 103),Z7789,(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1496 93),(R Z4980 u12 12),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2335 45),Z5540,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6410,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z998,Z4347,Z998,Z998⟩,⟨Z1749,Z5074,Z1749,Z1749⟩,⟨(R u113 Z2550 113),Z5720,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3372,Z6579,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3671,(R Z6864 u68 68),(R (R Z162 u8 8) u12 12)⟩,⟨(R Z1226 u8 8),Z4550,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u45 Z2090 45),Z5318,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2783,(R Z5996 u68 68),Z2783,Z2783⟩⟩,⟨⟨Z547,(R Z4051 u12 12),Z7578,Z547⟩,⟨Z1409,(R Z4916 u12 12),Z1409,Z1409⟩,⟨Z2242,Z5449,Z2242,Z2242⟩,⟨(R Z2994 u124 124),Z6190,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z904,Z4206,Z904,Z904⟩,⟨(R u93 Z1531 93),(R Z5000 u12 12),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2386 45),Z5572,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3216 64),(R Z6454 u88 88),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z4382,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z1789,Z5143,Z1789,Z1789⟩,⟨(R u49 Z2589 49),Z5739,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3456,Z6640,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3527,Z6683,(R u1 Z18 1)⟩,⟨Z1111,Z4419,Z1111,Z1111⟩,⟨(R Z1843 u40 40),Z5194,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2664,Z5807,Z2664,Z2664⟩⟩,⟨⟨(R Z321 u8 8),Z3737,(R Z6988 u70 70),(R Z321 u8 8)⟩,⟨Z1327,(R Z4631 u103 103),Z1327,Z1327⟩,⟨Z2166,Z5347,Z2166,Z2166⟩,⟨(R Z2834 u103 103),(R Z6050 u70 70),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z618,(R Z4087 u12 12),(R Z7671 u88 88),Z618⟩,⟨Z1445,(R Z4947 u12 12),Z1445,Z1445⟩,⟨(R u45 Z2297 45),(R Z5483 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3047 u124 124),Z6256,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z954,Z4272,Z954,Z954⟩,⟨(R u93 Z1590 93),(R Z5024 u12 12),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2498 49),Z5643,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u64 (R u60 Z3276 60) 64),Z6500,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3574,(R (R Z6794 u68 68) u88 88),(R u1 Z36 1)⟩,⟨Z1155,Z4492,Z1155,Z1155⟩,⟨(R Z1920 u103 103),Z5243,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2720 113),Z5856,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z488,Z3799,(R Z7320 u88 88),Z488⟩,⟨Z1356,Z4679,Z1356,Z1356⟩,⟨Z2188,(R Z5393 u103 103),Z2188,Z2188⟩,⟨(R u64 Z2858 64),(R Z6092 u70 70),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4114 u12 12),Z7737,(R Z745 u16 16)⟩,⟨(R u93 Z1484 93),(R Z4965 u12 12),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),Z5521,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 (R u60 Z3064 60) 64),Z6366,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨Z985,Z4314,Z985,Z985⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5043 u12 12),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2521 113),Z5697,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3326,Z6550,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,(R Z6832 u68 68),(R u1 Z91 1)⟩,⟨Z1203,Z4531,Z1203,Z1203⟩,⟨(R Z2001 u40 40),(R Z5287 u103 103),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2768,(R Z5966 u68 68),Z2768,Z2768⟩⟩,⟨⟨Z510,Z3873,Z7516,Z510⟩,⟨Z1388,Z4720,Z1388,Z1388⟩,⟨Z2220,Z5426,Z2220,Z2220⟩,⟨(R u60 Z2949 60),(R Z6142 u71 71),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4170,Z7835,(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1501 29),(R Z4985 u12 12),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2339 45),Z5544,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6424,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1002,Z4355,Z1002,Z1002⟩,⟨Z1759,Z5097,Z1759,Z1759⟩,⟨(R u113 Z2554 113),(R Z5725 u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3384,Z6586,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3680,(R Z6869 u68 68),(R (R Z166 u8 8) u12 12)⟩,⟨(R u29 Z1266 29),Z4571,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2115 109),Z5323,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2787,(R Z6008 u68 68),Z2787,Z2787⟩⟩,⟨⟨Z557,(R Z4058 u12 12),Z7590,Z557⟩,⟨Z1413,(R Z4921 u12 12),Z1413,Z1413⟩,⟨(R u60 Z2248 60),Z5458,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2999,Z6198,Z2999,Z2999⟩⟩,⟨⟨Z908,(R Z4223 u103 103),Z908,Z908⟩,⟨(R u93 Z1535 93),(R (R Z5004 u12 12) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2397 45),Z5580,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3258 u128 128),(R Z6466 u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1042,Z4387,Z1042,Z1042⟩,⟨(R Z1812 u103 103),Z5150,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2603 113),Z5746,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3463,Z6647,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3542,Z6694,(R u65 Z22 65)⟩,⟨Z1119,(R Z4439 u103 103),Z1119,Z1119⟩,⟨(R u104 Z1849 104),Z5204,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2675 u124 124),(R Z5823 u103 103),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u1 Z415 1),Z3756,(R (R Z7083 u71 71) u88 88),(R u1 Z415 1)⟩,⟨Z1335,(R Z4647 u103 103),Z1335,Z1335⟩,⟨Z2175,Z5368,Z2175,Z2175⟩,⟨(R Z2838 u103 103),(R Z6058 u70 70),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4092 u12 12) u103 103),Z7690,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1453,(R Z4952 u12 12),Z1453,Z1453⟩,⟨(R u45 Z2307 45),Z5494,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3051,Z6270,Z3051,Z3051⟩⟩,⟨⟨Z962,Z4278,Z962,Z962⟩,⟨(R u93 Z1594 93),(R (R Z5029 u12 12) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2508 113),Z5654,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 Z3280 64),Z6514,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3585,(R Z6807 u68 68),(R u1 Z40 1)⟩,⟨Z1167,Z4497,Z1167,Z1167⟩,⟨(R Z1946 u40 40),Z5258,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2743,Z5868,Z2743,Z2743⟩⟩,⟨⟨Z498,Z3813,(R Z7341 u88 88),Z498⟩,⟨Z1360,Z4696,Z1360,Z1360⟩,⟨Z2198,Z5403,Z2198,Z2198⟩,⟨(R u104 Z2878 104),(R Z6106 u71 71),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R Z776 u71 71),(R Z4119 u12 12),Z7750,(R Z776 u71 71)⟩,⟨(R u93 Z1488 93),(R Z4969 u12 12),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),Z5528,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u60 Z3068 60),Z6382,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z990,Z4327,Z990,Z990⟩,⟨Z1712,(R Z5049 u12 12),Z1712,Z1712⟩,⟨(R u49 Z2525 49),Z5710,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3337,Z6558,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3641,(R Z6842 u68 68),(R u1 Z101 1)⟩,⟨Z1212,Z4535,Z1212,Z1212⟩,⟨(R u104 (R u72 Z2072 72) 104),Z5299,(R u104 (R u72 Z2072 72) 104),(R u104 (R u72 Z2072 72) 104)⟩,⟨Z2774,(R Z5980 u68 68),Z2774,Z2774⟩⟩,⟨⟨Z525,Z3879,Z7524,Z525⟩,⟨Z1396,(R Z4904 u12 12),Z1396,Z1396⟩,⟨Z2231,Z5434,Z2231,Z2231⟩,⟨Z2965,(R Z6154 u71 71),Z2965,Z2965⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4176,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1506 29),(R Z4990 u12 12),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2361 109),Z5549,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3183,Z6434,Z3183,Z3183⟩⟩,⟨⟨Z1006,Z4367,Z1006,Z1006⟩,⟨Z1763,Z5111,Z1763,Z1763⟩,⟨(R u113 Z2558 113),(R Z5730 u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3417,Z6594,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z255,Z3707,(R Z6946 u70 70),Z255⟩,⟨(R u93 Z1286 93),Z4595,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2128 109),Z5328,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2801,(R Z6016 u68 68),Z2801,Z2801⟩⟩,⟨⟨Z562,(R Z4066 u12 12),Z7625,Z562⟩,⟨Z1418,(R Z4925 u12 12),Z1418,Z1418⟩,⟨(R u60 Z2259 60),Z5463,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3009 60),Z6214,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z923,Z4235,Z923,Z923⟩,⟨(R u29 Z1555 29),(R Z5008 u12 12),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),(R Z5600 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3263,(R Z6472 u88 88),Z3263,Z3263⟩⟩,⟨⟨(R u93 Z1076 93),Z4401,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1817 u103 103),Z5164,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2613 113),Z5754,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3488,Z6658,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3547,(R (R Z6720 u68 68) u70 70),(R u65 Z26 65)⟩,⟨(R Z1143 u88 88),Z4455,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 Z1856 104),Z5216,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2679 u124 124),(R Z5830 u103 103),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z455,Z3763,(R (R Z7109 u71 71) u88 88),Z455⟩,⟨Z1346,Z4655,Z1346,Z1346⟩,⟨Z2180,(R Z5374 u103 103),Z2180,Z2180⟩,⟨(R u64 Z2842 64),(R Z6074 u70 70),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z688,(R Z4099 u12 12),Z7699,Z688⟩,⟨(R Z1463 u124 124),(R Z4956 u12 12),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2314 109),Z5501,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z3056 60),Z6280,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z970,Z4296,Z970,Z970⟩,⟨(R Z1627 u16 16),(R (R Z5034 u12 12) u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2512 113),Z5666,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u64 Z3284 64),Z6526,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3594,(R Z6812 u68 68),(R u1 Z45 1)⟩,⟨Z1187,Z4516,Z1187,Z1187⟩,⟨(R u104 Z1961 104),Z5262,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2751,Z5935,Z2751,Z2751⟩⟩,⟨⟨Z502,Z3830,(R Z7489 u88 88),Z502⟩,⟨Z1369,Z4706,Z1369,Z1369⟩,⟨Z2209,Z5413,Z2209,Z2209⟩,⟨Z2916,(R (R Z6122 u71 71) u88 88),Z2916,Z2916⟩⟩,⟨⟨(R u80 Z809 80),Z4136,Z7777,(R u80 Z809 80)⟩,⟨(R u93 Z1492 93),(R Z4974 u12 12),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),Z5535,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u60 Z3072 60),(R Z6402 u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z994,Z4334,Z994,Z994⟩,⟨Z1734,(R Z5056 u12 12),Z1734,Z1734⟩,⟨(R u49 Z2530 49),Z5715,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3353,Z6564,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3649,(R Z6850 u68 68),(R u65 Z128 65)⟩,⟨(R Z1222 u8 8),Z4540,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u104 (R u72 Z2076 72) 104),Z5313,(R u104 (R u72 Z2076 72) 104),(R u104 (R u72 Z2076 72) 104)⟩,⟨Z2778,(R Z5988 u68 68),Z2778,Z2778⟩⟩,⟨⟨(R Z536 u12 12),Z3883,(R Z7567 u88 88),(R Z536 u12 12)⟩,⟨Z1404,(R Z4910 u12 12),Z1404,Z1404⟩,⟨Z2238,Z5439,Z2238,Z2238⟩,⟨Z2989,Z6178,Z2989,Z2989⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4188,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1510 29),(R Z4995 u12 12),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2382,(R Z5562 u103 103),Z2382,Z2382⟩,⟨(R Z3207 u128 128),Z6442,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1017,Z4378,Z1017,Z1017⟩,⟨Z1782,Z5139,Z1782,Z1782⟩,⟨(R u49 Z2578 49),Z5734,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3451,Z6632,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z265,Z3715,(R Z6955 u70 70),Z265⟩,⟨(R u93 Z1299 93),Z4604,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2152,(R Z5332 u103 103),Z2152,Z2152⟩,⟨Z2809,(R Z6024 u68 68),Z2809,Z2809⟩⟩,⟨⟨(R u80 Z597 80),(R Z4071 u12 12),(R Z7637 u88 88),(R u80 Z597 80)⟩,⟨(R u60 Z1426 60),(R Z4930 u12 12),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2277,Z5469,Z2277,Z2277⟩,⟨Z3025,Z6222,Z3025,Z3025⟩⟩,⟨⟨Z930,Z4248,Z930,Z930⟩,⟨(R u29 Z1565 29),(R Z5014 u12 12),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2468 80),Z5604,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u64 Z3268 64),(R Z6480 u88 88),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z1091,Z4405,Z1091,Z1091⟩,⟨Z1822,Z5173,Z1822,Z1822⟩,⟨(R u113 Z2617 113),Z5781,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3496,Z6666,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,Z6680,(R u1 Z5 1)⟩,⟨Z1107,Z4416,Z1107,Z1107⟩,⟨Z1833,Z5185,Z1833,Z1833⟩,⟨Z2651,(R Z5794 u103 103),Z2651,Z2651⟩⟩,⟨⟨Z314,Z3724,(R Z6982 u70 70),Z314⟩,⟨Z1321,Z4620,Z1321,Z1321⟩,⟨Z2161,Z5338,Z2161,Z2161⟩,⟨Z2822,(R Z6038 u70 70),Z2822,Z2822⟩⟩,⟨⟨Z607,(R Z4080 u12 12),(R Z7653 u88 88),Z607⟩,⟨Z1441,(R Z4936 u12 12),Z1441,Z1441⟩,⟨(R Z2291 u124 124),Z5479,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3043,Z6251,Z3043,Z3043⟩⟩,⟨⟨Z936,Z4261,Z936,Z936⟩,⟨(R u93 Z1581 93),(R Z5020 u12 12),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2490 49),(R Z5627 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 Z3273 64),Z6494,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3569,(R Z6766 u68 68),(R u65 Z32 65)⟩,⟨Z1148,Z4472,Z1148,Z1148⟩,⟨Z1894,Z5231,Z1894,Z1894⟩,⟨(R u113 Z2708 113),Z5852,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z477,Z3793,Z7250,Z477⟩,⟨Z1353,Z4674,Z1353,Z1353⟩,⟨Z2185,Z5381,Z2185,Z2185⟩,⟨(R u64 Z2851 64),(R Z6086 u70 70),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z722 u70 70),(R Z4106 u12 12),Z7734,(R Z722 u70 70)⟩,⟨(R u29 Z1477 29),(R Z4961 u12 12),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),Z5511,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3061 60),Z6358,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z982,Z4310,Z982,Z982⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5040 u12 12),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),(R Z5682 u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3321,Z6544,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3618,(R (R Z6823 u68 68) u88 88),Z88⟩,⟨(R (R Z1198 u71 71) u88 88),Z4526,(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨Z1996,Z5280,Z1996,Z1996⟩,⟨Z2760,(R (R Z5960 u68 68) u71 71),Z2760,Z2760⟩⟩,⟨⟨Z507,Z3861,(R Z7505 u88 88),Z507⟩,⟨Z1383,Z4716,Z1383,Z1383⟩,⟨Z2214,Z5421,Z2214,Z2214⟩,⟨Z2942,(R Z6132 u71 71),Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4163,Z7818,(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1497 93),(R Z4982 u12 12),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2336 45),Z5541,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6412,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z999,Z4350,Z999,Z999⟩,⟨Z1753,Z5083,Z1753,Z1753⟩,⟨(R u113 Z2551 113),Z5721,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3373,Z6580,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3675,(R Z6865 u68 68),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1227 u8 8),Z4551,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u45 Z2095 45),(R Z5319 u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2784,(R Z6002 u68 68),Z2784,Z2784⟩⟩,⟨⟨Z548,(R Z4054 u12 12),Z7582,Z548⟩,⟨Z1410,(R Z4917 u12 12),Z1410,Z1410⟩,⟨Z2243,Z5455,Z2243,Z2243⟩,⟨(R Z2995 u124 124),Z6192,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z905,Z4210,Z905,Z905⟩,⟨(R u93 Z1532 93),(R Z5001 u12 12),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2393 45),Z5573,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3237,(R Z6456 u88 88),Z3237,Z3237⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z4383,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1791,Z5144,Z1791,Z1791⟩,⟨(R u49 Z2590 49),Z5741,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3458,Z6642,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3531,Z6684,(R u65 Z19 65)⟩,⟨Z1114,Z4420,Z1114,Z1114⟩,⟨(R u104 Z1845 104),Z5197,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2667,Z5809,Z2667,Z2667⟩⟩,⟨⟨(R Z323 u8 8),Z3738,(R Z6990 u70 70),(R Z323 u8 8)⟩,⟨Z1329,(R Z4632 u103 103),Z1329,Z1329⟩,⟨Z2171,Z5353,Z2171,Z2171⟩,⟨Z2835,(R Z6052 u70 70),Z2835,Z2835⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4088 u12 12),(R Z7676 u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1447,(R Z4948 u12 12),Z1447,Z1447⟩,⟨(R u45 Z2298 45),(R Z5484 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3048 u124 124),Z6258,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z957,Z4273,Z957,Z957⟩,⟨(R u93 Z1591 93),(R Z5025 u12 12),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2505 49),Z5645,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 (R u60 Z3277 60) 64),Z6508,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,(R Z6795 u68 68),(R u1 Z37 1)⟩,⟨Z1158,Z4494,Z1158,Z1158⟩,⟨Z1924,Z5247,Z1924,Z1924⟩,⟨Z2731,Z5858,Z2731,Z2731⟩⟩,⟨⟨Z489,Z3800,Z7323,Z489⟩,⟨Z1357,Z4687,Z1357,Z1357⟩,⟨Z2189,Z5398,Z2189,Z2189⟩,⟨Z2867,(R Z6094 u70 70),Z2867,Z2867⟩⟩,⟨⟨(R Z747 u16 16),(R Z4115 u12 12),Z7738,(R Z747 u16 16)⟩,⟨(R u93 Z1485 93),(R Z4966 u12 12),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),Z5522,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z6368,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨Z986,Z4315,Z986,Z986⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5045 u12 12),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2522,Z5698,Z2522,Z2522⟩,⟨Z3328,Z6552,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,(R Z6833 u68 68),(R u1 Z92 1)⟩,⟨Z1205,Z4532,Z1205,Z1205⟩,⟨Z2003,Z5293,Z2003,Z2003⟩,⟨Z2769,(R Z5968 u68 68),Z2769,Z2769⟩⟩,⟨⟨Z511,Z3874,Z7517,Z511⟩,⟨Z1391,Z4730,Z1391,Z1391⟩,⟨Z2223,Z5427,Z2223,Z2223⟩,⟨(R u60 Z2958 60),(R Z6146 u71 71),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u80 Z826 80),Z4171,Z7844,(R u80 Z826 80)⟩,⟨(R u29 Z1502 29),(R Z4986 u12 12),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2356 109),Z5545,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6426,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1003,Z4356,Z1003,Z1003⟩,⟨Z1760,Z5104,Z1760,Z1760⟩,⟨(R u113 Z2555 113),(R Z5726 u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3385,Z6588,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3682,(R Z6876 u68 68),(R (R Z167 u8 8) u12 12)⟩,⟨(R u29 Z1267 29),Z4572,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2116 109),Z5325,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2795,(R Z6010 u68 68),Z2795,Z2795⟩⟩,⟨⟨Z559,(R Z4060 u12 12),Z7598,Z559⟩,⟨Z1414,(R Z4922 u12 12),Z1414,Z1414⟩,⟨(R u60 Z2250 60),Z5459,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3003 60),Z6200,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z920,(R Z4224 u103 103),Z920,Z920⟩,⟨(R u93 Z1536 93),(R Z5005 u12 12),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2398 45),Z5583,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3259 u128 128),(R Z6467 u88 88),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u29 Z1044 29),Z4388,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1813 u103 103),Z5158,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2604 113),Z5748,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3464,Z6648,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3543,Z6696,(R u65 Z23 65)⟩,⟨Z1120,Z4450,Z1120,Z1120⟩,⟨(R u104 Z1850 104),Z5211,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2676 u124 124),(R Z5824 u103 103),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z429,Z3758,(R (R Z7095 u71 71) u88 88),Z429⟩,⟨Z1337,(R Z4648 u103 103),Z1337,Z1337⟩,⟨Z2176,Z5369,Z2176,Z2176⟩,⟨(R Z2839 u103 103),(R Z6062 u70 70),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4094 u12 12),Z7691,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1456,(R Z4953 u12 12),Z1456,Z1456⟩,⟨(R u45 Z2309 45),Z5495,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u64 (R u60 Z3053 60) 64),Z6272,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z967,Z4293,Z967,Z967⟩,⟨(R u93 Z1595 93),(R (R Z5030 u12 12) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2509 113),(R Z5655 u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u64 (R u60 Z3281 60) 64),Z6518,(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R Z6808 u68 68),(R u1 Z41 1)⟩,⟨Z1169,Z4499,Z1169,Z1169⟩,⟨(R Z1948 u40 40),Z5259,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2748,Z5871,Z2748,Z2748⟩⟩,⟨⟨Z499,Z3816,Z7343,Z499⟩,⟨Z1362,Z4702,Z1362,Z1362⟩,⟨Z2199,Z5408,Z2199,Z2199⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z6114 u71 71),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4120 u12 12),Z7751,(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1489 93),(R (R Z4971 u12 12) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),Z5530,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z6386,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨Z991,Z4328,Z991,Z991⟩,⟨Z1723,(R Z5050 u12 12),Z1723,Z1723⟩,⟨(R u49 Z2526 49),Z5711,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3339,Z6560,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3642,(R Z6843 u68 68),(R u1 Z102 1)⟩,⟨Z1214,Z4536,Z1214,Z1214⟩,⟨(R u104 Z2073 104),Z5303,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2775,(R (R Z5982 u68 68) u88 88),Z2775,Z2775⟩⟩,⟨⟨Z529,Z3880,Z7532,Z529⟩,⟨Z1400,(R Z4905 u12 12),Z1400,Z1400⟩,⟨Z2235,Z5436,Z2235,Z2235⟩,⟨Z2978,(R Z6156 u71 71),Z2978,Z2978⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4183,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1507 29),(R Z4991 u12 12),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2362 109),Z5550,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3202,Z6436,Z3202,Z3202⟩⟩,⟨⟨Z1007,Z4368,Z1007,Z1007⟩,⟨Z1765,Z5122,Z1765,Z1765⟩,⟨Z2575,(R Z5731 u103 103),Z2575,Z2575⟩,⟨Z3418,Z6595,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z256,Z3708,(R (R Z6947 u70 70) u88 88),Z256⟩,⟨(R u93 Z1287 93),Z4599,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2136,Z5329,Z2136,Z2136⟩,⟨Z2803,(R Z6018 u68 68),Z2803,Z2803⟩⟩,⟨⟨Z563,(R Z4067 u12 12),(R Z7633 u88 88),Z563⟩,⟨(R u60 Z1420 60),(R Z4926 u12 12),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2269,Z5464,Z2269,Z2269⟩,⟨Z3011,Z6216,Z3011,Z3011⟩⟩,⟨⟨Z924,Z4236,Z924,Z924⟩,⟨(R u29 Z1556 29),(R Z5010 u12 12),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2424 109),Z5601,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 (R u60 Z3265 60) 64),(R Z6474 u88 88),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨(R u93 Z1077 93),Z4402,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1818,(R Z5166 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2614 113),Z5772,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3489,Z6660,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3550,(R (R Z6734 u68 68) u71 71),(R u65 Z27 65)⟩,⟨(R (R Z1144 u70 70) u88 88),Z4462,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1858,Z5217,Z1858,Z1858⟩,⟨(R Z2680 u124 124),(R Z5831 u103 103),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z459,Z3765,(R Z7118 u71 71),Z459⟩,⟨Z1347,Z4656,Z1347,Z1347⟩,⟨Z2181,Z5375,Z2181,Z2181⟩,⟨Z2844,(R Z6076 u70 70),Z2844,Z2844⟩⟩,⟨⟨Z689,(R Z4101 u12 12),Z7701,Z689⟩,⟨(R Z1464 u124 124),(R Z4957 u12 12),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2315 109),Z5502,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z6286,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z972,Z4298,Z972,Z972⟩,⟨(R u80 Z1644 80),(R (R Z5035 u12 12) u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2513 113),Z5667,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3317,Z6528,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3595,(R (R Z6818 u68 68) u88 88),(R u65 Z69 65)⟩,⟨Z1192,Z4519,Z1192,Z1192⟩,⟨(R u104 Z1962 104),Z5263,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2752,Z5942,Z2752,Z2752⟩⟩,⟨⟨Z503,Z3840,Z7490,Z503⟩,⟨Z1370,Z4707,Z1370,Z1370⟩,⟨Z2210,Z5414,Z2210,Z2210⟩,⟨(R u113 Z2921 113),(R (R Z6123 u71 71) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4146,Z7778,(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1493 93),(R Z4975 u12 12),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2332 45),Z5536,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u60 Z3076 60),(R Z6404 u88 88),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z995,Z4336,Z995,Z995⟩,⟨Z1735,Z5062,Z1735,Z1735⟩,⟨(R u49 Z2531 49),Z5716,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3355,Z6574,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3651,(R Z6851 u68 68),(R u65 Z129 65)⟩,⟨Z1223,Z4546,Z1223,Z1223⟩,⟨(R u104 (R Z2077 u103 103) 104),Z5314,(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨Z2780,(R Z5990 u68 68),Z2780,Z2780⟩⟩,⟨⟨Z541,Z3884,(R Z7571 u88 88),Z541⟩,⟨Z1406,(R Z4912 u12 12),Z1406,Z1406⟩,⟨Z2239,Z5441,Z2239,Z2239⟩,⟨Z2990,Z6182,Z2990,Z2990⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4194,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1527 93),(R Z4996 u12 12),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),Z5566,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3208 u128 128),Z6444,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z1019,Z4379,Z1019,Z1019⟩,⟨Z1783,(R Z5140 u103 103),Z1783,Z1783⟩,⟨(R u49 Z2579 49),Z5736,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3452,Z6634,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z267,Z3716,(R Z6957 u70 70),Z267⟩,⟨Z1304,Z4607,Z1304,Z1304⟩,⟨Z2156,Z5333,Z2156,Z2156⟩,⟨Z2815,(R (R Z6030 u70 70) u71 71),Z2815,Z2815⟩⟩,⟨⟨(R u80 Z598 80),(R Z4074 u12 12),(R Z7641 u88 88),(R u80 Z598 80)⟩,⟨(R u60 Z1428 60),(R Z4931 u12 12),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2279,(R Z5473 u103 103),Z2279,Z2279⟩,⟨Z3037,Z6238,Z3037,Z3037⟩⟩,⟨⟨Z931,Z4251,Z931,Z931⟩,⟨(R u29 Z1567 29),(R Z5015 u12 12),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u104 (R u80 Z2470 80) 104),Z5606,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨(R u64 (R u60 Z3269 60) 64),(R Z6482 u88 88),(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩,⟨⟨Z1095,Z4406,Z1095,Z1095⟩,⟨Z1826,Z5174,Z1826,Z1826⟩,⟨Z2626,Z5782,Z2626,Z2626⟩,⟨Z3498,Z6668,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3506,Z6681,(R u1 Z8 1)⟩,⟨Z1108,Z4417,Z1108,Z1108⟩,⟨Z1834,Z5186,Z1834,Z1834⟩,⟨Z2660,Z5797,Z2660,Z2660⟩⟩,⟨⟨Z315,Z3733,(R Z6983 u70 70),Z315⟩,⟨Z1322,(R Z4623 u103 103),Z1322,Z1322⟩,⟨Z2162,Z5339,Z2162,Z2162⟩,⟨Z2828,(R Z6040 u70 70),Z2828,Z2828⟩⟩,⟨⟨(R u80 Z610 80),(R Z4084 u12 12),(R Z7654 u88 88),(R u80 Z610 80)⟩,⟨Z1442,(R Z4940 u12 12),Z1442,Z1442⟩,⟨(R Z2293 u124 124),Z5480,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3044,Z6252,Z3044,Z3044⟩⟩,⟨⟨Z941,Z4265,Z941,Z941⟩,⟨(R u93 Z1582 93),(R Z5022 u12 12),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2494 49),Z5633,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u64 Z3274 64),Z6496,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3570,(R Z6770 u68 68),(R u65 Z34 65)⟩,⟨Z1149,Z4476,Z1149,Z1149⟩,⟨(R u109 Z1905 109),Z5236,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),Z5853,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z478,Z3794,Z7275,Z478⟩,⟨Z1354,Z4675,Z1354,Z1354⟩,⟨Z2186,Z5385,Z2186,Z2186⟩,⟨Z2853,(R Z6088 u70 70),Z2853,Z2853⟩⟩,⟨⟨Z724,(R Z4107 u12 12),Z7735,Z724⟩,⟨(R u29 Z1479 29),(R Z4962 u12 12),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2320 109),Z5512,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 Z3062 60),Z6359,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z983,Z4312,Z983,Z983⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5041 u12 12),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),Z5688,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3323,Z6546,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,(R Z6829 u68 68),(R u1 Z89 1)⟩,⟨(R (R Z1199 u71 71) u88 88),Z4527,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R Z1998 u40 40),Z5283,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2762,(R Z5962 u68 68),Z2762,Z2762⟩⟩,⟨⟨Z508,Z3866,(R Z7506 u88 88),Z508⟩,⟨Z1384,Z4718,Z1384,Z1384⟩,⟨Z2215,Z5422,Z2215,Z2215⟩,⟨Z2946,(R Z6134 u71 71),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4164,Z7825,(R u80 (R u72 Z820 72) 80)⟩,⟨(R u93 Z1498 93),(R (R Z4983 u12 12) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2337 45),Z5542,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6414,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1000,Z4351,Z1000,Z1000⟩,⟨Z1754,Z5093,Z1754,Z1754⟩,⟨(R u113 Z2552 113),Z5723,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3375,Z6582,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3677,(R Z6866 u68 68),(R Z164 u8 8)⟩,⟨Z1254,Z4552,Z1254,Z1254⟩,⟨(R u45 Z2096 45),Z5321,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2785,(R Z6004 u68 68),Z2785,Z2785⟩⟩,⟨⟨Z550,(R Z4055 u12 12),Z7586,Z550⟩,⟨Z1411,(R Z4919 u12 12),Z1411,Z1411⟩,⟨Z2244,(R Z5456 u103 103),Z2244,Z2244⟩,⟨(R Z2996 u124 124),Z6194,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z906,Z4211,Z906,Z906⟩,⟨(R u93 Z1533 93),(R Z5002 u12 12),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2395 45),Z5577,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3254,(R Z6458 u88 88),Z3254,Z3254⟩⟩,⟨⟨(R (R Z1040 u68 68) u88 88),Z4384,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z1799,Z5146,Z1799,Z1799⟩,⟨(R u49 Z2591 49),Z5743,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3460,Z6644,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3533,Z6690,(R u65 Z20 65)⟩,⟨Z1116,Z4426,Z1116,Z1116⟩,⟨Z1846,Z5198,Z1846,Z1846⟩,⟨Z2670,Z5810,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z408 1),Z3739,(R Z7029 u70 70),(R u1 Z408 1)⟩,⟨Z1330,(R Z4635 u103 103),Z1330,Z1330⟩,⟨Z2173,Z5358,Z2173,Z2173⟩,⟨(R Z2836 u103 103),(R (R Z6054 u70 70) u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4090 u12 12) u103 103),(R Z7680 u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1450,(R Z4950 u12 12),Z1450,Z1450⟩,⟨(R u45 Z2299 45),Z5488,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3049 u124 124),Z6260,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z959,Z4274,Z959,Z959⟩,⟨(R u93 Z1592 93),(R Z5027 u12 12),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2506 113),Z5646,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 Z3278 64),Z6510,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3578,(R Z6799 u68 68),(R u1 Z38 1)⟩,⟨Z1160,Z4495,Z1160,Z1160⟩,⟨Z1943,Z5253,Z1943,Z1943⟩,⟨Z2734,Z5864,Z2734,Z2734⟩⟩,⟨⟨Z491,Z3810,(R Z7332 u88 88),Z491⟩,⟨Z1358,Z4694,Z1358,Z1358⟩,⟨Z2191,Z5401,Z2191,Z2191⟩,⟨(R u104 Z2869 104),(R Z6096 u70 70),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4116 u12 12),Z7748,(R Z748 u16 16)⟩,⟨(R u93 Z1486 93),(R Z4967 u12 12),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),Z5526,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u60 Z3066 60),Z6374,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z988,Z4316,Z988,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5046 u12 12),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),Z5700,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3333,Z6554,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3635,(R Z6839 u68 68),(R u1 Z99 1)⟩,⟨Z1206,Z4533,Z1206,Z1206⟩,⟨(R u104 (R u72 Z2069 72) 104),Z5294,(R u104 (R u72 Z2069 72) 104),(R u104 (R u72 Z2069 72) 104)⟩,⟨Z2771,(R Z5974 u68 68),Z2771,Z2771⟩⟩,⟨⟨Z512,Z3875,Z7520,Z512⟩,⟨Z1394,Z4731,Z1394,Z1394⟩,⟨Z2224,Z5430,Z2224,Z2224⟩,⟨(R u60 Z2959 60),(R Z6148 u71 71),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4172,Z7846,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1503 29),(R Z4987 u12 12),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2358 109),Z5546,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3158,Z6428,Z3158,Z3158⟩⟩,⟨⟨Z1004,Z4364,Z1004,Z1004⟩,⟨Z1761,Z5105,Z1761,Z1761⟩,⟨(R u113 Z2556 113),(R Z5727 u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3405,Z6590,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3684,(R Z6907 u70 70),(R u1 Z195 1)⟩,⟨Z1278,Z4584,Z1278,Z1278⟩,⟨(R u109 Z2121 109),Z5326,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2796,(R Z6012 u68 68),Z2796,Z2796⟩⟩,⟨⟨Z560,(R Z4062 u12 12),Z7599,Z560⟩,⟨Z1415,(R Z4923 u12 12),Z1415,Z1415⟩,⟨(R u60 Z2254 60),Z5460,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3005 60),Z6210,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z921,Z4227,Z921,Z921⟩,⟨Z1553,(R Z5006 u12 12),Z1553,Z1553⟩,⟨(R u109 Z2411 109),Z5593,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3260 u128 128),(R Z6468 u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1065,(R Z4392 u103 103),Z1065,Z1065⟩,⟨(R Z1814 u103 103),Z5160,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2605 113),Z5749,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3465,Z6654,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3545,Z6704,(R u65 Z24 65)⟩,⟨Z1139,Z4451,Z1139,Z1139⟩,⟨Z1852,Z5212,Z1852,Z1852⟩,⟨Z2677,(R Z5826 u103 103),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z434 65),Z3759,(R Z7096 u71 71),(R u65 Z434 65)⟩,⟨Z1342,Z4651,Z1342,Z1342⟩,⟨Z2177,Z5371,Z2177,Z2177⟩,⟨Z2840,(R Z6066 u70 70),Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4095 u12 12),Z7693,(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1461 u124 124),(R Z4954 u12 12),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2312 45),Z5497,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u60 Z3054 60),Z6274,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z968,Z4294,Z968,Z968⟩,⟨Z1606,(R (R Z5031 u12 12) u103 103),Z1606,Z1606⟩,⟨(R u113 Z2510 113),Z5658,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u64 (R u60 Z3282 60) 64),Z6520,(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R Z6809 u68 68),(R u1 Z42 1)⟩,⟨Z1172,Z4510,Z1172,Z1172⟩,⟨Z1949,(R Z5260 u103 103),Z1949,Z1949⟩,⟨Z2749,(R Z5875 u68 68),Z2749,Z2749⟩⟩,⟨⟨Z500,Z3818,Z7381,Z500⟩,⟨Z1363,Z4703,Z1363,Z1363⟩,⟨Z2204,Z5410,Z2204,Z2204⟩,⟨Z2893,(R Z6118 u71 71),Z2893,Z2893⟩⟩,⟨⟨(R u80 Z806 80),Z4126,Z7761,(R u80 Z806 80)⟩,⟨(R u93 Z1490 93),(R Z4972 u12 12),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,Z5531,Z2329,Z2329⟩,⟨(R u64 (R u60 Z3070 60) 64),Z6390,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨Z992,Z4332,Z992,Z992⟩,⟨Z1729,(R Z5052 u12 12),Z1729,Z1729⟩,⟨(R u49 Z2528 49),Z5712,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3351,Z6562,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3645,(R Z6845 u68 68),(R u1 Z103 1)⟩,⟨Z1216,Z4538,Z1216,Z1216⟩,⟨(R u104 (R u72 Z2074 72) 104),Z5305,(R u104 (R u72 Z2074 72) 104),(R u104 (R u72 Z2074 72) 104)⟩,⟨Z2776,(R (R Z5984 u68 68) u88 88),Z2776,Z2776⟩⟩,⟨⟨Z531,Z3881,Z7546,Z531⟩,⟨Z1401,(R Z4907 u12 12),Z1401,Z1401⟩,⟨Z2236,Z5437,Z2236,Z2236⟩,⟨Z2979,(R Z6158 u71 71),Z2979,Z2979⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4184,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1508 29),(R Z4993 u12 12),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2363 109),Z5554,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3205 u128 128),Z6438,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1008,Z4375,Z1008,Z1008⟩,⟨Z1770,Z5127,Z1770,Z1770⟩,⟨(R u49 Z2576 49),Z5732,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3422,Z6596,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z257,Z3710,(R Z6948 u70 70),Z257⟩,⟨(R u93 Z1292 93),Z4602,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2150,Z5330,Z2150,Z2150⟩,⟨Z2804,(R Z6020 u68 68),Z2804,Z2804⟩⟩,⟨⟨Z564,(R Z4068 u12 12),(R Z7634 u88 88),Z564⟩,⟨(R u60 Z1422 60),(R Z4927 u12 12),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2270,Z5466,Z2270,Z2270⟩,⟨Z3012,Z6218,Z3012,Z3012⟩⟩,⟨⟨Z926,Z4239,Z926,Z926⟩,⟨(R u29 Z1557 29),(R Z5011 u12 12),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2435,Z5602,Z2435,Z2435⟩,⟨(R u64 Z3266 64),(R Z6476 u88 88),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u93 Z1082 93),Z4403,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1820,(R Z5167 u103 103),Z1820,Z1820⟩,⟨(R u113 Z2615 113),Z5774,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3491,Z6662,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3560,(R (R Z6735 u68 68) u71 71),(R u65 Z28 65)⟩,⟨(R (R Z1145 u70 70) u88 88),Z4466,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u104 Z1861 104),Z5224,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2681,Z5843,Z2681,Z2681⟩⟩,⟨⟨Z465,Z3767,(R Z7119 u71 71),Z465⟩,⟨Z1348,Z4659,Z1348,Z1348⟩,⟨Z2182,Z5376,Z2182,Z2182⟩,⟨(R u64 Z2845 64),(R Z6078 u70 70),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4102 u12 12),Z7716,(R Z694 u16 16)⟩,⟨(R Z1465 u124 124),(R (R Z4958 u12 12) u103 103),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2316 109),Z5504,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z6288,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z979,Z4300,Z979,Z979⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5036 u12 12),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2514 113),Z5668,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3318,Z6534,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R (R Z6819 u68 68) u88 88),(R u65 Z70 65)⟩,⟨(R (R Z1195 u71 71) u88 88),Z4520,(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨(R Z1975 u70 70),Z5264,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2754,(R (R Z5954 u68 68) u70 70),Z2754,Z2754⟩⟩,⟨⟨Z504,Z3854,Z7494,Z504⟩,⟨Z1380,Z4708,Z1380,Z1380⟩,⟨Z2211,Z5417,Z2211,Z2211⟩,⟨(R u113 Z2928 113),(R (R Z6124 u71 71) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4147,Z7779,(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1494 93),(R Z4977 u12 12),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2333 45),Z5537,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3105,Z6406,Z3105,Z3105⟩⟩,⟨⟨Z996,(R Z4338 u103 103),Z996,Z996⟩,⟨Z1736,Z5068,Z1736,Z1736⟩,⟨(R u49 Z2532 49),Z5718,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3357,Z6576,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3656,(R Z6853 u68 68),(R u65 Z130 65)⟩,⟨(R Z1224 u8 8),Z4547,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u45 Z2084 45),Z5316,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2781,(R Z5992 u68 68),Z2781,Z2781⟩⟩,⟨⟨Z542,Z3885,(R Z7572 u88 88),Z542⟩,⟨Z1407,(R Z4914 u12 12),Z1407,Z1407⟩,⟨Z2240,Z5443,Z2240,Z2240⟩,⟨Z2991,Z6184,Z2991,Z2991⟩⟩,⟨⟨Z883,Z4196,Z883,Z883⟩,⟨(R u93 Z1528 93),(R Z4997 u12 12),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2384 45),Z5567,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3209,(R Z6450 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z1024,Z4380,Z1024,Z1024⟩,⟨Z1787,Z5141,Z1787,Z1787⟩,⟨(R u49 Z2587 49),Z5737,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3454,Z6636,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),Z3718,(R Z6960 u70 70),(R Z268 u8 8)⟩,⟨Z1307,Z4608,Z1307,Z1307⟩,⟨Z2157,Z5334,Z2157,Z2157⟩,⟨Z2817,(R (R Z6032 u70 70) u71 71),Z2817,Z2817⟩⟩,⟨⟨Z601,(R Z4075 u12 12),(R Z7643 u88 88),Z601⟩,⟨(R u60 Z1431 60),(R Z4932 u12 12),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2281,Z5474,Z2281,Z2281⟩,⟨Z3038,Z6244,Z3038,Z3038⟩⟩,⟨⟨Z932,Z4254,Z932,Z932⟩,⟨(R u29 Z1568 29),(R Z5016 u12 12),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2474 80),Z5607,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u64 (R u60 Z3270 60) 64),(R Z6484 u88 88),(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨Z1098,Z4407,Z1098,Z1098⟩,⟨Z1827,Z5178,Z1827,Z1827⟩,⟨Z2628,Z5785,Z2628,Z2628⟩,⟨Z3500,Z6674,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3521,Z6682,(R u1 Z9 1)⟩,⟨Z1109,Z4418,Z1109,Z1109⟩,⟨Z1838,Z5193,Z1838,Z1838⟩,⟨Z2661,Z5802,Z2661,Z2661⟩⟩,⟨⟨Z320,Z3735,(R Z6985 u70 70),Z320⟩,⟨Z1323,(R Z4627 u103 103),Z1323,Z1323⟩,⟨Z2165,Z5340,Z2165,Z2165⟩,⟨Z2831,(R Z6046 u70 70),Z2831,Z2831⟩⟩,⟨⟨(R Z615 u68 68),(R Z4086 u12 12),(R Z7667 u88 88),(R Z615 u68 68)⟩,⟨Z1444,(R Z4945 u12 12),Z1444,Z1444⟩,⟨(R Z2294 u124 124),(R Z5482 u103 103),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R Z3046 u124 124),Z6254,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z953,Z4270,Z953,Z953⟩,⟨(R u93 Z1583 93),(R Z5023 u12 12),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2497 49),Z5638,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u64 (R u60 Z3275 60) 64),Z6498,(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3572,(R Z6793 u68 68),Z35⟩,⟨Z1154,(R Z4483 u103 103),Z1154,Z1154⟩,⟨(R u109 Z1906 109),Z5242,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2719 113),Z5855,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3795,Z7285,(R Z483 u12 12)⟩,⟨Z1355,Z4676,Z1355,Z1355⟩,⟨Z2187,(R Z5392 u103 103),Z2187,Z2187⟩,⟨(R u64 Z2855 64),(R Z6090 u70 70),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z741,(R Z4108 u12 12),Z7736,Z741⟩,⟨(R u29 Z1483 29),(R Z4964 u12 12),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2321 109),Z5516,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z6362,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z984,Z4313,Z984,Z984⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5042 u12 12),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),Z5694,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3325,Z6548,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,(R Z6830 u68 68),(R u1 Z90 1)⟩,⟨Z1202,Z4530,Z1202,Z1202⟩,⟨(R Z1999 u40 40),(R Z5286 u103 103),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2764,(R Z5964 u68 68),Z2764,Z2764⟩⟩,⟨⟨Z509,Z3868,Z7515,Z509⟩,⟨Z1385,Z4719,Z1385,Z1385⟩,⟨Z2217,Z5424,Z2217,Z2217⟩,⟨(R u60 Z2947 60),(R Z6136 u71 71),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4167,Z7830,(R u80 (R u72 Z821 72) 80)⟩,⟨(R u93 Z1499 93),(R Z4984 u12 12),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2338 45),(R Z5543 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6416,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1001,Z4352,Z1001,Z1001⟩,⟨Z1755,Z5096,Z1755,Z1755⟩,⟨(R u113 Z2553 113),Z5724,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3382,Z6584,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3679,(R Z6867 u68 68),(R Z165 u12 12)⟩,⟨(R u29 Z1255 29),Z4568,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2110 109),Z5322,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2786,(R Z6006 u68 68),Z2786,Z2786⟩⟩,⟨⟨Z555,(R Z4056 u12 12),Z7588,Z555⟩,⟨Z1412,(R Z4920 u12 12),Z1412,Z1412⟩,⟨(R u60 Z2245 60),Z5457,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z2998 u124 124),Z6196,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z907,Z4212,Z907,Z907⟩,⟨(R u93 Z1534 93),(R Z5003 u12 12),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2396 45),Z5579,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3255,(R Z6460 u88 88),Z3255,Z3255⟩⟩,⟨⟨(R (R Z1041 u68 68) u88 88),Z4385,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z1811,Z5147,Z1811,Z1811⟩,⟨(R u113 Z2602 113),Z5745,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3462,Z6646,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,Z6692,(R u65 Z21 65)⟩,⟨Z1117,Z4428,Z1117,Z1117⟩,⟨Z1847,Z5203,Z1847,Z1847⟩,⟨Z2673,(R Z5818 u103 103),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z414 1),Z3741,(R Z7082 u71 71),(R u1 Z414 1)⟩,⟨Z1333,(R Z4643 u103 103),Z1333,Z1333⟩,⟨Z2174,Z5363,Z2174,Z2174⟩,⟨(R Z2837 u103 103),(R (R Z6056 u70 70) u88 88),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4091 u12 12) u103 103),Z7688,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1451,(R Z4951 u12 12),Z1451,Z1451⟩,⟨(R u45 Z2302 45),Z5489,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3050 u124 124),Z6268,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z960,Z4276,Z960,Z960⟩,⟨(R u93 Z1593 93),(R Z5028 u12 12),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2507 113),Z5652,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 Z3279 64),Z6512,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3579,(R (R Z6806 u68 68) u88 88),(R u1 Z39 1)⟩,⟨Z1165,Z4496,Z1165,Z1165⟩,⟨(R Z1945 u40 40),Z5254,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2742,Z5865,Z2742,Z2742⟩⟩,⟨⟨Z492,Z3811,(R Z7336 u88 88),Z492⟩,⟨Z1359,Z4695,Z1359,Z1359⟩,⟨Z2197,Z5402,Z2197,Z2197⟩,⟨(R u104 Z2872 104),(R Z6102 u71 71),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z750,(R Z4118 u12 12),Z7749,Z750⟩,⟨(R u93 Z1487 93),(R Z4968 u12 12),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),Z5527,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u60 Z3067 60),Z6378,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z989,Z4326,Z989,Z989⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5047 u12 12),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),Z5701,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3335,Z6556,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3639,(R Z6841 u68 68),(R u1 Z100 1)⟩,⟨Z1210,Z4534,Z1210,Z1210⟩,⟨(R u104 (R u72 Z2071 72) 104),Z5298,(R u104 (R u72 Z2071 72) 104),(R u104 (R u72 Z2071 72) 104)⟩,⟨Z2773,(R Z5978 u68 68),Z2773,Z2773⟩⟩,⟨⟨Z524,Z3878,Z7522,Z524⟩,⟨Z1395,Z4732,Z1395,Z1395⟩,⟨Z2225,Z5432,Z2225,Z2225⟩,⟨(R u60 Z2962 60),(R Z6150 u71 71),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4175,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1505 29),(R Z4989 u12 12),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2360 109),Z5547,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3169 64),Z6430,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z1005,Z4366,Z1005,Z1005⟩,⟨Z1762,Z5110,Z1762,Z1762⟩,⟨(R u113 Z2557 113),(R Z5728 u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3413,Z6592,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z3688,(R Z6908 u70 70),(R (R Z244 u70 70) u71 71)⟩,⟨(R u93 Z1281 93),Z4588,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),Z5327,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2797,(R Z6014 u68 68),Z2797,Z2797⟩⟩,⟨⟨Z561,(R Z4064 u12 12),Z7612,Z561⟩,⟨(R u60 Z1417 60),(R Z4924 u12 12),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2256 60),Z5462,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3006 60),Z6212,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z922,Z4234,Z922,Z922⟩,⟨(R u29 Z1554 29),(R Z5007 u12 12),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2420 109),Z5599,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3261 u128 128),(R Z6470 u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u93 Z1070 93),Z4395,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1815,Z5163,Z1815,Z1815⟩,⟨(R u113 Z2612 113),Z5752,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3467,Z6656,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3546,(R (R Z6717 u68 68) u70 70),(R u65 Z25 65)⟩,⟨(R (R Z1142 u70 70) u88 88),Z4452,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R u104 Z1855 104),Z5213,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2678 u124 124),(R Z5828 u103 103),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3761,(R (R Z7107 u71 71) u88 88),(R u65 Z446 65)⟩,⟨Z1344,Z4654,Z1344,Z1344⟩,⟨Z2178,Z5372,Z2178,Z2178⟩,⟨Z2841,(R Z6068 u70 70),Z2841,Z2841⟩⟩,⟨⟨Z671,(R Z4098 u12 12),Z7698,Z671⟩,⟨(R Z1462 u124 124),(R Z4955 u12 12),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2313 109),Z5499,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3055 60),Z6278,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z969,Z4295,Z969,Z969⟩,⟨(R u64 Z1624 64),(R (R Z5032 u12 12) u103 103),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2511 113),Z5659,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z6524,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3593,(R Z6811 u68 68),(R u1 Z44 1)⟩,⟨Z1174,Z4512,Z1174,Z1174⟩,⟨(R u104 Z1951 104),Z5261,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2750,(R Z5879 u70 70),Z2750,Z2750⟩⟩,⟨⟨Z501,Z3823,Z7390,Z501⟩,⟨Z1368,Z4704,Z1368,Z1368⟩,⟨Z2205,Z5411,Z2205,Z2205⟩,⟨(R u49 Z2895 49),(R Z6120 u71 71),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4133,Z7776,(R u80 (R u72 Z808 72) 80)⟩,⟨(R u93 Z1491 93),(R Z4973 u12 12),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),Z5532,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z6394,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨Z993,Z4333,Z993,Z993⟩,⟨Z1730,(R Z5053 u12 12),Z1730,Z1730⟩,⟨(R u49 Z2529 49),Z5713,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3352,Z6563,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3647,(R Z6849 u68 68),(R u1 Z104 1)⟩,⟨Z1219,Z4539,Z1219,Z1219⟩,⟨(R u104 (R u72 Z2075 72) 104),Z5306,(R u104 (R u72 Z2075 72) 104),(R u104 (R u72 Z2075 72) 104)⟩,⟨Z2777,(R Z5986 u68 68),Z2777,Z2777⟩⟩,⟨⟨(R Z533 u12 12),Z3882,Z7559,(R Z533 u12 12)⟩,⟨Z1403,(R Z4909 u12 12),Z1403,Z1403⟩,⟨Z2237,Z5438,Z2237,Z2237⟩,⟨Z2982,(R Z6162 u71 71),Z2982,Z2982⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4187,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1509 29),(R (R Z4994 u12 12) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2365 109),(R Z5560 u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3206 u128 128),Z6440,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1009,Z4377,Z1009,Z1009⟩,⟨Z1772,Z5133,Z1772,Z1772⟩,⟨(R u49 Z2577 49),Z5733,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3427,Z6630,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z264,Z3713,(R Z6953 u70 70),Z264⟩,⟨(R u93 Z1293 93),Z4603,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2151,Z5331,Z2151,Z2151⟩,⟨Z2807,(R Z6022 u68 68),Z2807,Z2807⟩⟩,⟨⟨(R u80 Z592 80),(R Z4070 u12 12),(R Z7636 u88 88),(R u80 Z592 80)⟩,⟨Z1424,(R Z4928 u12 12),Z1424,Z1424⟩,⟨Z2272,Z5467,Z2272,Z2272⟩,⟨Z3018,Z6220,Z3018,Z3018⟩⟩,⟨⟨Z927,Z4247,Z927,Z927⟩,⟨(R u29 Z1564 29),(R Z5012 u12 12),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2457 u16 16) u40 40),Z5603,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R u64 Z3267 64),(R Z6478 u88 88),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u93 Z1083 93),Z4404,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1821,(R Z5168 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2616 113),Z5779,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3495,Z6664,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3564,(R (R (R Z6736 u68 68) u71 71) u88 88),(R u65 Z30 65)⟩,⟨(R Z1146 u70 70),Z4467,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R Z1868 u68 68),Z5225,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u49 Z2682 49),Z5845,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z466,Z3773,(R Z7165 u71 71),Z466⟩,⟨Z1349,Z4668,Z1349,Z1349⟩,⟨Z2183,Z5378,Z2183,Z2183⟩,⟨Z2847,(R Z6080 u70 70),Z2847,Z2847⟩⟩,⟨⟨(R Z695 u16 16),(R Z4103 u12 12),Z7725,(R Z695 u16 16)⟩,⟨(R u29 Z1473 29),(R Z4959 u12 12),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2317 109),Z5505,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6350,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z980,Z4306,Z980,Z980⟩,⟨Z1659,(R Z5037 u12 12),Z1659,Z1659⟩,⟨(R u113 Z2515 113),Z5671,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3319,Z6536,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,(R (R Z6820 u68 68) u88 88),(R u65 Z71 65)⟩,⟨(R Z1196 u88 88),(R Z4523 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1990,Z5266,Z1990,Z1990⟩,⟨Z2756,(R (R Z5956 u68 68) u70 70),Z2756,Z2756⟩⟩,⟨⟨Z505,Z3856,Z7495,Z505⟩,⟨Z1381,Z4714,Z1381,Z1381⟩,⟨Z2212,Z5418,Z2212,Z2212⟩,⟨(R u113 Z2933 113),(R Z6126 u71 71),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4156,Z7782,(R u80 (R u72 Z814 72) 80)⟩,⟨(R u93 Z1495 93),(R Z4978 u12 12),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),Z5538,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6408,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z997,(R Z4340 u103 103),Z997,Z997⟩,⟨Z1737,Z5069,Z1737,Z1737⟩,⟨(R u113 Z2549 113),Z5719,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3359,Z6578,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3661,(R Z6863 u68 68),(R (R Z139 u68 68) u71 71)⟩,⟨(R Z1225 u8 8),Z4548,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u45 Z2089 45),Z5317,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2782,(R Z5994 u68 68),Z2782,Z2782⟩⟩,⟨⟨Z546,(R Z4050 u12 12),(R Z7576 u88 88),Z546⟩,⟨Z1408,(R Z4915 u12 12),Z1408,Z1408⟩,⟨Z2241,Z5445,Z2241,Z2241⟩,⟨(R Z2993 u124 124),(R Z6186 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z894,Z4197,Z894,Z894⟩,⟨(R u93 Z1530 93),(R Z4998 u12 12),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2385 45),Z5568,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3211,(R Z6452 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z1030,Z4381,Z1030,Z1030⟩,⟨Z1788,Z5142,Z1788,Z1788⟩,⟨(R u49 Z2588 49),Z5738,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3455,Z6638,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),Z3719,(R (R Z6976 u70 70) u88 88),(R Z269 u8 8)⟩,⟨Z1315,Z4616,Z1315,Z1315⟩,⟨Z2159,Z5335,Z2159,Z2159⟩,⟨Z2818,(R Z6034 u70 70),Z2818,Z2818⟩⟩,⟨⟨(R u80 Z603 80),(R Z4078 u12 12),(R Z7645 u88 88),(R u80 Z603 80)⟩,⟨(R Z1434 u12 12),(R Z4933 u12 12),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2283,Z5476,Z2283,Z2283⟩,⟨Z3041,(R Z6246 u88 88),Z3041,Z3041⟩⟩,⟨⟨Z933,Z4258,Z933,Z933⟩,⟨(R u29 Z1569 29),(R Z5017 u12 12),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u104 (R u80 Z2476 80) 104),Z5610,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨(R u64 (R u60 Z3271 60) 64),(R Z6486 u88 88),(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨Z1099,Z4408,Z1099,Z1099⟩,⟨Z1828,Z5179,Z1828,Z1828⟩,⟨(R u60 Z2646 60),(R Z5791 u103 103),(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z3501,Z6676,Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32766 ok32766)
