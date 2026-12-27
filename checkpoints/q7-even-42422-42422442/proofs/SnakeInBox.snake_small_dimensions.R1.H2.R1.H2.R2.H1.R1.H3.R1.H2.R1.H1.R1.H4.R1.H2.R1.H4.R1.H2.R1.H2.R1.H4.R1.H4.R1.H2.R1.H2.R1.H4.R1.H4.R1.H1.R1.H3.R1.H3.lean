import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s27272 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008885487811190800) (lf 134156257230936) (lf 57349)) (node (lf 127005338427527) (lf 9298275985030361579536) (lf 127005338427527) (lf 127005338427527)) (node (lf 12249052438445024641036) (lf 9371810780636921724982) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68727597867093) (lf 1062930885046861832) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 22541129293831) (lf 1144008871808360492) (lf 22541129293831) (lf 22541129293831)) (node (lf 532497) (lf 1008893184392364062) (lf 532497) (lf 532497)) (node (lf 1098999269653364932) (lf 698134917183275016) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905775456441) (lf 9076689873965052117004) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1140973581) (lf 1135019269370642508) (lf 1140973581) (lf 1140973581)) (node (lf 12416639157) (lf 918839882200645672) (lf 12416639157) (lf 12416639157)) (node (lf 8389369941) (lf 137998642118676) (lf 8389369941) (lf 8389369941)) (node (lf 3195149) (lf 1062957274265845782) (lf 3195149) (lf 3195149))) (node (node (lf 253979) (lf 6420241635954756255760) (lf 253979) (lf 253979)) (node (lf 581699) (lf 7084360467899201519662) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 138002669535300) (lf 16443613413) (lf 16443613413)) (node (lf 3408215) (lf 936856486981173304) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1335435) (lf 878307490923020316) (lf 1335435) (lf 1335435)) (node (lf 3154468875) (lf 7379472334386467536924) (lf 3154468875) (lf 3154468875)) (node (lf 14027415751) (lf 9150503900445091135552) (lf 14027415751) (lf 14027415751)) (node (lf 136905641205973) (lf 828737104132898824) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1006739467) (lf 918833285130903604) (lf 1006739467) (lf 1006739467)) (node (lf 101716973625493) (lf 7379562407478526738462) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164807) (lf 127553751810056) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664527037) (lf 936857583674245134) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12013707411) (lf 1135024766928781398) (lf 12013707411) (lf 12013707411)) (node (lf 1564843) (lf 1135023662652096552) (lf 1564843) (lf 1564843)) (node (lf 6510338135) (lf 747687708499165220) (lf 6510338135) (lf 6510338135)) (node (lf 3359007) (lf 7231952429390097743908) (lf 3359007) (lf 3359007))) (node (node (lf 1302559) (lf 7895990169053459496976) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167502018) (lf 9298023799943902789678) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 127556637646918) (lf 16040911015) (lf 16040911015)) (node (lf 3514795) (lf 130857722904632) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 963857187447791646) (lf 10000343173) (lf 10000343173)) (node (lf 1062952877763625100) (lf 7084369465202851627036) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1071978770662473870) (lf 9372062987713613070400) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 113039213253971786519593046) (lf 129756331835400) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 95118293049483) (lf 1135007169977540662) (lf 95118293049483) (lf 95118293049483)) (node (lf 93694038668630720082395158) (lf 9371909846634584522782) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287332425) (lf 891797947766325260) (lf 53332287332425) (lf 53332287332425)) (node (lf 8523849793) (lf 1062939681945321492) (lf 8523849793) (lf 8523849793))) (node (node (lf 12147925125) (lf 1144052852273938499) (lf 12147925125) (lf 12147925125)) (node (lf 4094009373) (lf 7527082324569524437036) (lf 4094009373) (lf 4094009373)) (node (lf 15101321425) (lf 1130504672680280102) (lf 15101321425) (lf 15101321425)) (node (lf 3424565) (lf 127557308809252) (lf 3424565) (lf 3424565))) (node (node (lf 1581201) (lf 7896026197850478526480) (lf 1581201) (lf 1581201)) (node (lf 8486466154191170060422) (lf 9371954891426951331886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943787) (lf 16846225496) (lf 16040943787) (lf 16040943787)) (node (lf 3506557) (lf 1098986069003272260) (lf 3506557) (lf 3506557)))) (node (node (node (lf 4764852231) (lf 109964249595944) (lf 4764852231) (lf 4764852231)) (node (lf 385069) (lf 7896161312436369653788) (lf 385069) (lf 385069)) (node (lf 14430134419) (lf 9371954907919625748556) (lf 14430134419) (lf 14430134419)) (node (lf 135805189939383) (lf 9076473701182937939980) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 81604190059559036492267526) (lf 1116999922857476160) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 9076653869361651826838) (lf 1135002771930857512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827027) (lf 891797947900542990) (lf 1827027) (lf 1827027)) (node (lf 3195139) (lf 129757942546452) (lf 3195139) (lf 3195139))) (node (node (lf 14429642887) (lf 7526983229984559317008) (lf 14429642887) (lf 14429642887)) (node (lf 4228243487) (lf 8265042159511796252716) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 1130511270958104632) (lf 1990887) (lf 1990887)) (node (lf 3342661) (lf 9002839861568947552294) (lf 3342661) (lf 3342661))) (node (node (lf 88255274414891845003001860) (lf 9298059812248247402512) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1044949476249747652) (lf 9298059832039456702516) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943791) (lf 135255769178230) (lf 16040943791) (lf 16040943791)) (node (lf 783705504496336912) (lf 1108013064970485830) (lf 783705504496336912) (lf 783705504496336912))))) (node (node (node (node (lf 155659) (lf 1134996725959720976) (lf 134156258181236) (lf 155659)) (node (lf 1035927981061849222) (lf 8264852999531353325596) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713566560397) (lf 9150548930943806783542) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727329169461) (lf 7305649318299359805448) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9740205138888510980100) (lf 900815593925050414) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16308936883) (lf 9150359766565317345310) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653250196) (lf 738675560167014408) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905708437688) (lf 129751768039436) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 114908697059469) (lf 963886874261880899) (lf 114908697059469) (lf 114908697059469)) (node (lf 12953526453) (lf 1116998268757737512) (lf 12953526453) (lf 12953526453)) (node (lf 8389369885) (lf 130852286791700) (lf 8389369885) (lf 8389369885)) (node (lf 3195157) (lf 1098992668354969622) (lf 3195157) (lf 3195157))) (node (node (lf 1269899) (lf 7379472327789397770256) (lf 1269899) (lf 1269899)) (node (lf 1630403) (lf 9297969756748374245422) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 138001863344196) (lf 16443547813) (lf 16443547813)) (node (lf 3211609) (lf 1071964475802288184) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1089541) (lf 1008892084880957468) (lf 1089541) (lf 1089541)) (node (lf 15772000427) (lf 7084333436405832597532) (lf 15772000427) (lf 15772000427)) (node (lf 16040730823) (lf 8265096213702441074752) (lf 16040730823) (lf 16040730823)) (node (lf 139104664461493) (lf 7305793433487435923464) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7453250302387237781643) (lf 1144013269854871604) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6936804533563976614036) (lf 9298023791147809767454) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 130852286693384) (lf 135804116066455) (lf 135804116066455)) (node (lf 1139548160517701820) (lf 127557308629006) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1220629) (lf 1135030262339436640) (lf 1220629) (lf 1220629)) (node (lf 1466523) (lf 1117015860944044072) (lf 1466523) (lf 1466523)) (node (lf 8523603999) (lf 1130512369127571492) (lf 8523603999) (lf 8523603999)) (node (lf 3522847) (lf 1062950678135504932) (lf 3522847) (lf 3522847))) (node (node (lf 10671546511) (lf 9371729694952907980816) (lf 10671546511) (lf 10671546511)) (node (lf 8412670172895966150788) (lf 9371846805035894243374) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835915977) (lf 130855172530246) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195253) (lf 891820484265033796) (lf 3195253) (lf 3195253)))) (node (node (node (lf 11074117765) (lf 1134993975838007326) (lf 11074117765) (lf 11074117765)) (node (lf 131403384971431) (lf 7527136358968959959068) (lf 131403384971431) (lf 131403384971431)) (node (lf 15101206729) (lf 9150539933640156676168) (lf 15101206729) (lf 15101206729)) (node (lf 136905775538359) (lf 130851011231752) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 112711552868493) (lf 900827140743299136) (lf 112711552868493) (lf 112711552868493)) (node (lf 101717107859607) (lf 9372080983420424912926) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900407449987498068) (lf 76974069055500) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1040449) (lf 828743701202665492) (lf 1040449) (lf 1040449))) (node (node (lf 1237015) (lf 6641530507245635469328) (lf 1237015) (lf 1237015)) (node (lf 16980123837) (lf 9371756731943835041836) (lf 16980123837) (lf 16980123837)) (node (lf 942181) (lf 1130512369261789222) (lf 942181) (lf 942181)) (node (lf 3178809) (lf 1107999868549251108) (lf 3178809) (lf 3178809))) (node (node (lf 1008911880251736208) (lf 7379562399781945344016) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 48933166964745) (lf 7379517383576880857140) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307900154029) (lf 138005219033176) (lf 130307900154029) (lf 130307900154029)) (node (lf 3408255) (lf 1099008064604766276) (lf 3408255) (lf 3408255)))) (node (node (node (lf 9597689991) (lf 123156241842216) (lf 9597689991) (lf 9597689991)) (node (lf 4362461201) (lf 9150548916650155622428) (lf 4362461201) (lf 4362461201)) (node (lf 48933972254741) (lf 9150548947436481200212) (lf 48933972254741) (lf 48933972254741)) (node (lf 9372058511608756486326) (lf 7231871351402665394188) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 9731956871) (lf 1144019869408149568) (lf 9731956871) (lf 9731956871)) (node (lf 66524279136309) (lf 1008905279020367912) (lf 66524279136309) (lf 66524279136309)) (node (lf 1728715) (lf 127553751859214) (lf 1728715) (lf 1728715)) (node (lf 3293443) (lf 1062939682079539222) (lf 3293443) (lf 3293443))) (node (node (lf 1237141) (lf 9371657637358869921808) (lf 1237141) (lf 1237141)) (node (lf 17114341567) (lf 9371864818334892130348) (lf 17114341567) (lf 17114341567)) (node (lf 1925315) (lf 101165472350264) (lf 1925315) (lf 1925315)) (node (lf 3260743) (lf 9002893904764476096550) (lf 3260743) (lf 3260743))) (node (node (lf 1026915284114751620) (lf 9298077826646756917264) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044949476249731208) (lf 9371900851529957670964) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 17114718383) (lf 6789032397843495747592) (lf 17114718383) (lf 17114718383)) (node (lf 864780748316999696) (lf 15570960472) (lf 864780748316999696) (lf 864780748316999696))))) (node (node (node (node (lf 1204357) (lf 1143993478645571600) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 819740897712603164) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793800333) (lf 7822320312737077985344) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104933028083) (lf 1062939681140015112) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9740205152083120300036) (lf 963865983540813870) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1482805) (lf 7084333437505344225310) (lf 1482805) (lf 1482805)) (node (lf 65426915254295) (lf 882790748243132424) (lf 65426915254295) (lf 65426915254295)) (node (lf 1040507) (lf 1108015260101427212) (lf 1040507) (lf 1040507))) (node (node (lf 9731940489) (lf 1135023662652096579) (lf 9731940489) (lf 9731940489)) (node (lf 516157) (lf 1008916274136809512) (lf 516157) (lf 516157)) (node (lf 15101304989) (lf 828747553654112278) (lf 15101304989) (lf 15101304989)) (node (lf 3277079) (lf 130857722626070) (lf 3277079) (lf 3277079))) (node (node (lf 10478164998020038606868) (lf 8264916043329066860560) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 46734412161093) (lf 9150404811357684154414) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798631) (lf 138004548583492) (lf 7986798631) (lf 7986798631)) (node (lf 3359067) (lf 1062958376059191352) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630585349) (lf 1135014318951071772) (lf 4630585349) (lf 4630585349)) (node (lf 3020201997) (lf 9150368772665060474908) (lf 3020201997) (lf 3020201997)) (node (lf 13624729743) (lf 8265105220901695832128) (lf 13624729743) (lf 13624729743)) (node (lf 9298276040563618382004) (lf 1071964472581062664) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 24740957921293) (lf 900819991971561526) (lf 24740957921293) (lf 24740957921293)) (node (lf 9002857884217955877012) (lf 9150503881753393463326) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108003719927611542) (lf 698136016963354636) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1148555360443678942) (lf 130857722560526) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 46732801187861) (lf 1144037459110920259) (lf 46732801187861) (lf 46732801187861)) (node (lf 2056347) (lf 1144050653250650152) (lf 2056347) (lf 2056347)) (node (lf 1827031) (lf 90170356072484) (lf 1827031) (lf 1827031)) (node (lf 3309861) (lf 882795692824231972) (lf 3309861) (lf 3309861))) (node (node (lf 12953313437) (lf 7822230214356251344912) (lf 12953313437) (lf 12953313437)) (node (lf 98531217821732469624815622) (lf 9150539919346505515054) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108541542600) (lf 16846028888) (lf 128108541542600) (lf 128108541542600)) (node (lf 3309943) (lf 9076689904751377694788) (lf 3309943) (lf 3309943)))) (node (node (node (lf 13221798021) (lf 107213926793256) (lf 13221798021) (lf 13221798021)) (node (lf 855780147877691534) (lf 9298023790048298139676) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724066449) (lf 9298167929425630068808) (lf 114912724066449) (lf 114912724066449)) (node (lf 136905775440087) (lf 1099008060578234376) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 6346382602072256233604) (lf 954868679756505152) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 135801968418967) (lf 1008900880973791272) (lf 135801968418967) (lf 135801968418967)) (node (lf 761931) (lf 129752775098380) (lf 761931) (lf 761931)) (node (lf 1024097) (lf 1044942875622146068) (lf 1024097) (lf 1024097))) (node (node (lf 47832447049751) (lf 7526974222785304559632) (lf 47832447049751) (lf 47832447049751)) (node (lf 12684992669) (lf 7822284272944942678060) (lf 12684992669) (lf 12684992669)) (node (lf 843811) (lf 127554490163238) (lf 843811) (lf 843811)) (node (lf 3391803) (lf 130857722740772) (lf 3391803) (lf 3391803))) (node (node (lf 1368227) (lf 8265006115321614434320) (lf 1368227) (lf 1368227)) (node (lf 110514274869385) (lf 7822284277342989189172) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127393965) (lf 16846274792) (lf 139104127393965) (lf 139104127393965)) (node (lf 878287698908119056) (lf 129756332343366) (lf 878287698908119056) (lf 878287698908119056)))) (node (node (node (lf 10134610055) (lf 139648916504616) (lf 10134610055) (lf 10134610055)) (node (lf 3020234769) (lf 9298275991627431346204) (lf 3020234769) (lf 3020234769)) (node (lf 102762089264516544363790356) (lf 9372081013107238862932) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8121147481) (lf 1044936278015410188) (lf 8121147481) (lf 8121147481))) (node (node (lf 11745222795) (lf 1135017070347386952) (lf 11745222795) (lf 11745222795)) (node (lf 35737953542185) (lf 900819985864507432) (lf 35737953542185) (lf 35737953542185)) (node (lf 1663131) (lf 138004682358798) (lf 1663131) (lf 1663131)) (node (lf 3514795) (lf 828744800714293270) (lf 3514795) (lf 3514795))) (node (node (lf 1515671) (lf 864770297587630096) (lf 1515671) (lf 1515671)) (node (lf 17114325167) (lf 9371909854331165917228) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 129754721378360) (lf 1876069) (lf 1876069)) (node (lf 3457357) (lf 129756332081190) (lf 3457357) (lf 3457357))) (node (node (lf 30239724199943) (lf 9371900831738748370960) (lf 30239724199943) (lf 30239724199943)) (node (lf 13758980235) (lf 9372062981116543303732) (lf 13758980235) (lf 13758980235)) (node (lf 16443662547) (lf 1062926487000285192) (lf 16443662547) (lf 16443662547)) (node (lf 900827137522073616) (lf 15839592656) (lf 900827137522073616) (lf 900827137522073616))))) (node (node (node (node (lf 1204359) (lf 819744752848519196) (lf 1204359) (lf 1204359)) (node (lf 3825541157) (lf 1116978477548240924) (lf 3825541157) (lf 3825541157)) (node (lf 8707800064226900869260) (lf 9298059838636526469184) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104664576181) (lf 1062940780651659272) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13490004101) (lf 1144009971319988270) (lf 13490004101) (lf 13490004101)) (node (lf 64325255864341) (lf 9297969747952281223198) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151174) (lf 114359612276744) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056427) (lf 936856484162600974) (lf 2056427) (lf 2056427))) (node (node (lf 936828446616682632) (lf 1008923970718318659) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1548459) (lf 1008918473160097832) (lf 1548459) (lf 1548459)) (node (lf 16980353229) (lf 127553751924758) (lf 16980353229) (lf 16980353229)) (node (lf 3440925) (lf 936839992964333604) (lf 3440925) (lf 3440925))) (node (node (lf 12684861581) (lf 6715398548333900709904) (lf 12684861581) (lf 12684861581)) (node (lf 117111747322053) (lf 7822284274044454305838) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257863) (lf 114362498113606) (lf 15638257863) (lf 15638257863)) (node (lf 3318163) (lf 127555697573944) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 864780749256523806) (lf 2483200005) (lf 2483200005)) (node (lf 1062952877763674276) (lf 7527082315773431414812) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 999913480043151502) (lf 9150593972437638709312) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2023543) (lf 1062958372837965832) (lf 2023543) (lf 2023543))) (node (node (lf 42334217805837) (lf 954863187500105782) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339772698647) (lf 9298113863140357341214) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882133) (lf 747682759690207244) (lf 66526426882133) (lf 66526426882133)) (node (lf 9408965512754617893054) (lf 1044917586854330388) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14295408787) (lf 1144050655733727352) (lf 14295408787) (lf 14295408787)) (node (lf 8389140541) (lf 8264925065921484406828) (lf 8389140541) (lf 8389140541)) (node (lf 1826975) (lf 130852890828836) (lf 1826975) (lf 1826975)) (node (lf 3227943) (lf 936857585150640164) (lf 3227943) (lf 3227943))) (node (node (lf 12953313425) (lf 7084369458605781860368) (lf 12953313425) (lf 12953313425)) (node (lf 127008023060679) (lf 9150548926545760272430) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040960235) (lf 16846258384) (lf 16040960235) (lf 16040960235)) (node (lf 3219847) (lf 1098992671441977412) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 100066497314856) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664227982) (lf 7822338307344378200092) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430150867) (lf 9372081006510169096264) (lf 14430150867) (lf 14430150867)) (node (lf 140204310421687) (lf 7231799293808627335180) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7527046286980775231620) (lf 1008911880586788928) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7010591510958326464662) (lf 864786790262095912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810643) (lf 698140415144149006) (lf 1810643) (lf 1810643)) (node (lf 991297) (lf 1098992668220751892) (lf 991297) (lf 991297))) (node (node (lf 12282159251) (lf 9371648630159615164432) (lf 12282159251) (lf 12282159251)) (node (lf 4362592287) (lf 9298023798844391161900) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 138004682555430) (lf 1990885) (lf 1990885)) (node (lf 3178821) (lf 936849888703348774) (lf 3178821) (lf 3178821))) (node (node (lf 29140078370853) (lf 7822320286348798918672) (lf 29140078370853) (lf 29140078370853)) (node (lf 128107132035269) (lf 9371810779537410097204) (lf 128107132035269) (lf 128107132035269)) (node (lf 1135037413930401964) (lf 138005219967094) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 774708755769425936) (lf 1098987168514900038) (lf 774708755769425936) (lf 774708755769425936)))) (node (node (node (lf 13355901063) (lf 1008900880973979692) (lf 13355901063) (lf 13355901063)) (node (lf 368657) (lf 819741997224230942) (lf 368657) (lf 368657)) (node (lf 117112149942421) (lf 9298276029010826690656) (lf 117112149942421) (lf 117112149942421)) (node (lf 66528305946681) (lf 1044942875085275148) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 11745353871) (lf 1008918473160097859) (lf 11745353871) (lf 11745353871)) (node (lf 11511308769138242404404) (lf 1116992771199516712) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 6510321741) (lf 882790749048438804) (lf 6510321741) (lf 6510321741)) (node (lf 3227913) (lf 7305793441184017317910) (lf 3227913) (lf 3227913))) (node (node (lf 12416360585) (lf 1008885487810969616) (lf 12416360585) (lf 12416360585)) (node (lf 12953575609) (lf 9298276000423524368428) (lf 12953575609) (lf 12953575609)) (node (lf 15906709733) (lf 1130538758749208632) (lf 15906709733) (lf 15906709733)) (node (lf 3424597) (lf 130857722757158) (lf 3424597) (lf 3424597))) (node (node (lf 88859811120682653817520134) (lf 9371909838938003128336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1495245658989871172) (lf 7822284278442500816950) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 16309182643) (lf 936826796945555464) (lf 16309182643) (lf 16309182643)) (node (lf 954870333050617872) (lf 15839592536) (lf 954870333050617872) (lf 954870333050617872)))))) (node (node (node (node (node (lf 155653) (lf 1008913528579162128) (lf 135255768875096) (lf 155653)) (node (lf 819750800901554310) (lf 9372062961325334003728) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1495245658989821964) (lf 8265042165009354391606) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 68727597867061) (lf 675614716802023432) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 40133315338245) (lf 864786796906020910) (lf 40133315338245) (lf 40133315338245)) (node (lf 3691421747) (lf 1116979577059868702) (lf 3691421747) (lf 3691421747)) (node (lf 990909030104334484) (lf 698136016694919176) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905641238713) (lf 114358605250572) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1140973577) (lf 1144026466477916236) (lf 1140973577) (lf 1140973577)) (node (lf 136901614297269) (lf 954868679756480552) (lf 136901614297269) (lf 136901614297269)) (node (lf 6241820701) (lf 127553751908372) (lf 6241820701) (lf 6241820701)) (node (lf 3162383) (lf 9076680872263355498518) (lf 3162383) (lf 3162383))) (node (node (lf 1286299) (lf 6641602564839673528336) (lf 1286299) (lf 1286299)) (node (lf 614467) (lf 7822230230848925761582) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 107758045659163) (lf 15906676933) (lf 15906676933)) (node (lf 3424599) (lf 882806687940509752) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597579) (lf 918820090991370268) (lf 1597579) (lf 1597579)) (node (lf 7181033515) (lf 8264916049926136627228) (lf 7181033515) (lf 7181033515)) (node (lf 16040730827) (lf 9298077853035035983936) (lf 16040730827) (lf 16040730827)) (node (lf 136905641205941) (lf 1044936277746974728) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9597722763) (lf 1008905279020490804) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025317) (lf 7822284265248361283614) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211661586583) (lf 138004279656456) (lf 118211661586583) (lf 118211661586583)) (node (lf 1139548161054703836) (lf 891790797451083790) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14161191059) (lf 1144031961552699459) (lf 14161191059) (lf 14161191059)) (node (lf 1564827) (lf 1144030862041055272) (lf 1564827) (lf 1564827)) (node (lf 8523620447) (lf 828752501791981604) (lf 8523620447) (lf 8523620447)) (node (lf 3408159) (lf 936849888569131044) (lf 3408159) (lf 3408159))) (node (node (lf 10551816850382935736334) (lf 8264925050528321617936) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 7822338331541218279556) (lf 9371810776238875213870) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781959) (lf 138004280164422) (lf 16577781959) (lf 16577781959)) (node (lf 3309923) (lf 1099008063799459896) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11074084997) (lf 1008893184392585246) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 7822239228152575868956) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 9372081002112122585152) (lf 14027432137) (lf 14027432137)) (node (lf 113038991888536552793096246) (lf 1107999866670202888) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 112711552835723) (lf 1135014320695902262) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104730989123407855654) (lf 9371954882630858309662) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769429) (lf 1130512367516958732) (lf 66526963769429) (lf 66526963769429)) (node (lf 1040505) (lf 7231871355800711905300) (lf 1040505) (lf 1040505))) (node (node (lf 14295408773) (lf 1144052856904466556) (lf 14295408773) (lf 14295408773)) (node (lf 8389107741) (lf 7822230229749414133804) (lf 8389107741) (lf 8389107741)) (node (lf 15101305041) (lf 882796796832153638) (lf 15101305041) (lf 15101305041)) (node (lf 3522869) (lf 129756332064804) (lf 3522869) (lf 3522869))) (node (node (lf 1843345) (lf 9150404794865009737744) (lf 1843345) (lf 1843345)) (node (lf 1646665) (lf 9298276001523035996206) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234301610) (lf 15838961752) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539325) (lf 1107993268392230980) (lf 3539325) (lf 3539325)))) (node (node (node (lf 2617434119) (lf 116559171977256) (lf 2617434119) (lf 2617434119)) (node (lf 4362461225) (lf 9150539909450900865052) (lf 4362461225) (lf 4362461225)) (node (lf 8929188018558074372242) (lf 9298276018015710412876) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9372063017957968363734) (lf 7231862344203410636812) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 9961376916589078724614) (lf 1135012670153392192) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1515577) (lf 1144009971319816232) (lf 1515577) (lf 1515577)) (node (lf 1827019) (lf 1130512367651176462) (lf 1827019) (lf 1827019)) (node (lf 3219847) (lf 1108015260638298132) (lf 3219847) (lf 3219847))) (node (node (lf 14429905047) (lf 7822131135164449013776) (lf 14429905047) (lf 14429905047)) (node (lf 8523341855) (lf 7822338316140471222316) (lf 8523341855) (lf 8523341855)) (node (lf 1892547) (lf 891813891691561016) (lf 1892547) (lf 1892547)) (node (lf 3162439) (lf 882796792335859750) (lf 3162439) (lf 3162439))) (node (node (lf 99517413499013) (lf 9371846788543219826704) (lf 99517413499013) (lf 99517413499013)) (node (lf 936859236700815496) (lf 9371846808334429126708) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17114718439) (lf 138005219999862) (lf 17114718439) (lf 17114718439)) (node (lf 878297594512916496) (lf 130857723019334) (lf 878297594512916496) (lf 878297594512916496))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1134986279256612880) (lf 135255769809014) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 9150296715071022415900) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306155323589) (lf 9371954895824997842998) (lf 130306155323589) (lf 130306155323589)) (node (lf 112434676557187077582258228) (lf 936838891573641224) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 79791760605864921497911300) (lf 900815587818102830) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12282388627) (lf 9297933719155262193694) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 747682759421771784) (lf 1761367) (lf 1761367)) (node (lf 136905708339384) (lf 1107962482066653196) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 9731956873) (lf 963886881576763476) (lf 9731956873) (lf 9731956873)) (node (lf 136902151184565) (lf 1135012667535654952) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101305045) (lf 1130537656821645332) (lf 15101305045) (lf 15101305045)) (node (lf 3277077) (lf 127553415872534) (lf 3277077) (lf 3277077))) (node (node (lf 1286173) (lf 7527046280379342618640) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 9371756733043346669614) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 127556503429188) (lf 15369543845) (lf 15369543845)) (node (lf 3277145) (lf 936857586492817464) (lf 3277145) (lf 3277145)))) (node (node (node (lf 872488965) (lf 1116978477548462108) (lf 872488965) (lf 872488965)) (node (lf 11745452171) (lf 7822203199355556839452) (lf 11745452171) (lf 11745452171)) (node (lf 14027382927) (lf 9150539929242110165056) (lf 14027382927) (lf 14027382927)) (node (lf 139104664330421) (lf 936856483759947784) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1155085) (lf 864791194952532022) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424759972) (lf 9371810767442782191646) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951430) (lf 138004682309640) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9335178535360133824700) (lf 127552879001614) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 29139004465171) (lf 1135030259721961539) (lf 29139004465171) (lf 29139004465171)) (node (lf 2056371) (lf 1135030259721961512) (lf 2056371) (lf 2056371)) (node (lf 15101321431) (lf 114360215437339) (lf 15101321431) (lf 15101321431)) (node (lf 3178789) (lf 9002839860469435924516) (lf 3178789) (lf 3178789))) (node (node (lf 14966579343) (lf 7084360451406527102992) (lf 14966579343) (lf 14966579343)) (node (lf 1630279) (lf 7822338317239982850094) (lf 1630279) (lf 1630279)) (node (lf 136904835899593) (lf 138004682817606) (lf 136904835899593) (lf 136904835899593)) (node (lf 3277173) (lf 1044943978355015748) (lf 3277173) (lf 3277173)))) (node (node (node (lf 13221601413) (lf 1135014319085289502) (lf 13221601413) (lf 13221601413)) (node (lf 105015105872015) (lf 7822284264148849655836) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027399313) (lf 9298113886230101524552) (lf 14027399313) (lf 14027399313)) (node (lf 140204444672231) (lf 1107960283043397640) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 95118293049477) (lf 918839888039215168) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802102669479) (lf 783720896249823272) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691900403601495457864) (lf 137998105247756) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 8523620417) (lf 1044936278552281108) (lf 8523620417) (lf 8523620417))) (node (node (lf 30238650327059) (lf 6715317483540607893520) (lf 30238650327059) (lf 30238650327059)) (node (lf 12685058221) (lf 7084369473998944649260) (lf 12685058221) (lf 12685058221)) (node (lf 827427) (lf 114360350629926) (lf 827427) (lf 827427)) (node (lf 3211577) (lf 127554355396644) (lf 3211577) (lf 3211577))) (node (node (lf 303139) (lf 7527136352371890192400) (lf 303139) (lf 303139)) (node (lf 48933166948361) (lf 8264961099116549947444) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104127590605) (lf 15839592603) (lf 139104127590605) (lf 139104127590605)) (node (lf 3539327) (lf 1108015263859523652) (lf 3539327) (lf 3539327)))) (node (node (node (lf 10134560903) (lf 123158389325864) (lf 10134560903) (lf 10134560903)) (node (lf 532527) (lf 9298122869240100470812) (lf 532527) (lf 532527)) (node (lf 64327403610133) (lf 9298122900026426048596) (lf 64327403610133) (lf 64327403610133)) (node (lf 2039929) (lf 7231952416195958210572) (lf 2039929) (lf 2039929))) (node (node (lf 11745239183) (lf 1144019866924638272) (lf 11745239183) (lf 11745239183)) (node (lf 35737953558569) (lf 1116991671687872552) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056403) (lf 138004279705614) (lf 2056403) (lf 2056403)) (node (lf 3326211) (lf 7231871356900223533078) (lf 3326211) (lf 3326211))) (node (node (lf 10134659209) (lf 774698303698042896) (lf 10134659209) (lf 10134659209)) (node (lf 12819292335) (lf 9298113870836938735660) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 138001058037816) (lf 1925283) (lf 1925283)) (node (lf 3293511) (lf 1044943976341749798) (lf 3293511) (lf 3293511))) (node (node (lf 1026919682161262724) (lf 9371864802941729341456) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663051) (lf 9298122882434240004148) (lf 1663051) (lf 1663051)) (node (lf 1144045712696983726) (lf 936825697433911304) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 864770297789153296) (lf 15839395928) (lf 864770297789153296) (lf 864770297789153296))))) (node (node (node (node (lf 1335429) (lf 1144021517400522768) (lf 1335429) (lf 1335429)) (node (lf 3825541159) (lf 864776894657396764) (lf 3825541159) (lf 3825541159)) (node (lf 130305886822541) (lf 7896107289032050409536) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905641320661) (lf 936839991085285384) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 9731907719) (lf 1008901980485607470) (lf 9731907719) (lf 9731907719)) (node (lf 33538930286613) (lf 8264925058224903012382) (lf 33538930286613) (lf 33538930286613)) (node (lf 47834326425623) (lf 1130511267736879112) (lf 47834326425623) (lf 47834326425623)) (node (lf 2072827) (lf 7231862345302922264590) (lf 2072827) (lf 2072827))) (node (node (lf 114908697043081) (lf 1135023667417153620) (lf 114908697043081) (lf 114908697043081)) (node (lf 94905178124558540946620442) (lf 1117002666804314152) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14832804045) (lf 1130504671606538262) (lf 14832804045) (lf 14832804045)) (node (lf 3326231) (lf 1099008061517758486) (lf 3326231) (lf 3326231))) (node (node (lf 10478164998020038606860) (lf 9150359758868735950864) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 97926090784102505085681668) (lf 9371765740242601426990) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6912794663) (lf 130855038312516) (lf 6912794663) (lf 6912794663)) (node (lf 3391835) (lf 114361558040632) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409392645) (lf 1144003926019784732) (lf 1409392645) (lf 1409392645)) (node (lf 130303739076749) (lf 9297942725255005323292) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966907023) (lf 9150548936441364922432) (lf 14966907023) (lf 14966907023)) (node (lf 9150688575524852891828) (lf 936857583271591944) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 42333143965709) (lf 900819985864613942) (lf 42333143965709) (lf 42333143965709)) (node (lf 9002857885867424645268) (lf 7896161313535881281566) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553853078) (lf 698139315498287116) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1148555360443678910) (lf 1108015260235644942) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10182981046450943836164) (lf 1144037463741677664) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227824150015983770) (lf 1144052852273938472) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587351) (lf 127554355945508) (lf 17114587351) (lf 17114587351)) (node (lf 3326245) (lf 1044942876695887908) (lf 3326245) (lf 3326245))) (node (node (lf 1302673) (lf 9150395787665754980368) (lf 1302673) (lf 1302673)) (node (lf 12027736550504384708614) (lf 9298113871936450363438) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1117020816129425608) (lf 15570960539) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3342711) (lf 114362363347012) (lf 3342711) (lf 3342711)))) (node (node (node (lf 1105927) (lf 95668450738216) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260774) (lf 9371810766343270563868) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1008921229187940496) (lf 9371954905720602493000) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 136905775440055) (lf 1108015259832991752) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 7526974222789667537028) (lf 954870336271843392) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015642742935) (lf 1116987273641295912) (lf 105015642742935) (lf 105015642742935)) (node (lf 778323) (lf 130852286726156) (lf 778323) (lf 778323)) (node (lf 1024065) (lf 1071964473386369044) (lf 1024065) (lf 1024065))) (node (node (lf 10256777031044682629126) (lf 7822122127965194256400) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16980091053) (lf 7896071249239915102252) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 138004279902246) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506491) (lf 1099008062457282596) (lf 3506491) (lf 3506491))) (node (node (lf 1400995) (lf 9150449830861283524624) (lf 1400995) (lf 1400995)) (node (lf 128107132035271) (lf 8265006135112823734324) (lf 128107132035271) (lf 128107132035271)) (node (lf 1135037413930598604) (lf 134155989114996) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 711647910458277904) (lf 127556637098054) (lf 711647910458277904) (lf 711647910458277904)))) (node (node (node (lf 11208351879) (lf 864785697394393132) (lf 11208351879) (lf 11208351879)) (node (lf 368681) (lf 9372062967922403770396) (lf 368681) (lf 368681)) (node (lf 102762974726248130400632852) (lf 9150593984532266614870) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147449) (lf 7305793435686459179020) (lf 8121147449) (lf 8121147449))) (node (node (lf 96217938911367) (lf 1144024269602144328) (lf 96217938911367) (lf 96217938911367)) (node (lf 66524279119913) (lf 918834384642424872) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956932425629850) (lf 738675560972320788) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3547567) (lf 1044936278686498838) (lf 3547567) (lf 3547567))) (node (node (lf 12416376969) (lf 900799095143464976) (lf 12416376969) (lf 12416376969)) (node (lf 17114325151) (lf 9150593961442522431532) (lf 17114325151) (lf 17114325151)) (node (lf 7852564549) (lf 138004548485176) (lf 7852564549) (lf 7852564549)) (node (lf 3539277) (lf 127554489614374) (lf 3539277) (lf 3539277))) (node (node (lf 56628540203047) (lf 8265105194513416765456) (lf 56628540203047) (lf 56628540203047)) (node (lf 1925323) (lf 9372080995515052818484) (lf 1925323) (lf 1925323)) (node (lf 16443662515) (lf 1071933686255026184) (lf 16443662515) (lf 16443662515)) (node (lf 918823943845543952) (lf 134155989549172) (lf 918823943845543952) (lf 918823943845543952))))) (node (node (node (node (lf 1335431) (lf 819740898585133084) (lf 1335431) (lf 1335431)) (node (lf 2751766537) (lf 1134992876326158364) (lf 2751766537) (lf 2751766537)) (node (lf 8707854109071898132620) (lf 9371846814931498893376) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104933028069) (lf 7231952413996934955016) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13490069641) (lf 1144021519413788718) (lf 13490069641) (lf 13490069641)) (node (lf 93091568025198314593337364) (lf 9371756724247253647390) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103366625961301253300994070) (lf 138002669043720) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2072701) (lf 882783598196326414) (lf 2072701) (lf 2072701))) (node (node (lf 1204243) (lf 1117010363385823299) (lf 1204243) (lf 1204243)) (node (lf 1548443) (lf 1117004865827602472) (lf 1548443) (lf 1548443)) (node (lf 14832738461) (lf 138004279771158) (lf 14832738461) (lf 14832738461)) (node (lf 3473693) (lf 747687704002871332) (lf 3473693) (lf 3473693))) (node (node (lf 103914386137229) (lf 7084333429808762830864) (lf 103914386137229) (lf 103914386137229)) (node (lf 117111478853765) (lf 7896071250339426730030) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257831) (lf 138002669551686) (lf 15638257831) (lf 15638257831)) (node (lf 3375457) (lf 129754720829496) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630683653) (lf 864777994370547742) (lf 4630683653) (lf 4630683653)) (node (lf 1062944631225090188) (lf 7896017197248293535772) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1071971074081079438) (lf 9298167925027583557696) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 69827109511255) (lf 1071965572092706824) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 81000834017446539126980612) (lf 1008906378532118582) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 65424767508519) (lf 9371900839435329765406) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348809) (lf 828747552983023628) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523849849) (lf 7231862348601457147924) (lf 8523849849) (lf 8523849849))) (node (node (lf 10537312389) (lf 1144050653250650179) (lf 10537312389) (lf 10537312389)) (node (lf 4094074925) (lf 9150368781461153497132) (lf 4094074925) (lf 4094074925)) (node (lf 17114587295) (lf 1098968479434702884) (lf 17114587295) (lf 17114587295)) (node (lf 3260711) (lf 891802892078989348) (lf 3260711) (lf 3260711))) (node (node (lf 1286289) (lf 7379517363785671557136) (lf 1286289) (lf 1286289)) (node (lf 118210990497927) (lf 9371909855430677545006) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906726091) (lf 15973613723) (lf 15906726091) (lf 15906726091)) (node (lf 3375485) (lf 127556502880324) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4764803079) (lf 105564055535656) (lf 4764803079) (lf 4764803079)) (node (lf 3154485289) (lf 9150503880653881835548) (lf 3154485289) (lf 3154485289)) (node (lf 16309199059) (lf 9371900864724097204300) (lf 16309199059) (lf 16309199059)) (node (lf 140204310323415) (lf 7305586270103599759372) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7527046286980976582788) (lf 1008911876090257472) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 9076653869361651925158) (lf 900815587817930792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810635) (lf 738675560569667598) (lf 1810635) (lf 1810635)) (node (lf 8120967233) (lf 127553281654804) (lf 8120967233) (lf 8120967233))) (node (node (lf 14429642899) (lf 6346391609265000529936) (lf 14429642899) (lf 14429642899)) (node (lf 8523358271) (lf 9371810775139363586092) (lf 8523358271) (lf 8523358271)) (node (lf 1876163) (lf 1107976778201088038) (lf 1876163) (lf 1876163)) (node (lf 3195205) (lf 828753596807315494) (lf 3195205) (lf 3195205))) (node (node (lf 88253503491431971867082756) (lf 7896107262643771342864) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114912455598217) (lf 7822320306140008218676) (lf 114912455598217) (lf 114912455598217)) (node (lf 1135037413527748780) (lf 15973843099) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 774698305241579536) (lf 1107994367903858758) (lf 774698305241579536) (lf 774698305241579536)))) (node (node (node (lf 13356032135) (lf 1116987273641484332) (lf 13356032135) (lf 13356032135)) (node (lf 4362412049) (lf 864777994169024542) (lf 4362412049) (lf 4362412049)) (node (lf 134705007206597) (lf 9372063005305799114848) (lf 134705007206597) (lf 134705007206597)) (node (lf 8120901689) (lf 1062957273594757132) (lf 8120901689) (lf 8120901689))) (node (node (lf 6420178585566483398790) (lf 1117004865827602499) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11511308765289750364200) (lf 1135007169977434152) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 8389402717) (lf 1130511268542185492) (lf 8389402717) (lf 8389402717)) (node (lf 3260681) (lf 936856484699471894) (lf 3260681) (lf 3260681))) (node (node (lf 1515657) (lf 1116971880478474256) (lf 1515657) (lf 1515657)) (node (lf 12953559225) (lf 9372062976718496792620) (lf 12953559225) (lf 12953559225)) (node (lf 16443580645) (lf 891820488761327684) (lf 16443580645) (lf 16443580645)) (node (lf 3473749) (lf 1099008062591500326) (lf 3473749) (lf 3473749))) (node (node (lf 88859811120685952352403462) (lf 9150593946049359642640) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12249052438445024641036) (lf 8265006136212335362102) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 9224480056519836713138) (lf 639585919782993928) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 963849490866397200) (lf 15973810264) (lf 963849490866397200) (lf 963849490866397200)))))) (node (node (node (node (node (lf 155655) (lf 1116971880478695440) (lf 1108019656671527000) (lf 155655)) (node (lf 1035927981531652258) (lf 9372080975723843518480) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 114912724082885) (lf 9298059833138968330294) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528305913909) (lf 1062931984558505992) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 40134926016521) (lf 864786790463569966) (lf 40134926016521) (lf 40134926016521)) (node (lf 12282405043) (lf 1134993975837786142) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364884) (lf 698139315229851656) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905708437736) (lf 127557308612620) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1140957193) (lf 1144026463994478659) (lf 1140957193) (lf 1140957193)) (node (lf 12953526455) (lf 963875879145439272) (lf 12953526455) (lf 12953526455)) (node (lf 8389369933) (lf 138004279754772) (lf 8389369933) (lf 8389369933)) (node (lf 3211535) (lf 891795195497594902) (lf 3211535) (lf 3211535))) (node (node (lf 1302683) (lf 6715389541134645952528) (lf 1302683) (lf 1302683)) (node (lf 680003) (lf 7896017207143898185774) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 107762542116932) (lf 15906676901) (lf 15906676901)) (node (lf 3539287) (lf 1044942878038065208) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1335443) (lf 954848888547205148) (lf 1335443) (lf 1335443)) (node (lf 11745468587) (lf 9150359765465805717532) (lf 11745468587) (lf 11745468587)) (node (lf 14027415695) (lf 9371864829330008408128) (lf 14027415695) (lf 14027415695)) (node (lf 136905641074869) (lf 1062950676256456712) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 13624254603) (lf 1116991671687995444) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025301) (lf 8265006123018195828766) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116164759) (lf 129752775065608) (lf 135804116164759) (lf 135804116164759)) (node (lf 1139548161054703804) (lf 1044943974731137038) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12013723795) (lf 1117015863829921888) (lf 12013723795) (lf 12013723795)) (node (lf 2056383) (lf 1117010363385823272) (lf 2056383) (lf 2056383)) (node (lf 6510338079) (lf 882795697320525860) (lf 6510338079) (lf 6510338079)) (node (lf 3440927) (lf 828752497295687716) (lf 3440927) (lf 3440927))) (node (node (lf 10551960982613777399830) (lf 9150368766067990708240) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412634141899923931268) (lf 7896107279136445759534) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 129755660902470) (lf 16577781927) (lf 16577781927)) (node (lf 3285391) (lf 1108015263054217272) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 1116979577060089886) (lf 13221568645) (lf 13221568645)) (node (lf 3154436111) (lf 9297978754052024352796) (lf 3154436111) (lf 3154436111)) (node (lf 15101206733) (lf 7896161336625625464904) (lf 15101206733) (lf 15101206733)) (node (lf 140204444672243) (lf 127552476348424) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 95117487743109) (lf 1144014371850010678) (lf 95117487743109) (lf 95117487743109)) (node (lf 93696104730989123407855638) (lf 9298275992726942973982) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426865737) (lf 114359612309516) (lf 66526426865737) (lf 66526426865737)) (node (lf 8523817057) (lf 1044926382947483668) (lf 8523817057) (lf 8523817057))) (node (node (lf 14295670933) (lf 6346382602065745772560) (lf 14295670933) (lf 14295670933)) (node (lf 12953559221) (lf 7896017206044386557996) (lf 12953559221) (lf 12953559221)) (node (lf 123709958095056) (lf 1130511269750145062) (lf 123709958095056) (lf 123709958095056)) (node (lf 3359031) (lf 130855843692580) (lf 3359031) (lf 3359031))) (node (node (lf 1843393) (lf 9297978747454954586128) (lf 1843393) (lf 1843393)) (node (lf 48933166964805) (lf 9372062977818008420398) (lf 48933166964805) (lf 48933166964805)) (node (lf 139104127639757) (lf 16846258264) (lf 139104127639757) (lf 139104127639757)) (node (lf 3359103) (lf 129757942939716) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4764917767) (lf 116561319460904) (lf 4764917767) (lf 4764917767)) (node (lf 3154452497) (lf 9298113862040845713436) (lf 3154452497) (lf 3154452497)) (node (lf 1744981) (lf 9372062994310682837068) (lf 1744981) (lf 1744981)) (node (lf 9372063017957968363702) (lf 936838891842076684) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 9961448974183116652550) (lf 1135012667535679552) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 35737953558581) (lf 864790088797028392) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056415) (lf 114359612325902) (lf 2056415) (lf 2056415)) (node (lf 3260675) (lf 7231862349700968775702) (lf 3260675) (lf 3260675))) (node (node (lf 118209782145171) (lf 9150296708473952649232) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575607) (lf 8265060173910305767468) (lf 12953575607) (lf 12953575607)) (node (lf 1892515) (lf 1130512370469748792) (lf 1892515) (lf 1892515)) (node (lf 3211591) (lf 1044942876830105638) (lf 3211591) (lf 3211591))) (node (node (lf 125906229502117) (lf 7822338300747308433424) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044945627757707400) (lf 9150503893848021368884) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 140203773452463) (lf 135255903395958) (lf 140203773452463) (lf 140203773452463)) (node (lf 810737552788455440) (lf 1099008064738984006) (lf 810737552788455440) (lf 810737552788455440))))) (node (node (node (node (lf 1106053) (lf 1135014318145765392) (lf 135255904059510) (lf 1106053)) (node (lf 2751782949) (lf 9297870667660967264284) (lf 2751782949) (lf 2751782949)) (node (lf 114912724033677) (lf 9372062982216054931510) (lf 114912724033677) (lf 114912724033677)) (node (lf 112434528969722038816768052) (lf 738665111585325064) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9740205152082650513412) (lf 918829986596020270) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16308953267) (lf 9371720695450234617886) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254343) (lf 828747552714588168) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905574121656) (lf 129757942480908) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 114908697059465) (lf 1008922871206674499) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711622837) (lf 1144019866924613672) (lf 16711622837) (lf 16711622837)) (node (lf 15101305037) (lf 738675561106538518) (lf 15101305037) (lf 15101305037)) (node (lf 3162391) (lf 129752439128086) (lf 3162391) (lf 3162391))) (node (node (lf 10478020865789331144716) (lf 7822194185559232315408) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1728707) (lf 7084369475098456277038) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 138004280148036) (lf 1892455) (lf 1892455)) (node (lf 3293529) (lf 891813887195267128) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1409359877) (lf 1134996726765027356) (lf 1409359877) (lf 1409359877)) (node (lf 15772016811) (lf 7895990175650529263644) (lf 15772016811) (lf 15772016811)) (node (lf 16040730767) (lf 9298113881832055013440) (lf 16040730767) (lf 16040730767)) (node (lf 9298276040563618513108) (lf 1044942874816839688) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 15944059559947) (lf 864791188510081078) (lf 15944059559947) (lf 15944059559947)) (node (lf 9002857885867424759956) (lf 7896107270340352737310) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 999917328870719638) (lf 1098963530357309448) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2089087) (lf 129751902257166) (lf 2089087) (lf 2089087))) (node (node (lf 46731190509587) (lf 1135030264486920288) (lf 46731190509587) (lf 46731190509587)) (node (lf 1400987) (lf 1144037459110920232) (lf 1400987) (lf 1400987)) (node (lf 1843423) (lf 114360216412196) (lf 1843423) (lf 1843423)) (node (lf 3195173) (lf 7305793448880598712356) (lf 3195173) (lf 3195173))) (node (node (lf 8191210140077751713934) (lf 7379508356586416799760) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12027664485213765386246) (lf 7896125293534955274286) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1117020816129425608) (lf 1130538759688732742) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3252619) (lf 1062958376864497732) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074183301) (lf 1144001175226966046) (lf 11074183301) (lf 11074183301)) (node (lf 131403384938639) (lf 8265006121918684200988) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206673) (lf 9298122893429356281928) (lf 15101206673) (lf 15101206673)) (node (lf 140204444672215) (lf 129757942448136) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 112711552835717) (lf 918839882200670272) (lf 112711552835717) (lf 112711552835717)) (node (lf 100617327796375) (lf 864785690750451752) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691900407449987481672) (lf 127553751842828) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 1024121) (lf 936856484565254164) (lf 1024121) (lf 1024121))) (node (node (lf 47830836371475) (lf 7084252365015470014480) (lf 47830836371475) (lf 47830836371475)) (node (lf 12685058205) (lf 7379562415175108132908) (lf 12685058205) (lf 12685058205)) (node (lf 942183) (lf 91269867700262) (lf 942183) (lf 942183)) (node (lf 3277113) (lf 129753378652196) (lf 3277113) (lf 3277113))) (node (node (lf 319523) (lf 7822284257551779889168) (lf 319523) (lf 319523)) (node (lf 114912455614661) (lf 9297978767246163886132) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104127590573) (lf 16846258408) (lf 139104127590573) (lf 139104127590573)) (node (lf 734172510832263184) (lf 114362497564742) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 11208302727) (lf 136352529055784) (lf 11208302727) (lf 11208302727)) (node (lf 385041) (lf 9150593952646429409308) (lf 385041) (lf 385041)) (node (lf 64327135043605) (lf 9150593983432754987092) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440393817) (lf 7305739392490930634764) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 96217938911371) (lf 1144021520621748288) (lf 96217938911371) (lf 96217938911371)) (node (lf 66524816023607) (lf 1144013269854748712) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728667) (lf 129752775114766) (lf 1728667) (lf 1728667)) (node (lf 3350935) (lf 936839992024809494) (lf 3350935) (lf 3350935))) (node (node (lf 12416376981) (lf 783705503087001616) (lf 12416376981) (lf 12416376981)) (node (lf 17114325175) (lf 9371900847131911159852) (lf 17114325175) (lf 17114325175)) (node (lf 1990819) (lf 127555698122808) (lf 1990819) (lf 1990819)) (node (lf 3342663) (lf 114360350081062) (lf 3342663) (lf 3342663))) (node (node (lf 1368103) (lf 9150539902853831098384) (lf 1368103) (lf 1368103)) (node (lf 1679563) (lf 9150593965840568942644) (lf 1679563) (lf 1679563)) (node (lf 7986913395) (lf 630578720528236552) (lf 7986913395) (lf 7986913395)) (node (lf 878307490117713936) (lf 15973613656) (lf 878307490117713936) (lf 878307490117713936))))) (node (node (node (node (lf 1597573) (lf 711654507528044572) (lf 1597573) (lf 1597573)) (node (lf 2751782921) (lf 954848888546983964) (lf 2751782921) (lf 2751782921)) (node (lf 8707854109071898132676) (lf 8265042170506912530496) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905641320629) (lf 747672310840082440) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13490004103) (lf 1116999921649516590) (lf 13490004103) (lf 13490004103)) (node (lf 31339638464533) (lf 9150368773764572102686) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232641372183) (lf 891797947497889800) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089211) (lf 936838891976294414) (lf 2089211) (lf 2089211))) (node (node (lf 14026940557) (lf 1144030864524427348) (lf 14026940557) (lf 14026940557)) (node (lf 1564861) (lf 1135017065582231592) (lf 1564861) (lf 1564861)) (node (lf 16980353237) (lf 114359612391446) (lf 16980353237) (lf 16980353237)) (node (lf 3375389) (lf 1108015260772515862) (lf 3375389) (lf 3375389))) (node (node (lf 85837127663780156267462668) (lf 9297933711458680799248) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 97926681079912863791333380) (lf 7379562416274619760686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 1130537660042870852) (lf 16040927463) (lf 16040927463)) (node (lf 3473755) (lf 127557308973112) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483134469) (lf 1144000075715338268) (lf 2483134469) (lf 2483134469)) (node (lf 130304812884109) (lf 9371729701549977747484) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040648847) (lf 9298122889031309770816) (lf 16040648847) (lf 16040648847)) (node (lf 9298262528114529304756) (lf 891787498916200456) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 42334217707533) (lf 918834390481076278) (lf 42334217707533) (lf 42334217707533)) (node (lf 1499191) (lf 8265096195010743402526) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 698140415009931276) (lf 53332287348821) (lf 53332287348821)) (node (lf 1148555360443547838) (lf 7231799298206673846292) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10182981059645083369476) (lf 1135043456478969976) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548349) (lf 7084333445201925619756) (lf 1548349) (lf 1548349)) (node (lf 14967038111) (lf 138004279885860) (lf 14967038111) (lf 14967038111)) (node (lf 3162407) (lf 1062957275205369892) (lf 3162407) (lf 3162407))) (node (node (lf 1581215) (lf 9297969740255699828752) (lf 1581215) (lf 1581215)) (node (lf 14430052551) (lf 9371900848231422787630) (lf 14430052551) (lf 14430052551)) (node (lf 136355080093896) (lf 16846225616) (lf 136355080093896) (lf 136355080093896)) (node (lf 3449251) (lf 127557309071428) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1006706695) (lf 107214061027368) (lf 1006706695) (lf 1006706695)) (node (lf 1071952929991475342) (lf 7822320292945868685340) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1728595) (lf 9298276015816687157320) (lf 1728595) (lf 1728595)) (node (lf 136905775308983) (lf 936826797213990924) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7527046280383705464964) (lf 963875879145463872) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135802505322663) (lf 1135001672419213352) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825608356753915930) (lf 1130538755796418572) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8389402689) (lf 1044943975133790228) (lf 8389402689) (lf 8389402689))) (node (node (lf 10256777044238822162438) (lf 9150287701274697891856) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16980091037) (lf 8265006130714777223212) (lf 16980091037) (lf 16980091037)) (node (lf 1892581) (lf 129753513418790) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 1108015261712039972) (lf 3350935) (lf 3350935))) (node (node (lf 1466531) (lf 9298023783451228373008) (lf 1466531) (lf 1466531)) (node (lf 114912455614601) (lf 9150449850652492824628) (lf 114912455614601) (lf 114912455614601)) (node (lf 1135037413930598572) (lf 138005085749364) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 89619861667856) (lf 129755660353606) (lf 89619861667856) (lf 89619861667856)))) (node (node (node (lf 13355835527) (lf 864785690951942188) (lf 13355835527) (lf 13355835527)) (node (lf 4362444817) (lf 9372080982320913285148) (lf 4362444817) (lf 4362444817)) (node (lf 102762974726246480931749908) (lf 9371954913417183887446) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 66528440164409) (lf 936856484028383244) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10671480967) (lf 954875276826345539) (lf 10671480967) (lf 10671480967)) (node (lf 66524816023593) (lf 954863182198259752) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810525) (lf 747682760227078164) (lf 1810525) (lf 1810525)) (node (lf 3178761) (lf 1062950677195980822) (lf 3178761) (lf 3178761))) (node (node (lf 1220745) (lf 918813493921382416) (lf 1220745) (lf 1220745)) (node (lf 1581121) (lf 9298167914032467279916) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 130854233006136) (lf 7852564517) (lf 7852564517)) (node (lf 3375445) (lf 129753512869926) (lf 3375445) (lf 3375445))) (node (node (lf 88858040197222780681601030) (lf 9150548910053085855760) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663115) (lf 7379562420672666271798) (lf 1663115) (lf 1663115)) (node (lf 16577880275) (lf 7231763262812585050120) (lf 16577880275) (lf 16577880275)) (node (lf 954852740864573456) (lf 134156257984628) (lf 954852740864573456) (lf 954852740864573456))))) (node (node (node (node (lf 1597575) (lf 864780749122306076) (lf 1597575) (lf 1597575)) (node (lf 31338833158153) (lf 6641602571436743295004) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854107422429315212) (lf 7822338327135587500096) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104933028053) (lf 7305739390291907379208) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 900799099506311300) (lf 864790095440904244) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101716973740197) (lf 7084369466302363254814) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151126) (lf 85221278679048) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020088513050675216444) (lf 1044942875219492878) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1543675923) (lf 1135024764781297750) (lf 1543675923) (lf 1543675923)) (node (lf 2056381) (lf 963886874261880872) (lf 2056381) (lf 2056381)) (node (lf 16980353181) (lf 129752775180310) (lf 16980353181) (lf 16980353181)) (node (lf 3490077) (lf 1044926384021225508) (lf 3490077) (lf 3490077))) (node (node (lf 121506572181645) (lf 7379481334988652527632) (lf 121506572181645) (lf 121506572181645)) (node (lf 125907571875973) (lf 8265006131814288850990) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577847527) (lf 108862053744710) (lf 16577847527) (lf 16577847527)) (node (lf 3408225) (lf 130854232457272) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630814725) (lf 878307491057238046) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877763674252) (lf 9297969746852769595420) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1071978771065159822) (lf 9371954901322555981888) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 66528440148023) (lf 114358336815112) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 95117487743115) (lf 1116992771199623222) (lf 95117487743115) (lf 95117487743115)) (node (lf 65424767508503) (lf 9150548917749667250206) (lf 65424767508503) (lf 65424767508503)) (node (lf 66526963769431) (lf 882790748511567884) (lf 66526963769431) (lf 66526963769431)) (node (lf 1040509) (lf 936838892378947604) (lf 1040509) (lf 1040509))) (node (node (lf 12147990677) (lf 1144050657881211000) (lf 12147990677) (lf 12147990677)) (node (lf 4094074909) (lf 9371729710346070769708) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 1107975678689460260) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 1062958374717014052) (lf 3309863) (lf 3309863))) (node (node (lf 1581213) (lf 7527091316375616405520) (lf 1581213) (lf 1581213)) (node (lf 15503909063) (lf 9150593962542034059310) (lf 15503909063) (lf 15503909063)) (node (lf 15906726059) (lf 134154378502260) (lf 15906726059) (lf 15906726059)) (node (lf 3391869) (lf 129755526135876) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1543626759) (lf 105557613084712) (lf 1543626759) (lf 1543626759)) (node (lf 4362461229) (lf 9298077833243826683932) (lf 4362461229) (lf 4362461229)) (node (lf 14295916691) (lf 9150593979034708475980) (lf 14295916691) (lf 14295916691)) (node (lf 140204310323383) (lf 936831195260567564) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1171471) (lf 1008913531800387648) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925142) (lf 1008901980485435432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056413) (lf 747682759824424974) (lf 2056413) (lf 2056413)) (node (lf 794689) (lf 129752304910356) (lf 794689) (lf 794689))) (node (node (lf 14429708439) (lf 6420178585559972954128) (lf 14429708439) (lf 14429708439)) (node (lf 4228309039) (lf 7527172396562072010796) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 1130538757541249062) (lf 1876131) (lf 1876131)) (node (lf 3260741) (lf 1044936279760240678) (lf 3260741) (lf 3260741))) (node (node (lf 88255274414894044227608610) (lf 8265042144118633463824) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 128106595131529) (lf 8265042163909842763828) (lf 128106595131529) (lf 128106595131529)) (node (lf 17114718443) (lf 134156257550452) (lf 17114718443) (lf 17114718443)) (node (lf 878296495001272336) (lf 129757942956102) (lf 878296495001272336) (lf 878296495001272336)))) (node (node (node (lf 7305658333200028598407) (lf 1135001675037114412) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 532521) (lf 900806791724859422) (lf 532521) (lf 532521)) (node (lf 121510330671253) (lf 9372081019704308629600) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775554793) (lf 891789697939456012) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1187857) (lf 1135019267223158860) (lf 1187857) (lf 1187857)) (node (lf 11511308769138242404392) (lf 1144014369366392872) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 6510321693) (lf 891797948303196180) (lf 6510321693) (lf 6510321693)) (node (lf 3293449) (lf 882787996242837526) (lf 3293449) (lf 3293449))) (node (node (lf 101165137297544) (lf 1134986279256391696) (lf 101165137297544) (lf 101165137297544)) (node (lf 106115624304824) (lf 9372080991117006307372) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638241477) (lf 1130512371275055172) (lf 15638241477) (lf 15638241477)) (node (lf 3539285) (lf 1108015261846257702) (lf 3539285) (lf 3539285))) (node (node (lf 100617059360903) (lf 9298167898639304491024) (lf 100617059360903) (lf 100617059360903)) (node (lf 1495237412451287052) (lf 9150449851752004452406) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007157) (lf 1062927586511929352) (lf 2007157) (lf 2007157)) (node (lf 963877532305375248) (lf 134155988795480) (lf 963877532305375248) (lf 963877532305375248)))))) (node (node (node (node (node (lf 548871) (lf 1116999919636250640) (lf 15973843176) (lf 548871)) (node (lf 1035923583015338118) (lf 7084261378811794538524) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306155323595) (lf 9150539923744552026166) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727329300533) (lf 7231862342004387381256) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 9740061023700435124228) (lf 900815587817930787) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12148170899) (lf 7084324430306089467934) (lf 12148170899) (lf 12148170899)) (node (lf 1098995421161226388) (lf 698140414741495816) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1121531563521933496) (lf 127552744783884) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 9731956877) (lf 963886879429279828) (lf 9731956877) (lf 9731956877)) (node (lf 16711622839) (lf 1008911876090232872) (lf 16711622839) (lf 16711622839)) (node (lf 6241755165) (lf 129752775163924) (lf 6241755165) (lf 6241755165)) (node (lf 3244303) (lf 1044943975268007958) (lf 3244303) (lf 3244303))) (node (node (lf 1269907) (lf 7084324422609508073488) (lf 1269907) (lf 1269907)) (node (lf 1614019) (lf 9150395804158429397038) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 107760394633284) (lf 16443547845) (lf 16443547845)) (node (lf 3178841) (lf 1062957276547547192) (lf 3178841) (lf 3178841)))) (node (node (node (lf 7158066364012550996100) (lf 963856087936163868) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 9371720694350722990108) (lf 11611234443) (lf 11611234443)) (node (lf 14966988999) (lf 7896161332227578953792) (lf 14966988999) (lf 14966988999)) (node (lf 139104664461525) (lf 9002839845076273135624) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11476787339) (lf 1135014320561684532) (lf 11476787339) (lf 11476787339)) (node (lf 134702322458773) (lf 9150449838557864919070) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068487) (lf 138004548091912) (lf 135804653068487) (lf 135804653068487)) (node (lf 1139548161054572732) (lf 114358739468302) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 7748434236364146507923) (lf 1117015860944044099) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466539) (lf 1135024762163740712) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 891802896575283236) (lf 6376054815) (lf 6376054815)) (node (lf 3490079) (lf 1044936279626022948) (lf 3490079) (lf 3490079))) (node (node (lf 10551960982613777399822) (lf 9297942718657935556624) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670170696942895236) (lf 9150485876150976970798) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 138004548599878) (lf 15503777959) (lf 15503777959)) (node (lf 3482023) (lf 936857587298123844) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 1134996726899245086) (lf 10000375941) (lf 10000375941)) (node (lf 96218744414351) (lf 7379562406379015110684) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432081) (lf 8265096218100487585864) (lf 14027432081) (lf 14027432081)) (node (lf 136905775538391) (lf 129751499603976) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 112709673787525) (lf 900825489529700416) (lf 112709673787525) (lf 112709673787525)) (node (lf 101717107957927) (lf 9372062969021915398174) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769417) (lf 85221547114508) (lf 66526963769417) (lf 66526963769417)) (node (lf 1040481) (lf 7231952420594004721684) (lf 1040481) (lf 1040481))) (node (node (lf 7822230220957683957892) (lf 6420169578360718196752) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953559213) (lf 9297969755648862617644) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 891803996086911014) (lf 843877) (lf 843877)) (node (lf 3424567) (lf 1098992669294493732) (lf 3424567) (lf 3424567))) (node (node (lf 15101075601) (lf 9371765723749927010320) (lf 15101075601) (lf 15101075601)) (node (lf 40136939708425) (lf 9372080992216517935150) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127639725) (lf 138005084799064) (lf 139104127639725) (lf 139104127639725)) (node (lf 3383707) (lf 1108013064836268100) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4765048839) (lf 117660831105064) (lf 4765048839) (lf 4765048839)) (node (lf 385065) (lf 9371900838335818137628) (lf 385065) (lf 385065)) (node (lf 64327403610181) (lf 9372081008709192351820) (lf 64327403610181) (lf 64327403610181)) (node (lf 9150697582724241866934) (lf 1062939681408450572) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731956875) (lf 1135014321366990912) (lf 9731956875) (lf 9731956875)) (node (lf 31339772813353) (lf 954862082686615592) (lf 31339772813353) (lf 31339772813353)) (node (lf 1826971) (lf 85221681332238) (lf 1826971) (lf 1826971)) (node (lf 3285391) (lf 936838892513165334) (lf 3285391) (lf 3285391))) (node (node (lf 7896026205551422750854) (lf 9297870661063897497616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575599) (lf 9150503889449974857772) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 114361558589496) (lf 1990891) (lf 1990891)) (node (lf 3227975) (lf 1062957275339587622) (lf 3227975) (lf 3227975))) (node (node (lf 1026919682631049378) (lf 9150503874056812068880) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1044949476249747592) (lf 9298077846437966217268) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040911023) (lf 1130538762775740532) (lf 16040911023) (lf 16040911023)) (node (lf 819744752043212816) (lf 1108015263993741382) (lf 819744752043212816) (lf 819744752043212816))))) (node (node (node (node (lf 1138821) (lf 1144003925214478352) (lf 1108019664590389364) (lf 1138821)) (node (lf 31338833174565) (lf 9371657643955939688476) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306155323533) (lf 7527172407557188288576) (lf 130306155323533) (lf 130306155323533)) (node (lf 112434676557187076642734132) (lf 1044925282630533128) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 9740205152083120300038) (lf 954858784151855150) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8929043885775664726162) (lf 6641611579735509680158) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106488855) (lf 1130504670667014152) (lf 48934106488855) (lf 48934106488855)) (node (lf 1024123) (lf 130857722544140) (lf 1024123) (lf 1024123))) (node (node (lf 14026940559) (lf 1117009263874179139) (lf 14026940559) (lf 14026940559)) (node (lf 16711688377) (lf 954873077803057192) (lf 16711688377) (lf 16711688377)) (node (lf 16980386013) (lf 747682760361295894) (lf 16980386013) (lf 16980386013)) (node (lf 3211543) (lf 130851950755862) (lf 3211543) (lf 3211543))) (node (node (lf 10478164980977407000588) (lf 7895981161854204739600) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1613893) (lf 8264961095818015064110) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 129755526684740) (lf 7986798663) (lf 7986798663)) (node (lf 3342681) (lf 1044943977549709368) (lf 3342681) (lf 3342681)))) (node (node (node (lf 2483101701) (lf 1134992876326379548) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 8264925057125391384604) (lf 1417261) (lf 1417261)) (node (lf 16040681671) (lf 9371900858127027437632) (lf 16040681671) (lf 16040681671)) (node (lf 9298276040563618513076) (lf 1062957273326321672) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 42333143932939) (lf 878307492667850806) (lf 42333143932939) (lf 42333143932939)) (node (lf 9002839869819446395028) (lf 9298059819944828796958) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951382) (lf 1107970729612066824) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14093884496544902398014) (lf 129757942497294) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 29139004465157) (lf 1144037461594194016) (lf 29139004465157) (lf 29139004465157)) (node (lf 2056363) (lf 1135043453861691432) (lf 2056363) (lf 2056363)) (node (lf 17114603743) (lf 138002669273124) (lf 17114603743) (lf 17114603743)) (node (lf 3260709) (lf 936856485638996004) (lf 3260709) (lf 3260709))) (node (node (lf 1302685) (lf 7527082309176361648144) (lf 1302685) (lf 1302685)) (node (lf 12027736542807803314182) (lf 9150503890549486485550) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136355080093924) (lf 13959913560) (lf 136355080093924) (lf 136355080093924)) (node (lf 3277175) (lf 1071965576119238724) (lf 3277175) (lf 3277175)))) (node (node (node (lf 13221666949) (lf 94568939094056) (lf 13221666949) (lf 13221666949)) (node (lf 131404458745999) (lf 9150449837458353291292) (lf 131404458745999) (lf 131404458745999)) (node (lf 123709085556937) (lf 9150593976835685220424) (lf 123709085556937) (lf 123709085556937)) (node (lf 140204444672183) (lf 130857722511368) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 112711552966797) (lf 954868685058244672) (lf 112711552966797) (lf 112711552966797)) (node (lf 135801968418983) (lf 900814488306286632) (lf 135801968418983) (lf 135801968418983)) (node (lf 761939) (lf 138004279689228) (lf 761939) (lf 761939)) (node (lf 8389599329) (lf 882786896731209748) (lf 8389599329) (lf 8389599329))) (node (node (lf 30238650327047) (lf 7379400270195359711248) (lf 30238650327047) (lf 30238650327047)) (node (lf 16980091061) (lf 7527136367765052981292) (lf 16980091061) (lf 16980091061)) (node (lf 843843) (lf 137999850078246) (lf 843843) (lf 843843)) (node (lf 3309881) (lf 129757942677540) (lf 3309881) (lf 3309881))) (node (node (lf 1351843) (lf 7896071233846752313360) (lf 1351843) (lf 1351843)) (node (lf 128106595147973) (lf 7379562419573154644020) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307497500845) (lf 15973810331) (lf 130307497500845) (lf 130307497500845)) (node (lf 702640711203520528) (lf 127557309087814) (lf 702640711203520528) (lf 702640711203520528)))) (node (node (node (lf 13355786375) (lf 138549404860456) (lf 13355786375) (lf 13355786375)) (node (lf 4362444841) (lf 9371954881531346681884) (lf 4362444841) (lf 4362444841)) (node (lf 102762974726248130400632900) (lf 9298276022413756923988) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528440393785) (lf 828739303156154380) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10671480971) (lf 1117002671837872200) (lf 10671480971) (lf 10671480971)) (node (lf 66524279136297) (lf 864791188308672552) (lf 66524279136297) (lf 66524279136297)) (node (lf 2056395) (lf 130852286742542) (lf 2056395) (lf 2056395)) (node (lf 3449251) (lf 7231952421693516349462) (lf 3449251) (lf 3449251))) (node (node (lf 1237129) (lf 819734300642836496) (lf 1237129) (lf 1237129)) (node (lf 12819226783) (lf 8265105209906579554348) (lf 12819226783) (lf 12819226783)) (node (lf 8929278100447367282850) (lf 138004280049720) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391821) (lf 127557308825638) (lf 3391821) (lf 3391821))) (node (node (lf 30239724216359) (lf 9298113855443775946768) (lf 30239724216359) (lf 30239724216359)) (node (lf 15772262603) (lf 9298276004821570879540) (lf 15772262603) (lf 15772262603)) (node (lf 16577896691) (lf 1044912088490803208) (lf 16577896691) (lf 16577896691)) (node (lf 900809545336029200) (lf 134154378182744) (lf 900809545336029200) (lf 900809545336029200))))) (node (node (node (node (lf 1138823) (lf 89620666974236) (lf 1138823) (lf 1138823)) (node (lf 31338833174537) (lf 1008892084880736284) (lf 31338833174537) (lf 31338833174537)) (node (lf 8117504253868195217548) (lf 9150485886046581620800) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104664576213) (lf 1044926382142177288) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 9731907717) (lf 1135002771931029550) (lf 9731907717) (lf 9731907717)) (node (lf 64325255864357) (lf 9371729702649489375262) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426780905495) (lf 1130512367248523272) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056435) (lf 7305793436785970806798) (lf 2056435) (lf 2056435))) (node (node (lf 14026940553) (lf 1144030862041055299) (lf 14026940553) (lf 14026940553)) (node (lf 1548467) (lf 954875276826345512) (lf 1548467) (lf 1548467)) (node (lf 14832803997) (lf 137998776336406) (lf 14832803997) (lf 14832803997)) (node (lf 3391773) (lf 7231871364596804927524) (lf 3391773) (lf 3391773))) (node (node (lf 10537312397) (lf 9371720687753653223440) (lf 10537312397) (lf 10537312397)) (node (lf 97926681115941660810297348) (lf 7527136368864564609070) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 1130538759554515012) (lf 16577798375) (lf 16577798375)) (node (lf 3539291) (lf 129756332228664) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630618117) (lf 89620801191966) (lf 4630618117) (lf 4630618117)) (node (lf 846771849111306380) (lf 7084360458003596869660) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1071978771065159878) (lf 9371909865326282195008) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9298276040562678857908) (lf 1044943974328483848) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 42333143932933) (lf 918834384642531382) (lf 42333143932933) (lf 42333143932933)) (node (lf 65425170178103) (lf 9150539910550412492830) (lf 65425170178103) (lf 65425170178103)) (node (lf 48934106603593) (lf 738675560435449868) (lf 48934106603593) (lf 48934106603593)) (node (lf 1148555359906676926) (lf 936831195797438484) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12147925139) (lf 1135043453861691459) (lf 12147925139) (lf 12147925139)) (node (lf 4362575901) (lf 7895990184446622285868) (lf 4362575901) (lf 4362575901)) (node (lf 2089183) (lf 129753379201060) (lf 2089183) (lf 2089183)) (node (lf 3211559) (lf 1071964474460110884) (lf 3211559) (lf 3211559))) (node (node (lf 1843359) (lf 9371756716550672252944) (lf 1843359) (lf 1843359)) (node (lf 13490512007) (lf 8265105211006091182126) (lf 13490512007) (lf 13490512007)) (node (lf 136355080077512) (lf 15839395995) (lf 136355080077512) (lf 136355080077512)) (node (lf 3187075) (lf 129756332326980) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543577607) (lf 98966985670696) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176664260750) (lf 8265042150715703230492) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5839167571) (lf 9372062992111659581512) (lf 5839167571) (lf 5839167571)) (node (lf 140204310421719) (lf 7231790286609372577804) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7527046286980976582794) (lf 963877535526600768) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 135801968320663) (lf 819750793317302312) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827037) (lf 698139315632504846) (lf 1827037) (lf 1827037)) (node (lf 991329) (lf 127557308678164) (lf 991329) (lf 991329))) (node (node (lf 10256777044239291965446) (lf 9297861653864642740240) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1564735) (lf 9150449846254446313516) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 130853025046566) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 7231952430489609371686) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 9371810759746200797200) (lf 1351717) (lf 1351717)) (node (lf 128106595147913) (lf 9298023803242437673012) (lf 128106595147913) (lf 128106595147913)) (node (lf 1067481769849749676) (lf 135255500742774) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 107212047712272) (lf 130855171981382) (lf 107212047712272) (lf 107212047712272)))) (node (node (node (lf 11208417415) (lf 963864884029186092) (lf 11208417415) (lf 11208417415)) (node (lf 532525) (lf 774706000279437342) (lf 532525) (lf 532525)) (node (lf 134704470319301) (lf 9372062999808240975958) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121131065) (lf 882782498684698636) (lf 8121131065) (lf 8121131065))) (node (node (lf 11745222791) (lf 963882476215304259) (lf 11745222791) (lf 11745222791)) (node (lf 11511056563710617616424) (lf 1008906378532012072) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 6510321749) (lf 828747553519894548) (lf 6510321749) (lf 6510321749)) (node (lf 3211529) (lf 9002839852772854530070) (lf 3211529) (lf 3211529))) (node (node (lf 1515669) (lf 954842291477217296) (lf 1515669) (lf 1515669)) (node (lf 532537) (lf 9371954890327439704108) (lf 532537) (lf 532537)) (node (lf 6778560549) (lf 1130537659237564472) (lf 6778560549) (lf 6778560549)) (node (lf 3391829) (lf 129757942693926) (lf 3391829) (lf 3391829))) (node (node (lf 88859811084653856798556166) (lf 9298122862643030704144) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 7527136373262611120182) (lf 1679437) (lf 1679437)) (node (lf 16577880243) (lf 7305550239107557474312) (lf 16577880243) (lf 16577880243)) (node (lf 954842291477438480) (lf 135255769612406) (lf 954842291477438480) (lf 954842291477438480))))) (node (node (node (node (lf 1204363) (lf 864776894858919964) (lf 1204363) (lf 1204363)) (node (lf 3825541129) (lf 7084324429206577840156) (lf 3825541129) (lf 3825541129)) (node (lf 8707854109071898083468) (lf 8265060184905422045248) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104933028021) (lf 936849886690082824) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1138699) (lf 878307492533633076) (lf 1138699) (lf 1138699)) (node (lf 134702322573461) (lf 9150404802561591132190) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038389123694614) (lf 137997836812296) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104664527069) (lf 1062957273728974862) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10134659219) (lf 1135024762163740739) (lf 10134659219) (lf 10134659219)) (node (lf 1564851) (lf 1117009263874179112) (lf 1564851) (lf 1564851)) (node (lf 9298167940976408625308) (lf 130852286808086) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3522845) (lf 1062940782530707492) (lf 3522845) (lf 3522845))) (node (node (lf 8117414155484147122316) (lf 7822203192758487072784) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 117111747289221) (lf 9150449847353957941294) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 138001997561926) (lf 16040911047) (lf 16040911047)) (node (lf 3473761) (lf 1108013064030961720) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9463472261) (lf 918821190502998046) (lf 9463472261) (lf 9463472261)) (node (lf 8707709974640019669132) (lf 9371756723147742019612) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071978771065127054) (lf 9298276011418640646208) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 69826975031351) (lf 127557308579848) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 112709673787531) (lf 1135007172595253302) (lf 112709673787531) (lf 112709673787531)) (node (lf 65424633159703) (lf 9298122870339612098590) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882121) (lf 1130511268005314572) (lf 66526426882121) (lf 66526426882121)) (node (lf 8523849825) (lf 1044925283435839508) (lf 8523849825) (lf 8523849825))) (node (node (lf 14295474325) (lf 1144052854756982908) (lf 14295474325) (lf 14295474325)) (node (lf 8389107765) (lf 7084360466799689891884) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348696) (lf 828753601303609382) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326247) (lf 114360215863332) (lf 3326247) (lf 3326247))) (node (node (lf 1843357) (lf 7822239221555506102288) (lf 1843357) (lf 1843357)) (node (lf 14430036103) (lf 9298167915131978907694) (lf 14430036103) (lf 14430036103)) (node (lf 16040943819) (lf 15570526296) (lf 16040943819) (lf 16040943819)) (node (lf 3416479) (lf 130855037763652) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2617368583) (lf 107215269134376) (lf 2617368583) (lf 2617368583)) (node (lf 3154485265) (lf 9371864809538799108124) (lf 3154485265) (lf 3154485265)) (node (lf 16309215443) (lf 9298167931624653324364) (lf 16309215443) (lf 16309215443)) (node (lf 140204310192311) (lf 675616915825278988) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 25840603766799) (lf 1116998268757762112) (lf 25840603766799) (lf 25840603766799)) (node (lf 9076626847213796245654) (lf 1116988373152940072) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810587) (lf 828747553117241358) (lf 1810587) (lf 1810587)) (node (lf 3162371) (lf 130851816538132) (lf 3162371) (lf 3162371))) (node (node (lf 12282159239) (lf 7084261372214724771856) (lf 12282159239) (lf 12282159239)) (node (lf 4228309023) (lf 7822320301741961707564) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 882806692436803640) (lf 1925351) (lf 1925351)) (node (lf 3293509) (lf 1062950678269722662) (lf 3293509) (lf 3293509))) (node (node (lf 88255274378863047984037892) (lf 9150485859658302554128) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107132035209) (lf 9150485879449511854132) (lf 128107132035209) (lf 128107132035209)) (node (lf 140203773485231) (lf 138005085782132) (lf 140203773485231) (lf 140203773485231)) (node (lf 783715955024183312) (lf 130857454583878) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 1122313) (lf 1135001672419401772) (lf 1122313) (lf 1122313)) (node (lf 335889) (lf 954849988058611742) (lf 335889) (lf 335889)) (node (lf 134704470204565) (lf 9372081032898448162936) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775554745) (lf 1044943974596919308) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9346855575561) (lf 1135019264605519939) (lf 9346855575561) (lf 9346855575561)) (node (lf 11511308769138242388008) (lf 900825483422728232) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 6241820749) (lf 114359612375060) (lf 6241820749) (lf 6241820749)) (node (lf 3326217) (lf 1044942875756363798) (lf 3326217) (lf 3326217))) (node (node (lf 237595) (lf 1143993478645350416) (lf 237595) (lf 237595)) (node (lf 565315) (lf 6715425586424339398702) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 114362363895876) (lf 15638241445) (lf 15638241445)) (node (lf 3359063) (lf 7305793459875714990136) (lf 3359063) (lf 3359063))) (node (node (lf 127005875364007) (lf 9371954874934276915216) (lf 127005875364007) (lf 127005875364007)) (node (lf 1495245658989871116) (lf 9298023804341949300790) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 68727329415221) (lf 7305577260705321746440) (lf 68727329415221) (lf 68727329415221)) (node (lf 1008895936393117712) (lf 135255500439640) (lf 1008895936393117712) (lf 1008895936393117712)))))))
set_option maxRecDepth 524288 in
private def p27272 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x45128a6c2cb0411452e1bb82fea2930aec3cc873d03f1451e1838208a28b15e42d751358b2642da88cd1190ba50a961bf8031072e445c23491351e8e0a9475e514389523b9a8a0c1771d7942be233846b1e5e42bc75e513fa0461c8a89ec22d066542e685c875aa277066c0a351398b320e2432a867d07823d1c1e78f2f226f00c488b513580620e5c88b84651e8e15ec8715129a2523d020fcc1cd0b2607e2899c59b059144c63df912f8f3a14fa860d0c1011d44b612281f6a1a73ce479f805b1e92434c89551299e7244a478c805b011e1bfc3aa876d219544a679c805b1e7e023c37f87550eda44ac7a4859b03a244a477382d7041144ae1c0858f091a0ec2894cf3900b63cfc04786ff0eaa1db41c0848f0759449e027817ca24b1d8c3db91238dea0232890d03d0ec9447e3aa876ca23b1e6439e511b8ace17aa888c02d222144662b3862ca22f0dfc2b9911588ce0e5a889c6ff0eaa1db41d7511182d23af2887c381075943c607e81031d2a4374126824721e2104c2048239086e0d1c29681c889670e043b483ac896312c427084b2a21b1164257510b8bde161c2b7510982ea3af2883c19721b9054e1c083b102a60acc3b451058b1e125c1d851038f321bf2170c5a300de0f0216fc2df063e0b82880c459090d43fe2bd86830b651eb602e80a100151ce639c87078f5a1c1a87ec1cd042e07dc85f808ca1f7073408e82b903f2055439d82b38f4a1c42157c2b3062e0aba87cc531076a12aa81dc07b207541261b89048a0ff15f42d646c18d821b543658b328d832cac3608b2c8c6f137426b836d0d6918c6327907e8bb70fb421c45598c6e156431845d98bb6155c2ec46b7863a0c5435b50f78c06181461650f588f213ca879c5b90bd543c605180d0a1df17bc31750ed86d60b62873cf9521ce3fa2875c55521d3155c2f550e78cf23fca3e0c5830f81439605180faa1c717bc319420b8b4a082a870c367209d1ed61c3850b0a1a0ea23a3c7b50e8d089e11c8241044e034a86fc6650cc60b5c25650dd8146034a86dc1890306034a86cc45b0bf51ea63dc87a8a1af074c1138026a1ab0ebc869d0b3011d42de02d90b6a1a3091407250cf857607e2866c01b0add432e2c983aea0a3414419943af87020eba864c38100ce0ec23d5c72f0f4a1eaa863c2850665431618d832d046d430e0e885a10add43060fc90bfa02a1bd285ec52d087142ee03480a6936342ec4da8601136142ee301860513dd1cb6045872d21731ee437b50b787020ebc85ac08b21671d8c3db86f4a163089412847798f6a1de22fac56f0d2e17d427950af809e0e9a856c5950b5d42ae005872b0f6e1b7a854c37f0729429e3db8762a14b0aec57841df8396077a3a4c6970be213ca39ac2fb0e6a1edc3a440a7844a029c07d50a38c561a9a29ac15d0a6a06b206dc53b06e61ada06bc0d7001e036a850c5130732105a84fc6950a66197c35a509d86d2426e34a86450d691aa631386170add134634a83690a5e1ad42ce83490a1e1aa42dc908a880714bc84b43fd87fa134420150998d26145430e86aaa12f1a541b486b6893b127484ac6ef0e49424e8498c3d0d7a30ea849c6c921231b4c63e508f8a321aa2846c3f30d3214dc2ee86b70642170a845c6930d4e1aa42f785810add42260e780430b120a8c0f55087809e0e8a371c00b0dc61b82832c6950c8a1ad427085fa800f001c0009064a10b0dc483650838afa0e82840c57f0b610b260e882c9041141fe1b686b288f707442d3820688ef11dc23d84f2a0fb07442cd8206a0f7029c12380faa0f315ec2d75077851a0cca83ac513083541ce1c483d30b320f02838c28505b51e2e833874a8dcf1b9c3c584caa0df2d9c52d80b5144941b634a86b8a0d71e943a64743870e1d0a678c387039e014401347438752110c1d34709800a00043a144a38f721c22213c421084e128c2794cef99e233bc27950698b1601441d2420383a2080a81ac469000a000481a4743826a1d0c26550678f721cb2399c48b09951bb63768732815306240545035899640d43c487b901661c240995065899640c41cb50638f4a1e2a390c1d10e41418628683ed088a105a82cc42b20b11c86104859b0b4e0f920a1c1430e41417e0e88208a0bb166c104505b8d2a1ada82cc42904ad415e2d28208a0ab02a4013505383a2082a828c5f70add050e3e3879a827304e40a18026a09f089412b504d8a26120a825c5130911412634a85370bd21ada823c1d10b4e082a822c50d089e105a821c7a50e1540be2f7862c8e8740bc38446f38de61d0a820c50f069e40fe34986a8a07b1ee43ad503b8b4e082281cc79b0eff1f1c3bf4783a0461e72377c6ef0f0540b68168aab037a283a816c1b5205940de3af87990e6140d60038001072640ce26590318eb640be3dc87888e831d043da8718a05b06bc52946b38d2a1aca815c28104d626723e0c5b90ba916de11282528b6b16d42aa85b68de31bc43e050298b3a1992813c1d303aa0cca812c2250479408e3df8716a0430e2c1c684f2a03f12e422b8472a03b03340f1823e853b0a7480c501b850a4066112834b0665405e0bf8509032140563db8734a027047c013501188b212123dec7bf0f791e863e387208e4f1e8439347c58f8e1f1238ec34b04711bc6378871c96cf40445b380b31325404605880b913cd) (q (ReplayFast.packedGroup 6 0x600081ab08f10006099866b1e72016c79f80010d021a0c7a486b91e8d0006791821f1e463cfc79c80010a92151c12380811e91091e15b813283330e1c0259106826709fc79c805b000215c42a3807f1a5e34b408181051d2a39940518f3f08223c8c8578f1903a2166c1648207041216cc773824b048e0b1c1f1848f06660e1c0258199026510460008f3902063a540828e651e7e028c02d85710a92151c03f8d2f1a5a02047a4859709663c640e88207041216cc12382d7059e0f8c7738199070e012c2478133a1e2009c0d0811b02a5020602d912b091a19d43b587630f321edc3d886f50c86023415e90c080030004099841101021c2c79c8599042a455c78c470b8d023d243418f471e7e19ac35cd12b091a152e3b187b70f0e132c2359140882345ac099440987da10f21cac1cd219d0bf615d82b922863d22099c1031d2a04cc79c81ab886a3d12099c00102661a047a4805b03563c6489281a982e23b9a099c1051cca040c74a80a3000219ac6978d2d1e460adc7a481330486104479c85990812152c78c81d1041206a415a837505fa1d2c3dc875b1e7e0e54219843122723cba2a5c0590b2243f20d4c4111e7216640998001056e040c74a81d10412092c12381d1020a399420481031d2a06a47738057011a1bdc3dc875b21e506a60e881051cca040c74a80a3000219ac07e8d2f1a5a06a41668f3f066610cc21881992272072479781690a7a0e5475e875b08d21ee43c484cc8823000415b8f491e46016c0d5911f1e3245243b5413380020adc7a48f23020a39940818e950cd603f487281a91dce015c15e81331e72102404686fd0f321d3c14082fc8267015c0828e6502063a5407e81ab02663c6215bcf23020a39940818e95014603f433e8f3f1e8e0ddc20882b706ce0df40cc8345068e035c068804b008e3cbc75e84670532412c57342b781fa0ada208c5971a5e34b457f885b10be16ac136827915b22b347a18f45044a08d42dc824f20a10ade0da90e485271cfc3aa876d0762123c79f41a3832e034a099c5930702073415f8497220a1dac3b487990f4a1cf438881fb02ae090c0d090e4800f16bc2da857d07c5001608e8154800309fc07e8d2f1a5a34ac8898f490a963ce41c485990822016402b8055020a3c647738e951cca074416480a31e463cfc0d490e50496093421884330d7244e479783950ebe1d6c3ae87990f721e943a787890e16000475e80472025000633a8005000211a40038133026a13340c582930a7a13f40e4819306ea1c5c17e87bf056e18fc39181a3158d11e60818e948823152c79c81051cca41e4204c599071234bc6968029006200b47978ebd0afa0f3c1d283a7082210241e084790e6541e62a590791e7144e61c4857d00960f3c1d283a70822009c22e84f2a0f302348ae8f2f0b321bdc3dc8f3f0eb6445c83c8f46a1e7028c2cc83891e7e0e54797804b079e009c1e0843308c212ba2a5cf4321e6152a892c381057e44140fc911da23a1daa2a5d1131e92016c892911e8357074402d83ab01fa34bc6968103020a3a5473280a3223e1d8c3db86f5227200a4018802d1e5e3af41c3854b032e009c2088409024613cc0d590f121c944e602d808ca23f163c1d751138b2e45147a15111871215e402583cf220f104c1d250f3820a3994018802d1e5e3af4209854aa1a7128427947338a6213ca259c733000612cc860d1111dcd12ce02c82b9091e055438887a5096542be399802d22811cce02c8641a24a432a1cac03106fe04147328395072e0fdc2348ebd0a97011c07e8103220e3a521d6c197008e034a0b6d11f0759023e7a090af011e45b42b891590c82023c2a58f19042e3c8c79c8f4900b215242a38f3f225612343b587630f321edc3d886f50e663d2402c82bf02da3b9a399cf3f0ce2190a320c57122cd152e2b882d58b3616ba047c54b0a92151c16a866b1e861ccc7a491131e3201648608f230d06434c7a383890b32023c2b986ff0dfa3cbc3aa8799079e1ecc39e83c103ee122c12186410d5a43cc7a250c180b20aec860511385aa444c8a38f22a2270b5404886fd0f321d3c2cd81d122a619ac8aa473385aa19ac2b885970cfa3cfc7a3857301223cbc37f87550f1e444c79c83cf0e65444e16a80910a8e44e478c8059222544e679f80910dfe1d543b691391e72016c1d7516f8c8a15ba8a7c05b225543562f9833285ab3d0c8a790d4859f0b3c16a8332a2d3151c85b50d59e72016c2a390d4a15f3d04857916922db087c7919147042a3c628a3c1d10b36451a8b5c21f1e4545a67a191450b2a3d128b3c5970b5d45961e791638afa16c28b0c3cf0afa457e2cc85b0a2bb16641e7907ea2b742e404451598b3216ba0b6c089005a05b475e51298eca432a88ac01f01b142be7a08f430af244a479f914f0cd6445479186831e8e456478c8059011e1bdc37f87b90eaa1d6c3c790aea2b316648abc1d1228d44568a7866b1e7e15e404886f70dfe1bf43dc87550f321d6c3c7873d22ae3c640e68059215e3d1c33e90cf1e9142be2cc8733079e3cbc1bf803122291cce1c483c1215e1cca8abc59903a2455c10450af88ca42ba8abd14f01221bf43cc874f0cd60ad48aac37705f944e60e880910dee1ee43ad859922720822867c591219d454e15a8208a2a316e42eb4091811e0004048514f8b32) (ReplayFast.packedGroup 6 0x1c3607f808a841701dc0e882d704151c0e016808c81e303c401346fd8a161512370c48f076111c623886b9a2621dda321c5a5229917b62dd84f28b2317a4842443f894e434a219c43309e510ee1c4807909520f02208c103010d00067a080010af23d0a1cac06321f5002600480e4856f166415b40078af616c2000cf41000e166400083c30b610a9610f9154800f3ce400080071e7e0f2438b40079e723d040008f3f0792382c79182a50b36001a152cf4100023cfc1e28f2f0786458a003c0071e3107ee1f684f282af10ec271843e8267085c15d8735072902063db8702800f1044109859300ce123c87d910880071d343d286fa80033d040008053000e01ec03c806f00ea3c647738e0b1d2a073435c80810cd61a043418f3f1e923d1c15f8591092217b432187af0f661e943aa873b0df61c4c0fd815502ae000c06f808881031ae403a8e9500de382c03c8ee700f63c640298f3f042a040c0998091057e1bdc37e8f490f721e643ad873d05fa151c15280808d7301ec78c80751d2a01bc70580791dce014c7918217057204ce0e68103048a024485f81f4800f0004099817b000d152e08e8469007604d2003cf41000e000223cc46b09950bf60e68215225908262968544835317bc33140079e72082478c85931c1604cc003866b0d021a0c79f8f491e8e453c24685ed0ed61e643d88643057e06a2003c13302e2082478c813300a63b9c79c859307023cfc24783b10ed21e9438881771d7a04740aa82bf1e92165c0034209826601dc7738e0b1e72082433586810d063cfc7a48f47091e152c8a741339e7204cc0368f190b263c8c0358ee705720e04029875e82db123c0b6424b8af24542123c29908da04d2099ce0b1e72014c09980771e3205a479182171d7a06ae01686408267382c7918f3900a63b9c0998f3f091e05b40d58f1882db0e040b641339e723b9c7058f231e7e123c10f81328413166c003416d842e05b20d5c07308f105b62c9824b012d04ce1c08053012205b437f4097857207e2000cf410002382c04b813302f605bc2cc838907ae0f042458ee71e7e3c8c07e809d048e0114020803f1e5e3af473281ab206a19ac2d9857b04110a4e031859121f504ce0008e0b1e82025c0bd816f1e463ce40998ee7048e3cfc247806507ba3cbc0d59108848f0ad415c86e0826704cc20842099d7a3c8c7a382af0cf20a4a099cf2301fa019404e8013008a01047978ebd026619ac3b18f3f1e32123c2cd8209056a1e1a099c0fd013a010475e80451e5e004c03283811e7e123c0998f19057206ae33d87868267166c10485b3056a15c409940978002382c7a081ab02f616641c483d70782025c2548f491e7e3c8c123866b091605ac0b18ebd09663c6417e859111661e348b18f2e8967074481d4097848e16641eb817507120f0479180971e32122417e86b91375025e1c483c11d7a3cfc2988d2d03a2081c81d836b0caa0b742578327051613a422c8097013a276402284691e5d025e04b811102164152244c65505bd091e123848902e63c8a244c59907120f5c1e0824709523d2479f867522ba16cc797857b1e8e119c624816b2201091e0bd8f231dce0f5c1238f1905721c32123cf230b320e241eb83c1048e16cc797857b1e8e3cfc33c8467189205d488041ab8002382c7a08f39035619ac24486810d063cfc7a48f47091a17b4259858f07020194882876b0f321ec432182b5057e1b8678c81d120b912260b786e0890f121c26c84888f1b11a401d84cb0f121e343dc87990eb61ec41cb85490c851eb61a382368dc33ce477386e11e7e123c79183dd1e5e019433589ad1e320ae43d649ad8dc23ce47738f3f091e0f7479785a900ca19ac0e88209056a1eb68848787823a11a40aa84cb0e261d543c746e19dce3ce43708f190ec73c8c15c859300ca0e043afcf3f091e0ec43b487a50e22055408e91088dc3166c0e882091dce3ce479f848f0e9e276c773859b03a2082415a86e08e9f195425846e180ca0e040ba811102163cfc75e8e651d2a123c08e803302aa1c3c38887b90f4a1b843b487ad0aa20ec238bc17b1c1506ae7a080011c1605ec0d546eba242445a259c1731dcd0e9e2c98067039a0e0405082450f5a1bac37486e10eaa1e643dc876d0e7a1c141d881fb02a20382163c387074d092e88e83b083573c8c0d58571058e3cfc16a8f190cf6084c12542c79e4616cc2cd8f1904260b1a0d5c411035639947918f390702052403284b31e32164c15c870d07ba3cfc797848f006e0ec43b287b90eb6445c7a3857b0b5e165c7a482df096219d4604470d9e461ae404e897313be26ec02082f305ea26b44e48285068a0aa235ccf191e46042c74a8213048a2bc456d90ed06d60c9c12841ab9e463ce40d586b904263c62385c75b0f72019c89446b9882212ce79c8f3f0b36074410482b5048e3cbc1c08065091e04cc884429385322f7a0d5cf2303560a4c208c16f1dcd0b1e1638b131e7e3d2433c85971e8e0ade2bd85b285273c642c980671e460e0415c829303f106ae0e8859b041206ac77382d71e920b1c15b824a858f2c4c15bc6751e7d092e04d897a848f166c1ee907e835701942cd81d104120ad401f8381022202740ba83dd1e7e3af4797848f026700ec234811d072e05543ac808f8f6e1c32000cf410002023a040d15d1e5d))) (q (q (ReplayFast.packedGroup 6 0x46362c580510751462e118896aa31314dc8c2518788523f9a8c2c36d0d691c3601580550e19460e0828090a3030144163517f875e3f9a8bec3f7215145ee2bb82fea2ef15f41ec9176a2f30144898517780961e523c8c031216d0ffe1ff84338ee21e42218c431086545d62bf9173854207aa8b1c29722c545c602e80871ca545b61fb916b8aee42a28b1c57503c145761e383aea2b3051415643ef87de170a3c5c78b05f5455e2349132a1ff16641e790fea29f453c8aad1531f95453e2be914ea2a7017472983cb2005453e80183c300ba394c1e4915f1fcd45361e49002a2930f4c2d85147879e0e928a1d1172005450618685aea27342cc0445083a1063df288fc0350462077a889c03b052a0782844c58903d5415e26b84aea0ab0d2c8124f49828a4042399c79320190e9e2bf81e880bb0e9c02e46ed88b21cca20fc03d0aee0bfc14a87610dda07821d3c1171fed0bfe234839680bb05bc02e41d78f160bfa02ec1d71d2200fc02e8fe700de447c8054153807e027202ecf1502a63acc0eb8e91007e400c1d3805d1e923df202ec05d007e164c80590550eda1cfc20f5055891e0ec41e28ff71f9615f43ca441fa1be107a0a9c1d71d2200fc78a900300d202741e191131efa018c82a8fe7091e164c1d887650eda40f439f90df1f4a05e4771811d02a60684872824303ee08347aa900b21120f7480790571f95444e03487b92019075e80181d71d660e9c88951338aee077c81b8396a22701a4055809d008a010c7e58f55047608c48898acf0432107a889c3c5222541561eb900a874f3fdc1ef900a83af415478a81751dc6047401981751dc6107c04a809907860404050805d1bc637840eb8f5520160f5c8988fe7074e3df2898c59b0afe44b682f820703d61d8c0f4511d8b1607aa82ad055223942ae190823ca0ab05ec78a811d0202028402e90031f4a075c7aa8043013a01bc0368fe71efa084c82a41d7806602ac0eb81cb043208c414a823b0fb642ac0ed512987be16c2892c58b03d13d0608e8f4102a94486370848f0dcf1b9c3b4474d823a028401983810e9a1b8288fc3d7013944760ba8ee2a227444c7fb50558b2605ec0b781751f4a3c5482a8ee2a22710ac7f3441f82f63e9220cc41909b6107a867c03b219d414e12685a120a51ee612687b88dc30194370510b8c2215ba884c71f0325441e3a8879ca20b08b42b7510187da0fd40d150fd8c4a188c1d450fb89ce13c421c50f588fe0ea2879c55f0ba543c629c81aca1bf084c04b50d98b2a4512869c4690995433e2348392a19715ec2cb867d0b5d43061f68414a15f0db419950a38a1e1a8a84fc5830751423e2858482a10f142c2795083a14e34b283fc5b90ead41ee2b98396a0f309140fb5069808a41762be83a48e73091439c50578076445a82ac48f07293cbe15c8f2ea0a310f41f6904b814a034a823c9bb02a2276a0d4c5970cfa06a281dc59522c51efe3df8f26a06b151c854503187da105a80dc59304260e52809c72909a93d26036809c9e8f01bc3d14f458b3616c27a1c52f0a890fc61f880a89a53349c69484f29e830acc0054f3f8af216c279cc59f07813cbe69681f9a23a07e2791c5790b593c6634685ef0d1539967328d2c9dcf160c1d24ebd89c213a421c4e959a5a164c1228e648e73039439c81f69ccb1db43e3c73f03ed1efe1098f1c8f731684103479989ae1e623dbc52d0bb51ebe821800a8f4f169c1e047a38b320f023ccc4db08710e9e08083a68f2f169486f415380ca054a099c059026505b6033816c8f2b0e1c3d747938b2a16c217ec05905f91d5e1c3910a8eab0e04882409780ce025a268c6932145100e2688402832305fc0c841a78302069a34ec68f0d3907760e581dc83b7072c0ed41e1839607820c9c17f032506560bf8194831b05fc0c6418f82fe063a1c9c37f072506960c081a483eb07340fa43b187020ec20fbc1cd03ed1abe34886ae87670e041d947298eae1ca238fc7570e3d1bfe3aa86fe8dd31e64374476b8f321daa3b8c7a70ee11d463df87508dcb1efc372476f8f7e1dba3a9c7c70ea51d163e387448e031ee438046df8f6e1b7a2a9c7a30aa513563cb84d48f231e5426a47538f2213523a8c79309a90c4e3a983128dcb1d44189400b8dca002a36fc6df00151ba6374800a83f3019c0fc42e187120b82705c3c9229d34be34b90d89a5b019c86546b78a5e1ada29ac1850a6934ae349908e98930e1c8434c09870e420a164c07705912f7e2cd9080962701cc83d4127830e049a2fdc6970bf51ac634a86b08d6b1a5435a420783a2081a102c1d10409067e0c1819e83d7073c0f541e7839e079a0f4c1cf03d10e8e1c383a287530e1c1d445c38d32170a353c6930d4d1a9634986a48d471a4c35143c187120f02147c1d5051d118e1c68462835b06140d646ab8d261aaa1d2c38707490e861c383a08eb701dc3ad4af18a6e164221dc5a3087526b603b913291670db484f40db8d2a036a3d9c07b208d1ec61c390688f5f10341d247a588b212aa120c3f509e508ee11d831904811e3688b903109991e1e05080e48eef16e42e941998b0606623b1c36b20351cfe3aa873e8ebf0fb420d475b83a20b5c82b474d8dc61d9239ac1d105961694102464383a2190a38bc7bf0eed1c4e0d081c88dc30e04370471188fa43d21cbc37f072d) (ReplayFast.packedGroup 6 0x42e404551c7865213b432191b30bf546de0c48185236d46d68da8ddaa38b33441188d36a387470c1228d56a38713c427384df09da33ba8e0c189030a111c07d51bd830e06248de51bfa17e022a8dec1e9039e156c01351bba376083410d8c8aa377348410a8c88a37334cc1068d50a36b0c6c196823d236a061c0c48cd11aaa46e401381cf1a6e08c4106884ea3730c6c196823d236a355466883870712363c6d280370b26019c8dc8d37046215dc10681df0e5636dc80a9079085a33b28dcc55b03d146de08680faa36b061c0c481d1004e156c66891b503d234da8dac55b0b4236dc6e591b5043616c41ef8ca4a36b08c442844d18a2a0d3c26846e7891a1b9c89551b38546079a8d8c0b9032546be26084c313bd46b62c18581090146ae34c85bf8b7e13ca8d4c1d303a209428d3c5230d2205fc27e8750a34b1864314856ea34713f48cf51a189d2138c257519f868202c40c9519d8a461494555519b8a2e18748ccc3550d4d448e28e9122a32f159c31a42598c9a14cc35a425584b20c8412a51958a62056c25751938c9a2bc28c8c52f230f0dc482d51818c061814625517f8b4a0812093c461024d45d61df85daa2e30d2481f515589b212ba8a9c4b302ad453e21d87a705b545362999096a28f16140f4511b8ac2446a8a1c6950dd944e629b9096a263193c35a512386aa40fa876c61f0d4d42ce2c091508dd307f487645538dd2154a7f3c50f06a614bc1b6903f0d6a416c2e38fe6817b031405e5083844a03ac2f4837104ad02f605e8026a1030a14156507b8c3a403a829c583058d40ce14d86f38de61df2807c353201b143c353500b828a1212801c7470e493fde2d082049fcf16748454fcb8e3e1df27d2c45909590b0e0f782c29efb0c9c11c4f5588b21202797cf2f07f50cee19d84ff01723d1e09881949e5f1dc438d4f15846e08a42e94ee7890a12040278ee69dc7052431c82dc9d6715fc0f34e9180b20f242c9808d21660ec2729c577223d378e234803b20660e5a3dcc57f008607a23c5c219223d1cee1eb8f468c83458c14b878a88230154208419d808e051c0c1819d09e505662c981f6823f447c082872c812f151c0fb405d80e6414a004c009201a10d408f805d1ca6025c7aa802f201a00241248f7d00b2056489186411fcd1cce29786b48c831cec08fc009201a01747298435229a3f9a04bd00d012e0f0c80585952101025e8068009012e10d47f3409780ba394c04b8ee3005a403400482491efa01640ac8640814711b483d4097a016403404b805d1ca600241248f7d00b2056402691750e66047c39d86f50146023239dd00d0012092484140a3806200ac7e58e91014633c204bc09720151cce806800904923df478a81591e5e3e9204bd00d001209247be80751fce01c478a800d02b215fc0f582910e663e9404b82b90e7641ac17d866b21591cce006857f03d6403418690ac82b30024806824902b23df2124c0730f71056602e82151ca50026801805d1ca63fdc124800902b23df4806817702d23e9478a816d230d0926124915488fb02840fa80e102961b8a124c2491d22402c8bb8ff68493402c759805d1ca603fc01581591efa0154801847d1fce164c1e4873322720922399c57d0e6511f62be8009009e451c1f680090afa013c1e782c708fa451c80680ab0852106a2f9c02d07960bfa2e0c58b00a207a2043c29503b500267fb8ee300ba394c0048fa502b23df410b802d1d6601548068103010e1bd480a90790b26461a004cee30012402a152c58b230100260ac8f7d00ba394c0048f55042200b47598055054a453c04642a5a29e1bd485386f7207a05647be82a51a5a3f9a152d00300ba394c01682a50ae215f42e042a5a01a165485685b10d060f3c80791171f95002675981591efa091402e8e53020608542bf802d00aa021c37b86f5202a020483c854f2006002415245c185fe3f2a152c4a300ba394c01681591efa073475980550dc60284748804903d60a44151813508d6403a0d1c04d22e9056680581591f9615f480685a10b620f647fb4159a01601747298eb302060154806803102b2403c0d18fa5054a3d5410d80870dee40f480183cb222d0a962d0857f215a0c1c186905f001a07aa0d1c05d1ca600c410f91710dee40f483391631eaa2f7c1e1914282b30174729803102b2402c759810300aa454c04486f70df640f4833906b00ba394c80682d31f4a087c2d091530af600c41c790ad0b6219ac0be82a7054a3d5415a857720be12cc88f90a9002e00341f18e9107ee04540d142d38af61a0c8564159a01a168403b815920bd0b362f9828e8493017472980550491056602e8e53201626b47d2821f00ee3acc081900d0b4201546f18de1056a05641668f550afe44c401490ad010e19ac37d906b05f50b3602e8e5300aa00bc04386f70dea1bec83390a720d6078417d85470ae215dc3358fcb0b5a09261e783c322fd056616682d3201a16846f18de102b20ccc12485c10bd645e629b86b482b3056415a805d1ca6402c4d68fa5043e3acc0818055201a45e47e58031010e1bec83581691dc60a64807857b215a19ac152517986320a4480589ad1f4a01dc0e88de31bc20e1c2be91791eaa0a5c14a900f1dc6013c23f913b004e0fc41d4513b808e44ea153c04d0b120a9c0f5518f80960e8a3c8c1030f21)) (q (ReplayFast.packedGroup 6 0x1f643ee81f7004e1cdc02290671ca635fa3f1cd4b198a0014196818706360c8c0c4825119ca09143f187df004e010c11b800104622602390c3ab239d00160028c990e42366467891d309e2139c21b8439226a44ac1248d4aa26b001439091c9193144ae10a913499e3061c0c4808f19e20be288bc08b0dee40f48b490a89a1334e46ba81a31a11440e30885faa16b15e41c485b92186169c27884df065213b4259916521b2192420b85fb0c22174a83ec1d11a4541166d783cb1afd348e2bc832909da16e486c856f0d061a042fd4721800a1c842cc81db0af20e24278832d0636137c69184171b7616e42eb85d3046e073c2b790d91bb718443534d23a2c21c860028db283cf10ac674400583ce00146e74643843e35b20f3c1e7000a13c427386430b321102321c1e7000a076c2bc91491d650be601580311979079e0c4818706360cb40f3823719e2076c2bc800503060c8c0c2810f01f6094c2cd8bdf08921c842d741e783b615e4002832d0646079c17c84430c86474469191c08c8700140ed82f9088615e419683230c86348e7a282528c8700140f382f9088647043218ddb20fa470c691896c9d6713c427384409bb7111c17c4d23842a087c8dd85b51d660c2c69f464385f2111c321826b0e6309844c346438c86260217cc1db0636137c2ec82f90d4d190e13b899a85f3076c2bc85d70abe0c6c0c18323030a0be43218731021e0df46ed48658436087c69147318d0616ba321c1db0af2175c2af81e7000a0cb419182570c86085410f82070b5e1a0c69f4643865a0014191825703b615e42eb855f0636081c2d791c30d062b2c1be827715b10be60ed85790bae157c2d841e7800a32a2030c6830d4d00160ed800500c215e40f39150811f00bc0158cb680c3076c0028de5199a32846c5802b020a01840478d331ca615dc39891030c86047c386805b05f1190e1e390b4811f32848eb808f00b6015417ccda1086a33a2047c58522a20fdc0308de51b16022c37b903d2152151c21490b71b4101862dc82150436087c6a88d331ada07442d08585237a471c00a856e800b0cb40c3831b031208dc67891d700c20be46668d8b005604146df8865042a087c3218d511ada375c2d0824920be0b2467482b51a32015424880890dee1bd481e808f222e00146e982a71a0521968eb8189030e33c46c5837f020a00ac82284291b42016c432808b04861bd421680810f0e33a2822cdbf1bae411485ac4291b41411602d90b51c15190e10a821f1aa2190c6b648658056016c04586f50102429c37b842d19d242dc8878d2d0142038c2a88d510dc6082c0a68d1885f316540ed85b906360cb411b8585039e139c19184df05f2219435a845117be110c2e986a70c22187c2b7801503d521962ca85850b5d114619683230bd610b412842f98b2a076c18d832d046e16142d7859503b616e418d832d046e16140c4818719e213c40c1832309be0614340867d06fa1a9c2e985b1208a11440e441e78b2a079a030c1db0b720c6c19682370b0a475c0c4818719e2073c19184df09da324465085950852325464e82f9004e15bc0268c85090616bc234866b00c2322c03388650d020df4646837704262c0a432cc9d192a1b9c65740618cd6327464a905f049219246418caf00c21b9a17ccc9d085232542ca8189030e33c4648858506360c8c26f84ed002a2194645905f03d616bc1248303052219ac6418c8d00c20be433e837d090232b41bb846711a50be664682b5193a325427384ed195e12ac246912b10ce1da413e906b05f1219600a8c9d192a16542c284e709da16bc0f58865195e12ac246886704fa084c46b830b1919219664e8c9109be13b4340867d191a1204656821308ce21928ecc67b06ee23828ebc189030e33c421491d5192a32441e28c9ca3ab47541e383cb1b3947566bd83c91b0937962c18de4a3a7041466251d18206041465851cf89e2139c21b4de5881645426adcde50b4216746ad4de59bca16946ab51cd8b72430a8dac5832367102c1d251838d0216ba87fc4670dcd376e22481c896bb085c0464a558c3a1a9a390c72103922626183837c83cf110c2d841dba36a0c6c196823d09e2137c66881db083a363c0f38ca5008647141cd89891b6e28861ef8dca9313369452a8ced1b6e060c08690cf131228840598b5c94ab36940808a551bb6433e1e28dc29bb7045c4c44a5581ba43ea1cdcddb085236da0f3c31b065a08f48da81db1b1e3344014839b1a6e01346e58d8f073634dc0f38a5516bf0f2c6e141e78afe085410f81e71aaa35c42cd91cd20bd29566c7839b1a6e15fc68391cf0dee1bd437d903d214e41ac0518ddd14aa36946968d550b36079c8d9905f052235c417bc2b506ee0bda52acd071b1e060c26f84ed1b86120c86784691b6e0f4c5af80b914a90e6e10d8e530e62440c8c18411078e43fa0edccd100520144022804f238a34dc6528d070436076c1cd91cf9b86460c20883c921ff33b46d2842b1b6d0e6e10d86f720ce077c04385751b9635c46ee8dc3073643fc6d2439b87922b3a0edc045194a04140288d370436013c6838029073a0e6c8e786f70dea419c85381df03b6021c2ba82911b9635c46ee83cf1b4a1a0c6e18e0b0c6617bc6f051cf8786024205dc0a1020202ea8e6c3030b5d472e85f870ca39336641e48daea173) (ReplayFast.packedGroup 6 0xe9e0a58d8f0b6600346db832d06360e9c2088115047a2b3c89291c4882316cc2a7807319da104465283a70296363c6db873f19a203fc4b9454f882232941d3814b1b1e16cc6db8d550e9a33b4087807500e21cfc6d28d1d19a200ac2a7474d9aaa104465283a70296363c2d98db70e9a347403c8da50b261db439f8cd1005603fc85b476d9b6e045466891cb05f91d3606e84110b660524370c39b00f9038607086f488230e9c0c285b300a636dc27384ed00d201b4037806b022e33b46aa8da51a3a370c2568593091e1b8455689db0eda037c3e343a78296363c2d980531b6e0e9c652806900da01bc035811719da35546d28d1d0e7e370c0ba81cd0b2633443a68d06874f372c0a58d8f0b6600346db9177065a0c6c11e821b074e34da0a5c5b300a60034208899d00e601b46768ca502061e4410d821f1b9634dc6b8857f029607aa3c8c5b3133a01b4652803100e633b4081841100a60034196831b0306062404586f7207a419c3c885472152372c1fb8bdf1a6e08e40ef80d923891e462d9899d00f636940398ced082201b43c88ca4933b10442d98b5f194a00c44ce8d55194a36945d28dc2933b35545af8ca5042a00c420885b300a636dc196832300ea01e467682511a3a0914081808b133a1bd408a80e1014233425d2c21500a6164c7488d1d00e233b408191bf05f92d7e6aa84110b660cb4273832309da01a4037806b19da09446d28d1d1b8612b4122848f174929f60ba8d06882329f45af8ca483eb085412282b9082242fc0fa4a7d8b6601bc8678da48b6716cc6e54861930602e44d7473f8096103486d45b39b6e076c2d98153194916ce6db81db22ee363c0c280310b66355402c8215073636941e385931a5a29f485b876d01fa1cfc0fb824301be439467645b39b6e0cb4191859b040e41642cd905f03a236dc0ed91771b1e36941e3811510c2086c10f8d371ae201242bf81eb060616ca430c32d030e0c6c0c4897310c2009c024823904f22b3a658cca50792370a385c70b22d5054e08981529903061c0c481d100f6009a396c577007a1cb40ef454f9d22370a0a5c03103460a8c6838ddd22b6028a070c1cd010240540fb81f501c2153c0a586de975b14a40d34b67a24a34da360c6c1160d28b610a8d5688f701ec23d47af96ce25523b5c2151aa11cf603784388767087c69f4201994a32a465080050402320c39c8071190e01cc6458075192a323486f873d0ed6164c02983b3091e327239cc01b003a16546914201994200141008c9500f601e419180dd065a09446458245175a07346438c810142014c006831b194a1ce42bc8a2d046e1ebc0f54bad990e322c1918329191a2b5e16c821305722b5a3d7c29109be13b40d182a3193a32142428cad08d60474019888f026b1ebc09a4a2d874e46ec5654739845e2eb2100cc9d0756037427884e708721ce46458201048632a4652800500ee00747fb8ca10b72168419183290af241f486c90c30c920b72100c0050e72322c03b8c87091e3204050816d00a628b41008ca501ca1c1c3b3910f07863cfc6504bad8462451c6444a2d9942060c27384ed0756001403b84ad190e123c516816d13423204196831b0896111c5ef8bad046e02e459b47398756037400281ed00fa1ce4109817119191ce60028593190202840b680530e711fe632684aa82db1fe40b68101020632020b6c7f9000a33c46408cb100ea01cc0388cc1197232d410a91651976331c1e4816ca2cb42d46638e91891e3a4285ac02d02ee32ca678c7f9020a33c4641501b8b260eca678c1050ff2337e64c842d1951336634091668ff30014035806d00de01a466c87f919e2123c0bd8175216a040466f8cdd2036335a85accbb1972406c65943958b260e52678ccc10202338266cccb5020233623fcccc70202339a39bc583008a0f6c8d94005800a1fe46de87368ff342d4666832d0636073c00981d1046e34cc8dc823119e11cde85a8d8b22ca45a466680050e6e10b46748101065a061c18d84df09da062408b81751b7e120c68184690ff209cc013898d008608da8b4d0b5199a001439b842d19d2040408b90b5199a00141968187063606243eb8027008608dc8c58d32a2cb373c85ac737000a076c278832d09ce0c8c2bc83df0b6216542cd859904a646dc220473783b61cdc6dd8db3049213c427390b5087145261c48436a26b010c8de47e38fc632f288fc4f109ce137c2768cc1046234a2829cce9048a3542729cd21048a336a6dec18703120e1c02280268fc708c46924737800a061c0c487371b320e243f181cf0086009a3f1c7e31a963314002832d06360c8c11b800104620834085825119ca091456547e38e6e366466287dd19ca04043f147dd865a0c8c0c4818501f610d412947379a96331400281db09e20cb418d84e7031206141d580670b261f7407e810119ca03ec21b85e7048616e489a8237000208340fb87370e7a419c3b58e53223e34b46d98d7f0ae215d41e185ad008a414c2ea861d1b7944d62c98067008644d40fb873d0ed634b41e1809ca26b084c0bd8d668fbb1f741d5800509e2139c085843899e3061c0c4884f10a2009a3eecd4b000a076c0c38189030a1f8c07d82430fba073c2c28043004e1f5c109827d03d6359c18487ec8fbb164c0338cc5000a0cb40c3831b031208dc0008231041a)))) (q (q (q (ReplayFast.packedGroup 6 0x40f48be80d8859303f41cb8db280ff015c01a8187030606241c3804b0826066406c90db045e08cc07e8d33005e01fc6a881d11902009c6d0805300ee022c68c86f70dea419c85381df0eaa15d46e78dd71ab60b2203fc02f01fa01fc02c808b0dee1bd4833901503be151c6e782fd19d2042421a83e68767040c67242dd99b6455c67342318206335a0edc0a31a7234f469d85b90bde1604861414d8312061402d805900aa351c670824d01f5046611780d881cb103c2098d7e81c708cc06c407d805242da038cdcf00e210b46d9407180e201f46d0408fa116139c19186b480fb0014029816d00ae3334674802b0232022c37a901500fa346403b8d510b260bf203ec03519d2333400281191b9e16e40b6805300ae00ac04586f50102429c050808f0b0a01c400d801d00fe0c6c26f81490eaa01f46eb85a121860394121908b0b7213c427385eb0ba610e422186590cae111c82380e281cb046402980570056022c37a80810f0d023e038800500a605b402b832d06460614862808f03b6022c37b86f5214e36841c080e504a201dc6998ccd19d234640e5811f04620284371854714ee05341d842c9a0fe374a0edcda102330f246df40e580e23acc03890fb006a43146f2816d00ae03944b68acb223e1f8c1e3844b15b50396002805302da09846d08d331b160f1c39640e1879a46d2044cce51a2a33146a580890056028412280e08113022c38690b480e3001403a807b00ae414c191800500ea0cb403d825102da01fc4b68119089a2b744b681c10dba2b6202bc03500ae02243b580e50736001403d8057011203941cd80050ed601cc03840e5843634ca038c08909e2139c03884408113015c0ed8ca080e316e402b832909da1dac2d086430592086c6d08ce91a3234cc1c0805b020616141cd8005199a0074006802b0142430c0f581e905420a8c1178d030bf6047439a824301ca1c1438387010dc61d9c37c80bb0aa2457404483f71b160f0c3d8405783b613c418d84e709be15e402b839b000a0804038859705ba0ecc03d80730dd616e486c8f3f0cfa1a9c2e9844308711bae02b839b03b6080416e821f1ae90b76038857919b101c616e81db00ae0e6c100800500ee0ecc39c800500f213c4273807108810b7616e80570736076c100859b0b2a28b216ec05707360014006857903d645042bc80570736001400681eb003a076c10081cf065a0c8c19484ed05ba45141d98073040a095c2dc856f0c2a17ea1d9c21507650e6e024839a80af076c8dd859b00ae322410c8c8d135a1bac86c8ca88dd7076c10c8c8d190e1a0c3408cad195e076c64e8f3f19320f0c1e983d9192a32440328755007a1baa02bc1db2376166c27884e709be13b410d8865135a343402b873d0cd61a0c3408d311a7634f479f83c300020f4c1ec8d2921fe349239ed0d91a7116ce1e9843c882332846a882111a650e6e2c2823303d1076e0b7817507360e9c0bd84e709da10443a683dd07ae12b42d9806d0f22076c39e876c83b701b4002821903b634323c8c06d09e2139c26f84ed000a08640ed8d288edb01b43b680050432076c698476d8312061c03681d1004e123c370c27f0ff916ce27384ed095a1b8410984ed09be120c0c3818919ea35346a385b31a851d361d3857909e2139c049809d00d201bc3c984408dc3084c68744118dc2104239ec1110009104620880938222024c00246e19ad233dc688818709ce137c276818907ba0f5c2418d5f095a358c2d9c469091e242c4838095004d10466888d6909ce13b404e806f095a358c24784110e6e359a208cd6919ee137c27684831abe11a41e28c4487370e6c1d3c00d007e00121cdc17b1ada0e6c1098d508737061c0c481d100da36f40138005071204441cb83e101390e5e20790da83b708cc89a408389e2139c034873c806b36dc01a808314423292041cdc30736369402d80831b1e076c69b803d006a0f0c1cb821b01190e5e01a807f0736020c1f28da51b1e076c69b8577007a0f0c18d84df0dee1bd481e90a7226e0e5c7058ddd08ca37842bd85ef0cfa16ca0edc3a7001a01240ed43a7874e0a9c01a83c31b9636dc6e183d31b4a0f7c652805b074e341c0418d8f08d2104427684df090615fc18d81eb054635c42a78de10bde16ce81f862c8a9f19d437344118cd619f43738008874f36dc01a8dcb07be32941e98da50106363c6e1857f07860c6c1948ddd226e1d648538e0b1bc2165c1d381eb23060ab21d3c0351b6e370c1e98da507be32941e180831b1e377489b8759214e382c6f087610dfe1d74831846700b600c40d18d710cf22d742658d55091e1d6c68e414b822a1cfa041cdb7006a0f646e540358b660e9c01a8ced00ea01a42084035874e16cc01a8d1d00d601e420840358296363c2d9800d1b6e1b8401a8ca5005e00ac69b8cd10b161e5201ac6e10296363c2d9800d1b6e0cb418d80830226334411e803516cd020e370854f074e052c6c78db701fa020c39f8ca519a200cc53e46e19b6e1b84652874d022e153e2d9806f0a9e36940a48d5509ce0c8c19484ed02f6370c2568d7105b2123c15c89c08e9b16cc3708ca500de36941c0854f1aaa07340a58d8f00a636dc07e873f19a202840bd81751b8635c4683848f05723d02370c54f029216cc06e807f0dc1153e1d385b300f601b4208ccb11b49) (ReplayFast.packedGroup 6 0x1f402983c321b6104c0c4818301a208bc1fb805500ae35fc038800080ff0254029c05700fe00140b6832300da0cb4034825112da414c03f8005006a079c037805280ff0e9c03f809c80e315dc038407f874e00d402a808280fb060c0c4823301a101d603382fc80e300f40a6405582260e5a029c4f109ce01a4220402b806a01c403f802b00a6475406691c880a701c403e802b80fe00d40388057065a061c19181890056038c02a838919020f4c21582510852470c444802700a601e40488323065a09448e18887111605b404586f70dea405404084f109ce137c2768cd31aae33bc23e8d1e80ab039401a807100fe00ac0668d7b00aa02246d4405580ae00d40c18189081e0e5c08480d901fa3384119805500ea349a015c0e50056366203ac02f01161bdc81e818303121cb4062916a805700ac03f8389190201d4164838900fe320404b805900aa337204bc38900fe0ecc0c4818700ea009c0158071006a44446bf81cf00e200d4888838900fe320402b803101161bdc37a903d202a046408f83f722d642a47298096823f015c03f83891902073c191832d04a2060c0c480d9045e1cb472988528233060c0c48d21023203143964075805601c401a9111071201fc6408057065a0c8c029807504a2076c1cd811e83b7006c2cc83890af216e42f5856f076e077c2d6411f8766060c0c48d391b2600bc396808b045e1bdc06c903d22d904666908d43005e42e48b540898232079a015c05700fe0394002816d00a600746cc8cc5190201e403a802b1a9634540448ce503ea359a072c071023e0394015803500fe038c662411f806a01c403f80e501c600bc01883ab09e2139c08f8d250826076c86d411f873600d2071c02f0062060c0c480cd05f2349420780e281cb016c03f807100ae00d40c18189023e03940f680cd081e0e5c06c80fd045e08cc69c872d1b2507b639080e5823e0eac01a80710af2139c2dc81ed0ba617541fb840f0466032400085db03ee352c38580e483ef06240c2824d00e603ea0f6c07f023e00d40f683ab09e2139c08a81da83db060c0c480d30ba203420acc01d2199047e01a807100fe0eac0fb811f0233001400d85790b2a00742dc856f065213b486c81190bf6185430881eb218a175208cc01b0af2165400e85b90ade0c6c26f86450232422c22185d2823f016c02b816d01161bec83586f5202a1bdc002838100fe00d4038857909e20cb4273832309be13b40f6825702b2166c03b90b70a8e15446698cef1a3e047c0508d390dc607ac08e820505220bdc68441f7806a01c40f3805b00ae05b404586f5202a15e40f68f4502b3355c8e1815883db05b400280732256355a0f3c5790f25077e27383232135046627884e7023217aa0edc10708710536854903703bd046607b8438819b0f648da40c587ee046203fc00d00e20cb419180cd0b36031403f8257040d01fe01a807f018a053400680050092011c025802900ae13c40c184e7020e10dc20780d7045e076c02d808d0dee1bd483390a7075e151c0ef8d3883b735ec67e8d2722ae36720a6c00d000a012c8ea40c580fe0034002804b23aa00d403880cd0b36139c278800d000a023c126807f002a15e421c840f22a203140a6822f20fa0124023804b0052015c2ba86f720ce076c67c8d25010e357a0edc03500e203342cd84e709e20034002808f049a01fc00a85790872103c8a880c5029a08bc0248047009600a402b81db02060b7411841db80ae076c3968d2683b7015c01a808b216e1bdc2a3858f207a419c0ef8d2503b633ca066c0cd006a01c46ab84511a95033603f800d000a012c0388057006a07b402c91d5019a11440f391c30aea1bd480a81f70b2636a22bac0290119114600680050b72165422885e9011d033600680cd00090bf62c98e6483cf0cb41918253000a06240c291cf021203ea03fc00d000a01c401a807f03ce0332164c1070fb90336023804b1afe33fc025904500b2012401480570e061bdc81e800122f636ba047c013002a15e418d84df0b7217ac04785d3019a175203fc0710b32003401a8579065a139c19184ed059201fc1e9907320b216b43d9865502c612ba03fc2c900fe01c42cc800d000a0124023804b002a015c01a82fd20fa36ea20fc57722250bf66bf8cff0002359c20f8dae859301c401a8d4b03cf16641e98f3e80ff01c403ec3c30b323cfc01a407180fa01c401a83c3033201fc6c54091822a0e5a03fc3cb1b7d01f602b832d064606240c280911aa201fc6d081e7001a01f407e81031b6633a4216825301f501f62c9807c83cf02446a8805900e200d417e839b1a6501fe0488d5100b201c403f8d8b0062015c01a81830312079c006807505920bf4674808b1a661bdc37a8233207a405406c907907ee40d20f3c38900e2061c0c481e71a66073c024802683cf01c40488d5100ae016403f8d8b0062079c04586f7207a15dc17e80470aea340a048c07100fe362c02b86430712320402380491a0634cc2bb81e7012236fc37b903d0be5079e08181e71b65190e03f8d8b0062015c01a81830312368402d86431a6608cc02480d905920fdc88b464380b601fc6c582fd008e340c32181031b6633a42168dce8c8715dc02d803100ae022c37b903d0aeb0bfc6df42fd80fe362c2bb803100ae00d40c181890592022c39686f7045e)) (q (ReplayFast.packedGroup 6 0x1a9a691c5cb0c361a8a445c36d1115348628c8d2b0d4e17142e5910a853704c4302829a9a3f16642b74d1d8c3a1a3268cc61d0d4531863648c608e430db43904d1585160cca688c225204a08e40248d0f8afe07aa686c6131a5d16b62f485ac9a13010c0f54d078caa058c244847b096133fe2bf823a99fb058c298910c99f315ec31a40738b3601ca67bc6210d1933d619e8503026206421dbc35f076d33ce2cb866899e3014488e42c582a2149c1629003034933be58386d316552f2e6778bcb05e22fea677c2e705d62f4a3a0c741053533b6310856e8f8714241a187c30299183e11e823900924222305c0210026034a2a4c60f0a92182a228c5df08a133a62dd844083d30d3c0f486aa9907320c6624ce78a520d8c0d24bad86c62eb2672c3b5040714c41014ce1a2a6095266fc399209933761f986ec99b7400c1604cd78b0a17521d3c2850c4618541d34cd38d3244f2668c5e10bce15ba666c3451919331613f827915a1168612b82510b42417a3c8c34f21d903ce3c880f318753306813851d0306448c3ee85b901b532ee28c8d2b0b8a1f7264ac46109e50aae2c282aa8e4f0db489845538552162415643138a0a1a720f9c727062507a6155858503d107c60f981f10aa531ee63d8c94997305a415447c38e3e1f0a65ac4d7090532c627584dd090531ee36c86c918f532be29d9020995b18f4654c45703ef149c0fb4c878bba321a652d0e5001a437264acc9518711ba6034806d04a1057e0af86e88fbb1a4c0f680db0a7616743ee4c8399063276140827f160d32563618c3c99070c246414c9187524634025823699070d2c6418c8d86ce0df2645c6c31651322629b905b0d6a177420d4c878bc64692642c34b0c5217343524c8384fe32061368adc98fb02cc0c745b38b661102038c4b100da01c263cc3430189311610f82151eb92e961a19016972b117c32386150df52d9e0b784b096bf14cc8c34b5d8b4a1a2a58cc34b027a1baa0fac52703e92b3e14282d8955b0e447d947c38f861a7253ec62d055529de277844094db029c872823c945b0ed4510c531086d276e19382368cb314c432c49c180d2027400780fa81b314dc09080d920b524ce35e8932933b0a1432782da921700fc11b490784ae09442d087b380da417a101cebd095901de8bf87b3040601dc2584889850a1cd43b186971111222e32f906c91130a143b1836b0d320e9a443c625028a0aba1cbc34b072e0aa2432c64f0c6e1a9a3fec61f05991bd611686f48cb3196425647e3876a0f8a3eed02121151f1e57886430b4a094a3c8c6d30f211e9e36c8bbc8f2b1b6453647918db231e23c3c321047d1db68248c7c8ed70cdc062476795ba037c540475582ce05f23a6c3b502ad0eee0b083bb09611cf626c84e9083903e60ae80f88e731a6411483328e6b0d2c0f2862305551cb6034809c8e43193c8bc46eb819e1baa386c175055d1c2e0f28623055d03d629b905a81df03d407740f786c2069a078c0f701e10a1e0c38287203103ce3668c3881db03cc07641e383c60504157440f81be0d84207470782de0f92382c62d055903be077802681db03b40134703826e009a37dc2890bf507a615582ad009a07a237cc2890c2a419237ac3f30b851bae28d819e8cbb051423e441b8cba106a32cc4e9086d190e129807304ad17ce8139105066501ce039905e856305dc15845ad86e2413a2bbc397056115d61c591488a732c640628a1689e3012c1d444e78a6e1ac224ed04917390a76112834b00560a7411b447d8732121a228c5e50add106e32c856e881f149c0d343dd888642821e9c5df07dd0ede0a8852703490ece0a28486875f14248cf43a78ade0cb40ff82da872f0c9c11f432d8c92194c2b7432983de3d6a17fc53108790bf61da84b085f301645ae408788c2465201cc039010d0bde023910085bb00ec17f424d86820932072c52d01c906761a7819c829b0d0c0a641218a6e048208fc50d023d01fe037807e85a70f2c89b40a38076028a14fc0650ea903e629c80f881070a7c041407d8b0e01f2166c51d23310b261ee906880f701ec3d3424d8a0e46c2118c7b1033208da103c34f028a18ac15641ad8a5e4612062c507018903e61b780f9035908162d184a107810806312848483ef12740d24135814200cc09a41f581ba069a0f6c53b06e61ad20efc4d709c2076e312900a833b187c352419b86963df4155414d8a12064a090c5e30c961ac208fc3ed088a106a08cc64d0d1104260df8a4681cb1434222854481270da41b8809281c7174469540d98bba15ba062c0b30325025e325916e8127023c135809184da2722047d02b17290226023819b222a44ea041c121059901fe1ea815280fb013c87a40718b4a417a02ac51307da1bb2029c581223100ae0158053193200ac0298ca1006a0154196832300fa095c2dc91a900e200ac0298201081e327402b833109e2061c18d84e709da06242bc839b22ee10a412585d31912324464a822f007a0f14899846508ce11a46568c8505a6011c0ce8c8d06fa009c30f91d880fb00ac0298201006a01f403f859b1952023c048407f8056014c650407d8056014c650802b00a6327402a8c831916017c03e8c950402015c8bb8c91078a3a5203ec429195101c6029802b040200d4006809080ab00ac66f8053812601fc00283a7006a) (ReplayFast.packedGroup 6 0x2712386d0470cfa1a042bf8579031e065c0e09045038a27f478d821d0e1a1b1c502470d8c9e271470a82e70e1a26d278dc9fd0d8e2814824864f134e27148bf81ef1e35414e70d83c51c39411e13f818e9c2b38341078e15209245fa7afc129090d3d4e0e0904504fe2782704c0011c7a08747c94e079c0e0f147044f2d87960f247bf821d1e593ca62958fa489c313842a24b2196423d4a74ac175090d2cae5958e111c4a083c70c4b2b9656087410b8f1e96573ca41088f5e96433e8c1078f7a95c33e1c1078f6695ab19ac7288e2f1c223894368803d041e38643c683c51c7201ec542c65509651e36233878c94373d3410e8f9a831f065c0c741d783ae07820cbc1c50da22f2a0c7c67d0af215fc2d5818f038a411458a8b2b032e12ec593864d083b1b1c59941979fd641145958453022a1b1c11d8b3315aa41241308ae0831f16ac33e8579208a2c542be80e51656411c5428b210a26121c240812909d2116420e8b27015614840cb8a1b1d2a063c57dc7830a7d2a168228b2b09ee2c5482386c716660da4327825915f62c9c290853f0f361e841db81b51509411e25d84c1164e2c842898f54a08b0d243524f7d8a1640422f6d1ad0ba61a642f64ba5974a44fc0d24f41850a0c048ac4d299a3207b42e28d288fa313f43e889558dae25523e8c4fd09ee254c7be87cd0fa23d046a5894d1b1e1b2c4ac46b386e21aca1f7c5c507dd3d1e29e871285ff0cf40c8415785fe055a4cec303133931f62838c7c9aeb0cdc7a346f586a635d21e9c22d07a517862f086f4a06f01e48a74f6f841a3dba81ac35f06c62e4a3a7c1630e9d3d1e1a08f46910f0c344434755802200343aa4b4b849a2d2a560c5230a4a148456040f78b0e0ea206fc0df01ed37ae08181011bd5408629884ac8e0b13843824abf80f20f022d3c5a70add2ae661684b5186913c655f84b515710c4618881a485ff0bfc1e04413882613c280cc2111edd15de2bb83a2a02f3c9c72250158aaa0f02805c34f0d55400e60d84c1185d3f4e00f801101a9086e106821b1c251f7e28e86aa84b71f6412d87de886f139427784369efb13ec27e89569e8f0d0c5ac4f4189fa13e44a84f279f760f1c7e94f1d89f213dc60e4e238f620e846248587055d0b1e2be82c6957b13ec27b8c2c956f294c61280b313ad296627e84f909ee29622bbc0510aed2ace55b84bd09862aca55bcab7096a2af213ac84f04ea216a70bc34f234a1aaa6e7c4d71b9d31166228e170426388a75ecebd1c2a08347064ebd8436085478d4eb3874a004c2b740c7818e009a74ac4fb09fa286a748c0450749297627d84fd09f22972732c00f001a03ea54ec4fb09fa13dc5324a7b97fe0edc61a47038b060e82278c58309e10106020870294f329ec54e8a8305da29e2729c06f1c1f010c04e4de5828606926f0c0430e59377634a8285215d376e6ed8ddd041e087470b4ddd9eba08447114ddb9e4e3c7410b8e0e9baf161c31645778696012c027857685630d2c0f2857b0472066c19382b09303260461984c3184d03c609b814101e1374e0598a1e9b872e6c1db8b8c9b770edc4dc4acb88b21bb421084ac92d725ac56549d989f613e461144c7a35e27b426389d895972b2c6dd8dc315992b2e59a8ad904e2266a4b5cacb12d529f60e781d514f9373e26d843694fb15b42ae8a7c9b97372c61584c1182d2a7617a82eb153d29ee53d8aa705de2a726e5c4c709863042161c35d0585370e12d825f12e1260625e84b518551c1627484408aa7154c382496b92d62604137896c959709d4134827b159536f6290849892d70974131896a9b77099412d89869b6f13642fd4daf99ea36a689f83b699db184c6764cbb86e632ea6d2c5150a6e4234351903f0d520c542f1905a9a33145468c4d8f824214dc6c785c52119363e6908d29062a1ad25e5cbcb209207046c74d9d859a42cc8914d998b02175a5e5c1c11795364e28a86a90d4d2f2e07189ff1b1e0d9c35e89fd06920df41878bca9b1f038c4bc8267134535fe856859521d133063028a8097971b0c4fd4b138b02465c2e94af786d245e2167cb13059d2ba65e58af715d20b9458342d186e6060c34a83551981049616881249af7161c31a4d758b9a186c3524cbb830a1a548138cba9ae30c141be4125824a17dc1474d6985060b161af82c49acf0cf42818f46941305fc0c08a089ac714542404d5f8c4a4562375c3510dd5356e112836b03fe094a6abc169033d35561b38766993b0ef425840e3993a06f413f80e29aa317f4540498986ca26226a6c2831501352e1a48a549a8f191c22f84aa8beb168c2fa433f867e1a726a1c0cb033d34f61a98dda998b0d4c1994c8b846e16e4640c5850ba52a0619e874119e91f761b98695030a409c3ee903e942f193488640e381c6412464047dd8b8e1f722fcc5f908c20a3a071cb2d01c6350c50b86c9160d285e662835306ce322c3b3c30f06f91b0630786a48a73007c00880d281c733146418d3d142e2ba43b38b2d15020cf45d68723204614e40718d390d81038e50b8c8315d20cf45408767175a1c8c8118539198a0d1c0718d438d7a2caa69fc5fd0d3934f60da8b070d922cb269dc3b507cd34e61a980e29a6f10b48784d318caa1a2a52ac51514a91d0609887409a5f00fc0694d29812e348e28c8d229a4f18743444d258692))) (q (q (ReplayFast.packedGroup 6 0x1042d38d8d0a92017e2cf8dd08083169c02085851b9901062d3864119460f0c03780431ca60e240e781ab03d6354c6da81cd05220dfc19784ef021a044c6758ccf0152017c01380410236341409a84691b81169e0e7857f0e5d06ae34c86970712169a02cc059035634120fcc6970d2a198c332848b056a07e23a5c6cd183107e60fc80888e5f1a6434b83891a3d1c361c485f480eb1a6434a85eb048601d2320c3cb1b8118363068c9f1b3e0f1c6c4460d8c1a324c1e48d7c8c1b0f141e58c968ae305bc68d454d9aca019c6a045498d321a5c0e783870b1615ba265c2a5089e4632253c06d1c1d0a5e2c38f7c843b1dcc38f824c842319f487741e18b2e16c20eec34f0a1e43b20ebc3690d69066e890848f0a9a132c30687a90f11063e42c885b05ca215a084c48f0995022e02c8215011502262c990c881033e2c1e28f80807b165c017867d0d0215c42d5857f0af215f40c780890212066c040874b20ce075c39d86550f66193421d821103c2063c084802f0cfa1a042b885ab0afe15e42be8089033602043a5906703ae1cec32a864d0422165c3d9843b043a00f47cb84291f4100f615c8f1f007a3dea0ebc1d7078a3e4479e803d1fc9075e7c38f351f920ddc3c582971f6e39ec0ee811304f225c2040c19b021202242be85790afe1a0433e866b0102129c7c38f3503ae3f22253c66b078a3e4479e81d71fc907867c38f0105723d9a040c0810e5600bc08485790afe15c4340867d0cd6078403f84291f423a3c3c58f50843b3bd4789803d1dd1084657786c915f902060408597005e1cec32a87b30b5610ec08485790afe1a0433e866b03c201fc214842b1ef23c447478eb100c6028408090d083c300047cb81d71fe9066e33e86810afe15e4084866b03361cbc8358f4d1f3640040ebc2972295066e33e86810afe15e42be81091f7a3d347cd9001007b00f48b1402f8afa15e40cd8fbd0d0216ac2bc808903363e6c084857f0cfa19ac7a68e47200200bc1e38fd508763c3432082b5057212cc7ba419b821202240c7857d0af215fc2d585710d0219f4335819b03ae0f241e58fad1f0e3cd47e4843b005e3c0432082b5057212cc7b341d79c4a39447088e2f08ce0a5c01e85490f5607820cdc66b0336389471786bd0da60f145868e390c9e10ec57784b31c0a0ae470c419b87963e1c79a8fc90da600bc38681d6821302242be85790afe16ac340867d0336129c084821d04220f2c56a42119436391a084c4a703360424044818f0afa15e42bf867d0b2e084454287b30c9e1e32542cf4d041e3dd23c6cfbd0da61af4368909301ca30941c88e95185d08460cd818f0afa15e42bf86810b2e1af436982111e6a2b843ad806d20be3c0432a864f186e1cec2478fac842302241e285790afe1a0433e878d1fca0844590478d81120f140cd86d30d7a1b4425381090af215fc233878d04323cf23c6c18f0afa19f439d864d0942424c78d8c2e894f066c369867d0d0216ac2bf85790afa066c7cd80891f0e0f2c56a83c5031e1b4435e80571f463e446b98f9708ce1cec32684a1094e108461790871879066e13e81090112063c2be85790afe1a0433e8aaf04fe09cc13389d516b22e840cd823b044a344418a878d02263e5a3c6ca8520b21e32557c27d021202240c7857d0af215fc2d586810cfa09fc1398267043e08644ea8b591742066c11d8d1117ae0b9c5ff865500020ca40898e071c192a167048f810796387a3c6c78d150a3e0c1e38e20950b3cb4829478d9f1a3dfc1e58e1c84232a1439d41978d922fca084c089031e15f42bc857f0d0219f40ce8d190dea348c351850f04fa09cc59f8b5116aa2d3c26083911f823e0c14b8f308113063c2bc857f0b5619f4084819718322bfc891819d1a321bd43528d23148e2f3c6088b4d181e04c40ec80b91d8202247334197821215e42d5867d032e2c54351850f0dba2c420cbc67d0d0216ac2bf85790afa04240cb82f10f1a1b74557821103b22f2437a86a30a1e2d82557c67d0b5615e408486dd0f1a1b245578d190d46143c6234bc98d922abe602864f18b11e3633e86810b5615fc2bc857d0212065c36e82f10f1a346437a86a30a1e311c5b081d904211e363c686c918b11e36628828305e218e43268c4d058a1e320cbc6c90dba2f8c3278bc9155e06740cb8b14955f2f848518bdc832f0bac326866b033a0abc6288c4d110e312c108819702a21e360db8aae84233cac79084671e49065e70a8e1b02d6065c108802f0eb63d843c68f569c373bbc2338ef69c2b3bc43ad816b1eb608447104be398b206745f14bc9980a06745e44109831e15fc2d586810cfa04243698bcf15fe18e436886bd182a306c327864d17ea304c1738283036e0b145504109855e04a43698e1517ea1b4435e8c15183619346098e1b02122a841af81510a4e2e9270dc6d1036e305270ac64f0d7a306a10ecf35043a38ba386cf87052e3cd2194c315062e10ec03d82d8832f386c2338e26831f19f43408579031e065c0e09045208e1c3470a81c513fa1b1c502864f209227144d3917f06513c6e28584809c2b411c33e85ab0af2063c0cb8f530382411470a89f70c9a28140e286c713f9385625d8f1a8e1b411c33e85ab0afe15e40c781971ea60704822870d1c2a3c6e0e289fc9c2b130425d89ef13ee221c32a89b505ce) (ReplayFast.packedGroup 6 0x116465a8fa4800700b46da802d00ea000a016c00319e2162c34b869300620a9c151808b005a19ac3168041011202a2020c003006200b40458cf105460f6405440378ca212aa016c02d000633c402084dd0d261a54275803707b60a940ed80a2806f01340018cf100620a8c14885490b160e1c020869909de0cc427284dd039e016401b85a7035617d46518d530266376201bcc971b460f6401b4059809a000c678803105460a9c2a480410d2e0c74349832b00b60a942a983d900b22d746a9405980b2328a02dc04d0116000c6788031054e1524148804108ca189402d83d91a0a328c0898dd90b4a354c02cc21700b1016e01680410d261a54051404d8116000c678803105461524020804d191e35bc2d385970b360f6401b8d790a9a0a9423286e6809b022c0018cf100620a8c2a4858d0b82014402083db0e6e0434729809d054a359403584652242344a016c08b000633c401882a3054e152402084cb088a1ec41ed83d9079a013405d8d7308ca14f46828ca31b4600b402d854f099a37643c785a50dfe0be46a940bb800633c401882a301161114026867b1ae502a633d8d6e8117000c045840b1b89022e001808b0f61028e6278c570d7e3152045c3d91b8100c6001808b0b1600c426e84eb090a01443a1408b8006022c028858b0e85022e0018cf1063a0cac8ac4089823616d203ac5490b4e028a02fc6250d19000e0018088806f3594192832b0b2e166c6d680751a91000e001805f1afa369c1cd8cc3006e368c1cd8cc30b0a010434c869301520fdc66b822f0212325c0458d4908862f7a045c10501161bdc38080bb19c610b46d5410987be1e4c6d5405f8d321a5c0e783890b4e37342c2805f0add028e2ca84368007000c044c1350d321a4c6408db8809b1a643498c808007022402680030756010427284dd09d6363408484811baa119c58783e50146043c0b584ad1a36123c58e410f9ade375418e832b1a0a0ab414c8ae68213000c6c68089009a0eac02082a702f232c46828469161e05641f24089809a000c02086970d26043c6c68ca300b602240848589054e32c4682863508d20a8c0be86e71ade376410b875b1aa5042604480031b1a043c651804d0082375423382d30eb21d7485390631c1604246ec8d1b0eb6066e10a8d528113000c6c6804d0756043c1f2804109ba1a4c275866b02f212046ea91810cf2119c3368bdb1ade3764150808882f31624100410f809a000c020810f0b120a9c10081598cd63634682846902de346c24791210a8e378a089c48d0e12153a087c04d0006010426e84eb090236346ea80a30ae235bc33c8573091e378c0ba8d048147119c2b983ab0082139434984eb02f2341416e875d2086418c0b984ad1a36123c869854b0c0631aa046d0390a7d02266c68d0501461d6485380890b4a34b46a940898d2e1a54331866509160b2c0448d5280eb0b6c10b90a4809b000c6e04031809a45ca001c10f0896043c122857f0756010434c869709ca0c9426e8695065613ac0e780030c7212ac03a8201090200c46c48dc7011a34040d18d6b0cde087c5988b2510da18fc2b78af90b360b6a046c58f00b61a5423680a30eb2429c14f83b11a2e066c591863b163d00c60878003048a01d427283ab09d618e42558041091a382c3b28769207a418c04680310cda0b4c23c8d61034633ea018c245000613941d5810f09d618e425580750afe0804246808d1c161d9481e80411b2a35dc01881a308d2342a046c675043e2c92018c0310726044c1fb80a880eb15fc34c8697039e16a42b780151a1e13941d584eb0c7212ac0ac848d092e345c0cd8075061602346b5419b842a087c6a789ad1ad505663708866811b0c74192837d0335000e08782450afe010434c8697063a0c940e781f90b5215bc0ac80151a1e000c6cb868106fa066c6b04003852219ac18e83250062000c33e868106fa02343ad8075033608546a0408d811a066e10f8074811b35dc6b58d130ae6119c0cd40758fae0a0442f4003852219ac02d807520be0ad41818d79043e0bec001808c80eb0cbc1928d5d042a1f5c03a826d04a621520fcc2450afe010410081f90062459c0048dc91bce0e6c1698cd505aa1d840828d5d0dfe022a0fcc3ab0d2e139434a84eb1b2e165c3cb8d45042a07e2089c4eb09ba120427283ab0956377c6c88dc502260022100c6970d260a9c658862c821f043c2bf8793048a0104197832517be094c6ac821512e609b456d410f821e0802122c245022e09141ef8de1040109162bf82450152110c2bf879319550916653857f075613bc27283df0f721e4c0868de10881080627283ab0afe1e4c53b410d865e0c74086411388ce19b42468c6881531a6434985d2808302a402083c302260a94306413589de137420b839b0829044e09a8113009a0514687413582260f0c2da80a90082046c678860c823713742758200822702a40208ca31b460f246e0410d822608f2054c0a900d2139400e80410d3213bc34b81cf021a368c2bf81350add0436054806909ca01ac036804109de043408d81358b2a110208dc325065e09446758d53048a05ec68d8d53064a0cac56b8d6e821b02a400e86990d2e073c2a4856f0afe36341e28dc08153010c1e1809d022e0f0c02084dd09d602a467882a503b616d46da40a99b0236c41e28d9a8083)) (q (ReplayFast.packedGroup 6 0x177407d45538aa61af43648b0a8aa72ccc3698b0c8a9f165c2fb80fa8a9b038c3ff454b8a6e427204ac099012a009a2a4c6a709ae137c35a9027012d151e67786dd0da22c2a29dc3531a7a1bd481f85c701f504262ce903f0b7204220d6c64f035913be11285b7062a08e2272c5b90b3e03ea266c52b0f49132e2928de50a7d12063338ddd0cc5104e02584130752161c3554015802a34a223cc0151d65114600a8e1681e300540784443802a364a21cc0151b1d106e00a8da48807005467643a7802a34821c6c015074d0e2e00a8cd0871300542284387802a321a06cc01501b10cb600a8c8881df005407740ed802a03b2195c0150be50c9e00a888885f7005420d4097802a025a167c01523990a7600a832c8273005409c4245802a469205ec0150179086600a8fe683f3005486b4173802a1aa2087c0150805042600a908a81f700542b74027802a009a063c5330c9a1ac205fc68b15f102a6015876281130c9c18c82a8805f16d42cb802f0b6101ae00a80bf018d018600a8585239900b622583e8804705cc3454015853a0054084801500d60bea00ec52f0d6100560e0802d04320054030832b1025005610c810f0112091400a86d11a72203200ac0150112091410c801d00460e1c07d82cf03f1005604482450432043c00e80150046034c1c380fb015207e21c3c089048a086401683890716110429b81f8865714ec84b4219865608640448245065601ac13686c711350b3e016810f054243840c183470ac6007434a8af1059e417a150c3670b6d08660878347131200b42b18367044a190a087c089048a0a84087830f06923234044824500d6070410c827f03f1086642887d704be2152106c7bf043208347ae410f81120914035810e8657022412282a1854200b489c42a18dae0a8210dc21b00010a76044824483d7149429f40a9844a0dc434a85690ab600541a3823d046e174c054829d03d50a86363893c805b00b40448245054201ac2f4826d06550a86044810f048a018408486d7127a0d242b185691aaa17aa030c0890d8e0912016c089048a1b1c1508061005a112c409402d8112091403582a100c200b436b838c85430224122802d11e601ac1504061811209142b1855b07120e1c1f0806100d616ba030c38707120f8404482450ad2158c2f5810f1026042436b80eb06ce0d241be893d0f3201821c6c8ef0896201a17dc6dd0dae2382150c089048a00b436b88ee83570d140d540bb861e02ea14fc4b502172bec67a406b80d60c3c1b480a9021502ee1b480a986920df2035c10b017601ac36e88d280d701ac221810b05421b7441080a905f61e4441e889f1b5e22bc14f87268217042c1c684390dba239a21cc30f06d201ac0858921096a1484150883109fa14fc3ce902308720d141be438d821601ac49082a1106213f41c3838d1226085c45386dd11ce11e4289904d05f604a442582ff0e2a1e841db8721118511e6085890108f21c543d0810b00d6248439088c3036a0edc4254479867a03140e0880c854306f436e82a088871b7446b4439906233d4453443782a232a220ac53f07671dc43cf439b86a640fa17dc18505f50e4e1b98258865f1e841db4143828614fa195c6d711290c96001912c85f71a5465742f98a06181480f42dd99ea3f2c23942db834a0b5e89f8cf4848b091446e827d10d50b561b4825885a7147408a82cb86aa067a162c5190f210a9e1a782ac85470a0c174863d05890a7e044829f11b90a8604488dd0216239c1c58183071a02a434984f3053f14dc084410b81121b4c08586d10112091607181c11005085e31283b284170db44ce41f98d8e204a0d5c30b06f902a627a84d7011223740d581090dae238405487270a4222bc29f879b0f420edc41e81b30fda09fc42f41ab811223740d588e70a2a234c26184b5015223820d5c08902171b4446e408b8a1e0822044c08b0a5a0e2400e838b004602242248439021641240db80fa82170224224852d0a8a143c0e2810b0d7a1b4c476410b8356250a045c52d005a15a42b1838907160e1c2268439011603ac2f58201038e042c1f181f88403143c7a141f991e21b4c46441ab8d7a1b240e288e6826b11241f04089805a02240e288c8811300b409a801d011206ac14087f083570454002408981121a4c36988f0826b0e241c5852d0872022c016801d0046070c0db80fb0bd21b244794117841a3dca051c52b095902061b390b0805b005400e80a307860274040811707120e1c0e181c102de05d446e84bb0982235c01688d28103028c1e1801d002a04d408b81ab06ee02020d5c17b014502061c483870101068e295854482f3125c72f415984263db208bc3c30ac6156c2d88015003a028c1e1809d022e3fa209ac1170139028e1e185630ab60e241c380a30b62046a084c6dd0211046e79383c907963eaa089c53309e504361e28e2c8177187408640a38786158c2ad80a30175043e08789331259043e36386d11285028e1c485630786028c1e28e370ab616c2086c387071a358a084c6c711d902ee2d88e448153235c363806b11d9028e1e1855b0ac60e1c2d88e2c80d714dc035408987160e34044408b8a5a15d2044c5430a8213ca03ac3c51c6501ae1c4838d0ff1016e0598f2e80b31dc41fc404d8bde082c16b90490cd101061ef85b4806315542af85d6805b) (ReplayFast.packedGroup 6 0x15e4351406186d6089412881fd0d260d4c03080bd030e3452030c3530d260dac112802b20ee0182271c65519f90e36181838c863b138c18e42f186be0bc217cc13105f101362d2804c821b0f2408641a38a16068a2a7c50b0add07560ea854e8def145437b4701868e323237fc50b1ea908462bd82108dc315fc68446bb800634d20f8c1cd03e10e361b5838c8aef1c0c2bb42b18af20ac2193c303064d1aa61868d5e8cc70c1c698460b86a61f72196c36d065917de04d802c8bab14cc84283ef0be915b629985f50d6915ae36b897a8a9b1b1c59844898a6612161a48369080d0a3614685fa88f311642c7442f8292163a203c5f7212d0dee30e8355027e426423e84870332076216cc1f7059718e457b42bd83a6075434a8369066509d63498cc484b70af4009401b81fa006c12d81bd0041006e13a801b01fa0b641b483710a9a1b7416542d985b20d4c07e86930dc2409c010816c863b13a421784aa859709b4441427584ea1b7436388e884eb006c07e854c84df0cf4062401b837e03f401081d3039e096c137801a84b7074c0e78349046e004a105c3071a0d063e8aa8544804b0b2c1058025031e0c3429581d5039e193412c86b1062a32e42f9420b8da6082a11fc45705b9082e105802504e9082e48e818f06f60744203834b04b6211c1ac852701ca08fc38a87a1076e069445f814904160c7211fc8fd0a0e0cdc2b5855d03a6073c0c980ab0ba608fa203c18f10fa24741bd82cb035a22fc07288fd049a1c543d083b7036e211a1bdc6d310590c760e881d5039e0c0456783150552051453e425b830a096a178c1510cc50b2e36982758db224d212dc69506e6409a0ecc51d0595006e00d828104ee1f6200dc7e904f221ca009c01306ce070400d827f04b5006e429884f04be1f52009c1c50036004c34a827503b2249435d892e84eb004c00d81c50d261a5449f89350d8a24a20ecc6cf0d7e24e200dc30f00260c741be401383a60754009834904e9004e015902705b20d140e881cf05e20dec106840708f20704009801b039e1f6404e81d907be000223cc2f106f6073c0e8856b0aba1754595440783821f92178c1c10fa90b6613f8279109d0af60e981d5068e09d60158332831f1b4c0c742098a56142c22c90110cfe12ba012c1c5004a082413f885a84130a04012c1c50386009440486d30fd1063e364893e831b09fc3f440d1885212c2012c1bf004903362278544804b070c28781b7019a12142b585650aba004c012856d031e06343e680e50ade1fcc23c87ef0412051c3fa813107223b1a010c0130042034469c860a831b06dc0668281031908262b5855d14aa34641a985d6831f06340e1850f0026008418380e50ade034c0c7820904f6205a104c5650aba16c4183817b0412216445888b5010a02cc6f742098a1e074c0e7820904df0d4c11b42098ad615742eb8d190d4609ec2fe866f10c5063e3e687e70faa063c137900f0fb1063e2fe861d0cde1fd20c6c1c3038a143c0c6817b10b61fa440e85650aba004c01080e50ade034c46588c7016602142d88dee831b1fa440e850f0ad615942ae80130ada0084072856f01a6232c4638479016639bc735839107960f144678e711bd239b430e8f550e75033624280cd038a20e41788836819b12140e280cd035a12240c740cd838a0b8c10481c3090a1a4c0098025039e008420380cd201e34e41a9861d01a6409c0a3805710b60b9437f818d04ea02cc354427583a2075445a890305b20524673418d99660a5465b40cd880e071413a87090a520d8c0c6881d10e622ac19e80b1019a1c543d087c519ce0af4357418d85ca1c02066c2e300261c9c0c6812901991c2647482e51189122617382f1115509d620381c505c607440ea82d902de0b8c0e881cf0912376c13a44898a1e15942ae856f0b61101e0e282e303a2004c0ea87e9101e0b941ac85290fce0b640a48169034a033437f4209890a0094009831514aa051c287820903860c5452a856d004a1224231850f207e0c8c349856b0aba004c0e981cf00421504279840701a608dc2eb46ff8e46408c3848727035a1bfc67a86a88dff1b2448a44898a1e0c5481f8a5505c607442958545038a122439387150f421bfa393c70905ca206467a88b88e13207467a88ce8dff07441718489038a0d5c2ae80130dfe1c04172881d11d2233c2948131034a0ae407284490e863b0c4658391118d1c0645586c9118912260b184888dff0b8c32685750d1611240f346f78c3a4042242c1c50386227414087e4819b143c68c861d090e1a3424280cd09c11b9e2998a168dc3060c3498355204d1aa636488328cf30b946b446758cb615d2337c2e51a9918ae3158f488ccf37ac6fc81051ca90b3e05a80b3144d095e12b82cf04a10a8625982a080eb046c7f48075021a38a2332c017001a034a331c4b91959190610b87b1110d18ee0a28f7c8c6b0a1418082ac87df08b41f7460d888e1d7a301c57b205d17de08486b48beb196c32b80fa8be714b425884af085213642a245a78a4a037a2c7c3b52041163632686110ab615d2030c225209e09448128061046d15d629986b08ae7147489182cd0a7636622b8c50f0adf112410440e18a1e14ac2a28d190c3a3df47aa8fa5009e03822b4c34f0d4d158e297850f0d6a042482d42dd8a0604c416e455b8bc6))))) (q (q (q (ReplayFast.packedGroup 6 0x7ac27f86d7126e24ec28e84890dba237a27fc13f00b207ac491891f123613fc36d88d489ff104c168c51d03f907ae368805b0d9a249a02cc413027e016c02c81eb05a2126c368891905aa236a24dc91f05aa2392168c05b0da61b7449541eb827e104c02c894100b624c40de86d511d506c629290130b4d01661aa805b06fe0e141668a550bfa0164498891709ee11bc38b879d05a223ac0d881eb10990b4602d86dd1261016602d805909361b7448c405986aa295402c805b0d960b4427b84ff123214d446d42d1859a448c2c0838d059a17f41c2837f06aa2954365846f0e2e1e74168805b0a2e246224dc2cd0936448a365c8f51212234429ac533080d145e0f5884080b30d541bf838507060fdc89182cd14aa17f427f851709360164484451787ee13fc1bf83850706245c02cc46f00b21dea24dc5810719104e0d7881f00b620a409f8827082a016c41482d508250fee02d86d110510dee1b98534827f04fc1bd881f07f606d440a43fb827e016c41483fb082b1b1c41a43fb827e016c41485210eae206c1fd864f08250fee09f837b15ee207a1bdc13f035f016c36e8828827f016c0dd872f06f6148409f81af107e06f43ab88cd116e1b2c36d89050e4223ea09fc37b037614841fd84f9082a04fc03e837f070a0e0c29f8d871b06441a20ac4f906fe0e0c20a81d887f70fec0de849b0a421efc34786d5070a0e0c0d7853f10761e6c0c08752893706f41fd805b08e31b4c46d43fb80b60dfc1c2880b11fe24ac29084f907f604a409f847112210fee02d892b09f214841bf838507020e0c3e6853f0f361e743bf876f1b7a126c1fd8639016a21fc1a8819f0a2e06bc48888490f5a054446047cd80b624ac27c852106fe0e0c20a47bf80b613ec28288f889ff016c3df890d09fe23e23dfc4f709f223d21bdc1bb06f61ae436881bd0d721ee636e88e48f5b06043d68691231225023d6c4f70a420e141c18751225d1ae602d872e86f7016c39782cd0bfa0dfc1c28521037a1edc1bd87ad09ee1ae423747b78dba1b5c46f47ad8dba23423d5c80b0d7e20423d4c5150909104e36b882a86071b5c49d41fd8a6e121203ec3550a3a104c0ec804f00fa0ea42c181fc854f0c0c1534415815610541fd472f81c62002219c37f070602cc28383fa80b7070c0e2805b086623ac3f5904904da2212219c05b038a0394466869100b61cbc0e181b70fd620ec294850706fe0e141c1817f016610ca3cfc1b510990b961f686ed08b206240c382e502c20efc7d242e5827200841cf848280b706dc0df80e500b60b9441f479787460e8400690148b230e8438185870d45016e0df805b07ee0b9202dc1b700b606fc40a405b836e016c0e187d285cb1b4c36486d90f2e23fc411890511f6143c29781dd035a228445b82e50506164447b8259062a29543538d5111e9164633c826b0c72164444647978d921e5c41a805b038620423cbc7970f3e016c0e1880a8f3f1b64287820100b61134402904902421f8420182610fb51e5e4178201089a0a043e7478f86460c6c1c5478d86e20e2a3b0c50f0a891d7e30282dc80b70dfc1c1876b0a0e016a219c43307f51abe29486ae8c5b18b42f890f88ebb193487c40cd8a1a03323adc65f09611d5e1c2838102a2126c3c28729076d18f631e835f02a207da397c1bf038a207a393c36d07151c361a290c68beb0d3c30f8864822f045c7a542a7850a0a9a2eac4450f6d163652886bd14a515ce28a84888adb143c205903f0d460c541a7858721c61cca205c40b0e05159629185251575101e1b483490a32101a2aec55d18a61b4462c456399e21894152455d8d8e1af4628455b8b7233a2020c597225200f4020453b8b0216ec012401380261c9a030c01300c1101e0098406890b004c242448980261222272c0130ad9114600985d4812b004c04a44438026139221cc0130ab5106e00985f48213004c0844403802614ea1d3c0130ae50e36009858c8717004c2b1406b802601aa00ac01300290e26009872e870f004c22840f1802603c2196c01308850c9e009843885f7004c20d42bd8026100a14ec0130e19096e00983a6848b004c1c6421b80260e2a10cc0130711074e009838681b3004c06c41d180260cb2077c01301dd03b600980ec839f004c19341c780260bea04bc013012d0636009829c8273004c09c41738026091208ac0130431043e009875681f7004c0b940278026043a012c01301f500860098026803743543534013802609f40e340138026006c3c681bd0382008200dc01300361fa40e38025022a09cc43941158026006c3f481c703a2074c0e78353046e045410d4025838e15942ae81d1039e026c0bd85b10419004e0128013068e071c02b82bd038a1d6a012c75f038600940c681c78eba1a4c00d87d50ec2216c12d8369038e21c436388688ec31d7400d87d503861b74434475d8ec21d7442d476180260d1c01582bd0ec11e360e981cf0f5a004a3c5c34f0c651d6e3ad892f0d7a24a23afc75f11b21b4c494476190de1af4438475f8da21b74471475d90de1b5401288688eb71b44363893e8eb31b440714025837e00923a1c36f04e91cee22c8531006f0ef401b47378a2e0722393c349074d0c967fb917f0d610a2e03680430b120c92093c28b024d1c26281813108e5094601e8cf683fb0d543ef40bd8af6) (q (ReplayFast.packedGroup 6 0xcfa1d7c50d089e3d0a1c2cfeb0e063eca1c1c6c7186d0b0e14182c287031b1c5b842e5870227d41c182e50d9a1b644fb8027139d0e061c089cf05ca0e0c1c286d313ee143c18d4385931e0e0413b89ce870727e41c086c9139d0e060e282e593e60e144f983af070627e41b4838113ee0b941fcc6f501b314dc06c42e585ca263a1d7c6d713e90b961c189f904c20b921c2c6dd139d0e0e36389f287031b444f940d98d6a191406c437f861a1c2a1a0c30b19990c6e090840285cb41244d042cb88be009212ec57d087108760848443095507ae29983150636416c8d584e4836314cc22c85150d261a8c81f8627062a0c6c27285bf20b5055e1a98d3900b70e8438185870d4900b62c383a0802b09740ab836903620b940f5802d002a016c1a088450a4a10e42b08567043a139448784ff12360b2c3ab8d25117a071c31b4341836a055a181c5dd09c90b960ab913904bb097400a830300b508761a4832c805b016c36b805b0aae15540ab8015005a13f41bf838303d60d24196890f059641142e685cb10f6087447d42cb805a016c27e85fd02e60b9445241eb80b61b5c00a805b0da224da0d8c6d700b5055e00a87b700b5005600a815703d60d044a0868f005a016c27e817f070a0e0c18781c1102206c444083af05961c520d8c02d00b613f40bf8385070606d4380884d036222621a0c1eb00b600540ab802d070a0e0c35f91a707021c8c38f830f03821eac8d1887f036a1c0442485a7112d0b2e165875283d7055c00a802d00b613f41a48d4b06821c6c38c871f0ee21de41c0891707f2241428c87910d4e22a42fe81ea87f300b421981c110210e06016805b09fa05fc1c283830d22148c26a434182ae352c00a805b06821b1c48b434182ae0054016805b09fa0dfc1c18cf504ba22a40ce830b0f22187c28c8905049a220437a85c707f21dbc3ce8341096a1a240888922868300b402d84fd0a7e0b2e292879e84bb1b1c02d4157802a055c02d86c711d500560ab805b0da2005424582d504b2031c326849b063e0dc4442812104c221d437a8403011b0e346db8438802b055c02d86d1002a02340e087fb209209b4448408d82ae016c3688015011a12d412e8d4b0382104c824826d111d0976488813f861e0da429b854b01b2094435a408d802a0974165808c802b005412e88d51076239409f87570e4222b209fc05b027e29541a9885d04e621d200ac25d005a016c27e837f070607b431c81b511aa2394046813f0a2a005430588cd10ea087610e83f8811b00b402d84fd070a0e040468dbc84bb016c29085250936097442088d506e6152c82480d911221bd4130887684bb0b541c9883a82af1b7402d41238ca21a22088c6510c8e009206ac4470811016e02d811111b6035436489308223070435c40d580b6035446d81c10e5d0356016805b06822434281825d1232048c495837f070a0cdc200884306b2035449384b905e222ec1b6811111460d3c142830102ae1c543ba819108de04a42fe863482af149c1c283810f421dfc0d28ee30931044601683850ebd035602d811101aa016c091892b04ba24642008843068224340168daf1146187c0ab40d580b6097448c84011086149c1c283810c72193c06a88ba8803016c200892700b6048c49581ed0c8a0dcc06c90490dea224c13088788803016c1a0890d04ba24640168385097206cc4008c830ebe228a1a0c05b024624ac1a089271a96236c52a835304ee21e21eec3ed07b90d0602d8123125614dc3d486d911b50b960f5877d0e3e33d2169c45f0df50976169853300b61ad42ba831f062a0da41b888db11260b9402d812312561a9c26c85fb0d4a016c091892b04ba21e42e6843885cb016c172890d005a0b4c29986b506d2236c45988bb0aea048c49585fd0cde074c45142e580b60b4c29986b506d2236c18a81231256295428b42d380b6197c45d864d124e048c495802d06fe0e0c172890d0a060b4c2ee841b082a228c1a78c85021221e428c834111f202e420091090ee510560168503067a0a0c30282e9026240cc0f543fb85060ba466042d380b614cc84b82d285cb016c091892b0a661ea4169c8db0c9a145a0dcc5cd0d55048e02d8471005a1424347817f00b60e141c186cd124e0b5448c81b91086149c3a8872300b60b5448c8721024506e602d81b90e5d07ae016837f070a04c423a41af8a260b920abc30d0d11048e1db88ba805b016c01681eb1051044639088ba80b312447d8402d805a0164088882b0d8a1b3c26184bd0db620d44178825104e15cc40f411180b200b41fd882f0222209425a8827035e207c16a8414822300b46a586dd103d041e312865c81ab05441db9095093d00b6363802d037a1b74475402d80b21b4429a802d0d9501f60b481d8805b006428e8537090a1eda00fc3bf2041006629b851d0d26060c19382cd22460484201807d0c22186c29d8439071a13cc35884630cfa007c00880190246076406a82d3020e044401681568d97250448884c3096a24dc36e849a8a6b1b4429a919b037a1ee229ac1bd0f6d13fe27f891b0986242227fc4bd096a243a209c7fb096a1fda09fc8d5096a234202cc0590d8e016409f841283d7038c0dd8800827f016c0de86c911b50166209813f00b601640f584ff12562464498805b0a3a122446d85178db2249a27fc41300b2) (ReplayFast.packedGroup 6 0x161636b86d10d8e31fa2bfc6d118dd145e36b86d1165d11ee23d807702c61d6a089c69502250ee62bc8cfe873b0ee42cb84b082b305647c9433387ce0f8c2be90ac844f46341ce909f044d087671f81031d5106be0da89c082cb14c40d740d18a62222c32f80d0824f059409341e580460d1c6aa8023068e15fc1be8321043a34e429e8531066607941da85a91a8e1afc21986c083cb114c0f24333804608741a3857f06fa0c84345868d1e32194410fc61f0866183a109c6470a2d0836199820c8183030410f82128a37146c346421d80460b5410e457f861e008a1f8c6a507e21a2228bc6510cfe145a28dc3e10a360f9a0f2c55903c90cce34583330d19119e2bf846708d205d476c457f9f7205d42358ecc8abb14f42ae45598ca200f42d841e58d1207942bd84e90b620ef42ca8a208a37011407b451788661a92092c3b51a8e04942d4840308661364352867d03c9049637a868b0d1a195432881110c3e1ce407d81250b1d1076368841c89d716c42bd8688874f1724365439d80960e741d344ad8aaa43ca150c4350541010e11286e9013a010c48543bfa2be12c21d3cf150475050e29281430b4d084e1098e1286f71b443638c7086671624088421d8da21b1c1368bc683cb1a24345857b03c90856088868a83cb14c434584ab21f20ef42d8419f847a161411b415d8e9233e209dc4eb0bf20cca07dc45f0bf21ce401240c389fa130408540238046030c067c6dd0dae274a061c023006e1b7436389d7011b096418f80c70c9a023201bc6dd0da22752011c0371a72008c043c6dd010d015636e815c804700dc69c86dd02ba1a541c9864d04b2031c18a832303ca030c02a8a9d0045030e1f68531019e146c375819f077604ec1df8435018500de01b84590dba085417e80870a660d4c28a81b10d4e171c2e6861701f6087433a42158dba00dc22c853d0936057429983930c9a096406384ab063e0c5419083230b3e343410a80250e6e46aa10ac6210d0a15e42bf823882af178c33a407d87560f8a01bc6dd02ae01f436e8531172a085401b815c842b01f45ca8259018e0c7c21c81a7861a1cd203ec6dd00fa055e17e90490dae03be1368b9e810f1b5c3688c3e80fb03bc36e8f1d00fa008c0ae86f50d8e467478e85310cba2aac136871520462e8c3d0879d0a7e400c1da8d470e9e086c600835f034e069406e81490959008e3268259018e0c7c04680c70bba096432690490a62055c04983b51a8e189c011821480fb03bc36e8351010e46740ae851d0c66100c1de819f015601f43638c2f184a0a3c60d407d8c6601f20aec6c70da2310a043c0ef0dba3c74824812104b2031c2ee83a702ae021c04941578da22e846168aa90b4e1304292814281df1b740ab82fd01b60dec21a815d01de192c81040ef82ba036c1bd842d0ab218dc0778dcb1fdd055e36e86c707261b446218c2f02ba182c20184d90b1e055c28b42fd8d8e1b5c62040378f221afc26c8036811b1bd4046831a80fb01f417e419f833e05a4258462b8a2a18aa367cbf917ee0e445fa46cb869640720f2c531172a19342ba86b50642048421c85c903ca1c7235fc43303391ae601e868c895b1c1425645778742161c2bb4659876a1962355ce5304190e1e28c83868d23086422844fb89f613f4528465d985e2f6467a8a528c9f30445238cf5179d192e1a984d908be1a9c2df903e8b9f08943a1433993620ce2011c02309610ce62e789ec866f0ce419b89568c8b1b1c4f844ed8d8e278a1ddc1871929097618a823681df163c22f84ed09d613a426c80db06f60dcc69b80ef0132058210ac6851af60f920dcc3530c3606e20fcc3ad02f9030e0fc80c3004105861da8a2d0fc609741f3415b82e21a2a060ce1f042a3d62043c64d010e0d441dd82fd0eba030426c8d5680fb05840ad80c100f918de31b8bd5187e18246154637a1ee2f5c3008bd08c67147432884028c63136482b45cf940218244d945c38b8600922e4c5cf0b9200920fcc1f9004110c622f902881df03bc23084312041189e2d485ab0049182e1de86510961158622f84ae87e3191c21941f983f20fc228bcc250a7a145c60d40cb82c21582060c0c1019516fe2e686328ae70ed43a7451788a6145a2b0c15b0041152e36886d7140114ee36b89648a6b1b4436b8ac48a471b1c3688ac88a2f130455645098d8e1b44502450186ca35c227fc4ff0a02412427f82e50dae09b45dc44ff83e211c41a48d5505ca142413684fe8a1307c437a84710a070da406c40838a3a020a280c6d70d8e31da27fc6c7177513960c6868889370d4c52a401986aa295400c447188e20b921d9cc370d8630ca195c6f5012d0a3e27c84c1072214fc1d983fc8197032c01041d986e60362005c11d0015020e26a837106aa060c34987fd09360b3489186110c3600c410c832b0c62020c1478fd303b1126e1aa82cd1a46096c308849a89ab1bd42018d3d0937086432586b2890b41245cd400b82aa0acc00544758c8a0862231c6d7186510ce2e685c700490e0e36e838283e307c4172827f164d07c60f881c50866118a238c28104fe2c12231c46305c911be1368279166d118e13682811735113e19e81928867412436986bd186d10561848ccc882744fc8d141f18eb20b9200ac01503e1002e00a800a8813005436f4401802a1b8a19fc5010c12))) (q (q (ReplayFast.packedGroup 6 0x1b02057c219230d02360d981bb1412023416e836d18762a9461e8a4d21062e7424e8bfb015e30c40ab80f304b21934063831f0646177418e83fb1852147c089845f087202dc0d38bd2816f0d0c3048cf50de20c4a057c36118760d0c29383b702a21c8c3928ba520461ef43a38129029a0c4c05b80af01e617f400a8bd306960c341bf85f7055900561a1868f050604ac2ff82990c0e1b9416082230029127639080f286db023416e836d08f10fee32686e7057a0fe60b8868886db420c3698bbf04c6151a16ec2dd093a30f216ec2dd2092424216ec6d316ea09845df408d83760b74298836d07f230f45268bfb093a023461c81570e6e30a41fd873b17a512765aa826109390fe616e86330e5e0fe235fcb950c3e0c3409186be8e7732140e986b10e73195c20d843321191cbe04690830e5d074e2ee81d30872106c169473786a606c42e3832c8d4b09f41358adc8c670b74319827716ed18ce39c84ed84b219340638321062a1a1412586a486db0db44598c3c86db058c459827716ee0db43a78655077a18c4201436d916631ea16ec1b305ba0db45528c31187a2fec8248b9d04c22d5418d8c3905e20a8c61484d117a50db60dd81b306da18cc39b831b07f309f4596431b8dea0d4c09083f906360c7c34f908d09da1a9234fc4d90b8e10cc34f832b0bf51cde63d90490e5f1e9c36c8263165118ce3198b6f18ea09848248bb68c6718cc5618c0b0e5e2dda319d0490c662e3c59c872f152518ce130826315a117de18f80d886db29bc824826b145d0b7616e8721187a09dc5bb863304d62f0216ec1bb05ba30e46188c3d149a41240e88b9d0aaa155c1308b5506a632141968bd30e3a30a216ec73705ba1b6463942dd8e760d4c63d86d90a6e07441b685550aae32142e686b5065a2fb4352810f18da17f42bd845705ba12dc2fb8c4e8e7731ec39cd0490db22dcc1308bbc8e6f06ec3ca472f9b52093238ec45709721d7a19dc2f91f960cea38bc421087d1c367da8fe9079638fa385c42b04a91c1e25b8ca88be719342f986fb8c9a0072375c6d7175d1ba636e86d118451b8e3688a508dbf1b1c4ac45978d8e165a36dc6d115511b563688c348d97412406045598f7a1562362c6d116b1197e4a9824d131915261a586950c3e067437a85c70a910cc664281d0845708ac32f42a78c3e0a9a0e7c1cf066202a2092c6dd02490e4e23c839301e51b0628a91ad03611aae39d82bc835f117c8814075835e01d233fc6c70dba2d6a2d7c53d0d8e16ba2f1c6c70bc519d636389968cbf0dac863438d8a3a448c018838c8ca31b743638aaa85fb1b7417e464b8d8e29d20d7c6ad0d8a06ba319c0eb00c106560ca838f1ebd189e36b8a308c431b5c54a46178f060e72307c6c70da22f1a301c6d70d8e2f122fcc6d71511178e36b8b7a8b5f1d645be45978dae29ca2c4c6d71819161e36b8bf08ad71b44633455986862e940948d3f0559145e36886d716f113fe52e8d4b14b113b63088024859f0b3c4ac80b9132d084e1a98212898f116432542478076091a23dc5590b690d961b2870c81e7021c079447980aa424a229c02309fd10c633e8602882b14c4565439d89fa14fa1c6c34f02e61a9a190c61b07190c0e225874c8543136c51642318dae2e7a10fc0b9130d08763638bd8841b1b1c600420b969629020c9c6c714a505663638c2e82770d3c31486a4824b1b5c61041178d8e309202ecd750325008e011834700ba0d9c1be84150a0205c41b38225068e00ac09d8367044a007c81082a10b4101de0b4847880bb045c02e837900ba008c08b821d00ed045e01182d500ba01dc299823080ef017408b847b00ee0de208bc11700ba0de4298811700ba008c1a3830f0a120e7402b8159076a04946a383210416157c2d4820c8417087c1f8415980ba045c2848d39073a008c1878158822f008c1b4853320b60c0c35a86570b3a0b5402e83470a9610cc642864b0d4a161c2c490cb0ad6045c1da87070b1d045e263811680ef082c03b41598a7a114c32284ed098205621f0cf6f00010ea602283a8873b1b1c4bf43798dae1b1c50143338d323372118c7a90a9508766a5850883cb1b1c4b440818f6208c411c405d80460174015870106ce08941a38081082a14040b8813b05424082040c05d2092008c38081e5068e4384040850109660872132c3b50665017602e8d3903ca145c13280c080bb008c02e914d03ca1b5c363826d178906be3638ac681f7050c81a84ca81831b5c2cb40758dae2b1a034c39d0b5d017607d81e500460d1c2168435036a399402e81af00d242ec8728a6d033e43641f083a902de11e202ec0750046079407d83470a02017421a842d043a03042a640758046079407d81b51cca10d42168531068e0da41be817106660c248108fa50b6a192c1d18075044f1b5c3688c5481f703ec01181e521b235fc1a3853106d21ad486586a504fe145a07dc023068e140407d421d82e212c4218902081f701dc10e81e5223640a407d822708522d9a113c1e50a9a05bc0bd820319ca1aaa07dc1e5043a446c81490eb0056008c03b8531068e1534622830906f205c425884af077a03ea10ec531004607941a3853d06d20df40de817102f60c2410e842908a640847d283e50c96089a181c369060517260598e748aff1b5c2bf454d8dae15322cbc6d11785) (ReplayFast.packedGroup 6 0xbf217fc2fd18f50586245852881d303a40b04185830a173a0d7c647035d0466148811885370da43b3401b8d2e006a0fdc39905fe113c09480ab03f611f42c085bc83f711f466f845b0c5d008629b83ed0a26111c0fd8021053508561a480131a4634ac2e285a904290b6e29282da8c67299425a8a6a89a7134c384462b98560e4460b462184e62c3204dc533076a351c04d41f3850607cc1db42fb94aa0c5417d4609950e0984548420b84162fda17dc61d05f603642c184868c0f41bc3d745bd8e7a413226bc2cf13d5104e0da8ba2844702e414182e90445071e14182e9038d103e0188f2283f7061c22e81fa87e31ff40e443658f22137c26b82c5033a187c34986890d1a00f412590970062175c2b385bd06ca19a21e9c3d315390d36209840e83d330d40a88bfe827b04f41a68183050a0dac0f4863487a706f455e42a796a212d45a94137861a0d3c3498137054d08ae17889b882bf0fc41e98a68826f0a140af8137031208aa2ffc65f13c917de13b85f584e625c2221c6d10885161e214825480e312cc03841238aaa155c091411b8b0e0e72086d0170236043471b42459c96380c24b8e3483d3334c12240e79f86125c77e40218a260fb407480e700d607a401045e58dae2a0a0fdc6950a6e07ea2cec6dd0db515ae36b8b56887b1b7436b8aa6823303ec08c85290ad50a6e14d843c8ad7070413682e48a53046407d856b0382167413685288b3b0b540e080230dae09b42bac261132515ae0e080228a531b1c130899689131b1c2b544638d8e1b5c63244518da2192a0e9c6c71519046607d811903a50cc60638b950661046636e811907061b54169c26106362d4a08ccb95061a046402a82d3018d046618686c70dba187c35f811904c22d6a198c30d05a7114408c409b8eba112c274809a83a703ec0e982318dba118a0e9c53d01e60bf436e86d704c22d5c0ab8c8503a61ce42ba41618a62111c8ba40fb81f608c45c281610dba2e040f68a8f0a4a1b443638b891716352c0de8b8305a612d429f879b0f420edc3908b7e8463058407d86dd17020b543638b8a835712d4198416181f61b5c5c340fb846207b40b081ab0a521b1c2ce84fd09122a5c5e3819d1a961bd435f85c7176a07045dd82dd135212d45c9815101f516763638bc70ffa28d22a4c4c10a7d14a634d860e8913070424486c71351122636382791679101e1af833182a2132a0d5c23102c20da40d541618da208c41988489080d026e04d816089130c3424486dd0a51122630f87910a92067437a84d7063e171c34f80970d0e16543584331846207b42448331080e1b741a7861f0d4e14641868b3514522e5c363824d17461c542fa81190f42370a244c2310ffa101e36e8ba086631b74548423183da08c431080c10662180c0de85250382134436b89a5176212d42608bb908a62e9c45984890b3a2e4426c871506be1e8421781a4866306f429284070c06189c27e81c10dae2ee44d2853f0f361e743d09023076e16741988b90880f06f4292862b05a6180c31385330382101c01186eb0a7e1e74811824d0dae2cea169c4fd09ee28aa118c6dd046107b60d981ed0dba0b4c0da8b8085a706d4294823112d60b4c2efc6d11741167651891a31675161e3c191a28a531b1c5d141ed836607b228fc6d70da22fba0f6c1ed0dba09b40da89aa89cb02cc0588b4089ab1b5c5ea44c38d8e161a20bc6c7147d07b60d981b50dba105c36b81ed04da274a22fc6d118591146311843888871b5c53844178366105a1f7c0550a320fba20bc1b50dba1b1c13689d687e312d425e8a6285f30d2c17c43ef8f2201521e9c4bd098629821cfc4b515f50e1e27e84f914b50db625a853e85f30c3431286a91e821a34344828919e507b60f68373061a0b5e06c86230d710b4e1b9854885370fb428990750f8240c214cc28303de0edc0a88cda83ff018423c4011802200340b340d59e9e083c7bb40c9809e0e92046c59d004901f6352836c80c3018404681c100f9023606485d10a321832030c061011a07045aa408d838201841398b0680c309dc046827700c22d9406a827704d62ce20f4c39f082d042628c8301050a07a41a783710c5204220e3c2f90de60a620b9c1730b8a172c348841b0c320b4a0b9c51920160f4c1c386290bca1142084c6190212086483883ef03fe05ca084c51902120fbc0e340d58a6e03ac06a42138b8a172c0e341cf8d4e40fc2c081d08247172c1c340d58bd20352030c37507ee0182046c6c916ed0186030807d183e1b4c62f407d80c2307c630806100fa307c36c831b18b901f60308c1f04ee2d92030c08d0d5a11e404681b303760a6c5528a4d06c614a41f88b070886117c1a982250dea126c6488c2900c22fec0e7861f061a048c6188151076e18fc22b87250e0e1bbc60a849f0896026c03e41cf97f6126c614835317a62ba41418daf150230c42fe86a70246136426b8171042612ba030c061039e037416b8bd288bf09cc5aa44438d5a31ea1f8c29b06db2e741338b06865706742e382dc82470d4c09142d785ae2eb2034c0690b690b7630f830709c90a6e364808c85330cf414d4223867a359c3028740834f359c7e582f88247048c1f8414d896218c4221903e82830bec52a8d1d062a092c07a4137826e0504010412b86e2135426b91870d6a177c195411388b2)) (q (ReplayFast.packedGroup 6 0xf742ae415f9ba62d3a07cc0f908e1056e34985150829045e29081168277148425d853e81770c1c0c6868a810f412409d80bb010e0536010831b12d50066010853d0032072209fc31b0e6104ee82480bb004200dc08dc6dd04da177a08bc4b5023502ee0da81bd0175033e1af8151034902ee05d810b010d02ee04380bb2092033c29e87590042021c16a81f10a421c8408b8a0d1516046c09f84f0822f0b5409f8a9d0a6e075c31c8117146618cc1b08436822f03a45d9834d16d5033e04380cf02170d1c14d40cf837a412406740e98a420a7a067c0210da2021c067872101d22574130895a81d3352c16a82e501d2254c4a3894b096a115c1b0815105b103a6074898d1b5e2612074c0e9076e36bc3919023064e17fa074c2611331033e16a82e512ce255c390813f138a36bc4f740c3830207ca043d049010e030436b86dd01dd030601080ce810f06d406082d1209203a4061802108a614840608d39022e14ec085813b0bca0a0c17386d7152a2ac41ae81ef04de1c5481187450f3a021c16084910739045e07480c30042114c08b827f0299045e01086d702b6270c14c897a81d3030c07483050e0103a601080c308a614840608d39004603a429d810b0dae2ac413790230f3a0e740e78ab281d30304061802108a634e401180e90dae0e1c0e881cf0b9a41142fe816502be045a0b2c05f04da2ec20a6c6d704da2b7a08bc1430c4d03a601080c308a603044aa86d703a2073c2e689ed01d24112061d0490186030436b82d10c4e098451240c3a0920594060814d03fa136428a8519018617e436b82611529030e27e818b0042149408b86d70c0e113c38a87a10b4e2e445d8835f01860b6c2178ba6822f045c237414d81820d2428041178a4a045c0a6826f20461e741ce84b5097a2ec20b2c02120921b5c2ba89a4818300842a58535035e114c29290490182169c0b287a10f361c8c81180210a960a4427e839d04de33d425d84bd0afe089c0fd86d118c506be28b86cb0042097c2a541a583ee133c2654165837a110a08bc0df227e045a0adc999054626920a6cbaf0e3a2eaa08bc33d018a0d3467a8b6281d712d420340e98bfa017a063c64d0d15021e17382c280d71b1c2c44021838214f403582ff0dba021c010806b0dae07545ea409b8b96171420d40878dae01ac29e80f30376008411881b3087a149414888b3088e293c8248157173e09845ab84c70e6e152416d80c30292163c60b406b8dba026c043802100d6031c17e8117043a04643fe84d10c3e06740d986bf061a064c0ac867f0d1a02e4075919d04960a3c18186c7183501ae063809b010e1a4c0a68d230a3206ec0c981b307da03a429881650ca246741dd815900d633d430687150b8a1e8408881a5095e182c165414d8136031c043811709f206ec0c9815b093605640d98651233a33d438a90230f421e740d2860b080613642c7814d0a7d06960a48163034a0d7c106415b818e077a0a6c6c72005031e04d8259062a193404380c7029a06bc12d859502b506be04d8087063613b20a6c259063e06bc18a864d018e0534318861b0d4d0756824811881371b740108383010e0b4c2424087804214f423c80872326026c08c81378dba14a204dc6dd0a7a11e401080870726167429280c70376173c090809b0bba16a406183fb08bd021e36e86d4804314f40ea802103820bfa010c1c103aa00840dd852100aa1b743638a5309fa021c5ec84d1026e056410684b50a7e1e6c3d083b708f9021e0ea8055010e126c0ea86dd03bf1b1c310867e810f06ec0ea86dd0d8e0a4404341d5a0920082057c371042e221c37c81df0b1602ba0a0c6d10d8e2fca09dc6d7153d042e36b8a0a8043070436e802080bf12d411f4021804214f4363805f05fe2e8c085813b0936098433f413b8a7a0bfc36381bb04c219fc04386f50655042e363805f00422e8c0d986510376083408584d117b20a64586410b841a0edc3d0879b0d8e294c0ac84b50275021e52984fd0a4205641cf865c80bf1b5c01081bb010e2e7c52781b3087a05045fe81d100be2f5408581cf04c22d5a085c4fd0a42122c2a489810215050636b81bb149e05042688bd505322c220a0c3b70f421e6c27e85210916260429f40878e4200840dd808703660c9c18d86090416075417d817702810756245813b096a0a9c1308b98827713f4290853e810f00840dd8521145229040d983270636281c524820b09f214fc25a8a4b09a228dc14c8a1280bf0c04142834f027618a415540218a7a11e424e86dd0da218d425d81b30b3a15dc01080870a7a11e42458ab9174216a429b81210896017c2ab80d9063e144c29482990a8d017e0a880870a7a11e415e8547064a07bc14c8eed0a5205c40b4805f06fe144c0ea86888c2b1854344429985ce0a6230ac6150871008629e8479093a18bc0dd853d08f206cc2ce85cf09fa122c2bb83b70e46408c02e824d01561ba431a86d10dba008455c4635837606cc2ce85cf09fa101c2bb462f8dba1b122bbc6dd0aed173e36e86e285330d8414c420b8f361e743d09023076e082a21bca65086e29122dec6c715c516a63688c188aef1b445ff45498dae30aa294c6d117ad0bf617e821c8a270d2c354441388262a5a23ec1b31555111e1af835917f90fbe3208576839f0d4c28a81ce873313dc2a442fd87de) (ReplayFast.packedGroup 6 0xa042d580fb075e15bc06c84d90a220da43ae8a2917362e5c5d0810b9b5231e2083c5ab050203ec0d6826d0a062e3207dc0fb020d04262878402820f0dc439940fb88ea464207cc315215503ce03783c080fb004c03e40ed802607fa075c61d1dce3462074c01303860182071c3330d55037e206918e81b746843a440cf8026038c00989d10da627f2060c26b134d02be324828c80ab06fc02a408381061b4c35e8c40810731fc3648c3e80d71b0c36c8c4280ab06f402a86d300d61b2402a406b802602bc035876d002601ac04180e313fd02be00980e300262744043c013010d02ae0098c82810f1b644fd406b80d606fc00980e3134501ae135806a80eb004c071406b837a06fc02ac01301c6274201bcdbb12bd008e2f483710f8d00864da8be70ed628f200cc28104ee263200ac35d0029004e29e801300d600dc02a82ff00321ff436e821c80331b74009801900d600dc32881ed06de0154349853d05fe087430f819d061a008437a8185044a0a1c0f1828901da095a010c06b006e064c009802300aa08742688159003219440f680210cfe045c07c4023806e01ac0108022806f1b748248075006e01ac0a64075803201ac00980750db500de00c806b002601d421e40198dba004c00c806b043a14f417f80550ffa036a011c6c713ad006636e8019004600840d0806b0a7a0fc401080370032021c011806b13b202ac0609193027a02bc238857701d6117a060c06b023500660358013026e008c0d08018806f008c0358013004200dc82486dd027e03ea043c02300d6004c01080c1058a00dc0678269010d033e01080c100d6008c16280370026037c58c80cf0c5d037e01080c100d6008c1628037002613ec06f862f08a6042c03584b50976117c08385a881bf0084060806b00460b1401b8013019f097c04340c1804601ac0098327026d008e36e806b019e049427c853d01e6004c06f84d100420304055810901d2008c4c0810b8286021a084c53d00d603cc00980df059a18648918183069e0304117825f071a367401880fb045a2d7c24086b2819f1b7429e806b01e6004c06f834f0a321a9c30c81231a72134401080c101d2097c07d81730212086423889810d6618e406786d717f903a6035856a81bf1b7426a40db80421c4a055c0211e8e01ae035810b01b6004c1a080aa81b7037c06d8021036a079206fc06b02160d0406f806b068a042c1858c8d01d201ac010810b01b6004c0b080fb027632140ce85c705ba0d8408c879109ea134436389f10356271a09dc30b06c9042e06d806b002600841bc83090216178c38080aa8217036c010837904e21532074c0db01d206d429140e980d603a406d8585004214241ba802305f20f4c009834101f6114c1bd84b5028503a6010806b01b614242c285af0682008403580db0a12004c08c80fb069a06f422840db86d201ac1a2830906f901ae03580e9036a004c3638a9a80eb036c2f481ec80d70084035834900ea042c09d8d3908a6050425a81bd002613fc0a18d5501f505060a0806b0216352c00986c717d1050609d806b0636042a09dc10b00d60d246aa81bd00ea004c07d85a70e46408c09d8013082e468c3638b48827701d400980fb0b4e1c8c811806b0216352c16a813b168a468c51d413b81f6169c3d0879b0a4a097c50e8b43096a0e72085c013098603a6824807501bf004c055c26d01f501d6035801300421b1c4db80870026008436389b70dae26cc130831b130501ae00981410a3e042c0098141010e01d412f806a810f412407d407580261b445a3406b8026008436889b48027021c00980550dba1b1c010806b0cfe008c1c1852113ae14f417f849b02b212d469c807514a6147469e84031e3a1bd429f879b0f4240b40a183b71746083410d8d5a80eb185c67a406b810e004c01086dd0d8e09e44eb405f8b360b7a009c1bd01560d24043805f0b2e3554009405f81560d2400983670ece02ac09d80870042153402f846304de1c543d082730bc6114c3808305036a01ac1db807480bf021c69c82710bc5004e09d80ab010e008400985971a9606d402f86c709ee28d4507814304be12d42298a2680bf021c3638a66802704ec0558375010e00840b28d4b036a004c02f80df0d8e33d4811879d09fa03a4546802308a62b041b640e999ea1c543d084fd0b4e03a459e40df810e15940d281af04de1c543d080df0d8e2aea0d7c0870d8e316a02fc08700be1b1c130841280bf468c38a87a10b4e021c13985bc802702ac0b281b51a960c3c1a480871a72004c6958d230a32171435385fd035e06cc02f838102221a2c2cc837d09620d5c0a482db03a506ce04386c716d906be05583490a321a9c2fe81651a960c3c09d825f23461c6481187790f3a069402f81af0732130426941af810e1b1c5d482151775069604386c71769059609d80ab010e180c0b2846304de1c543d085a7036a01d20b2c0871a72097c2f1413b837a021c0108379061e04ec38081a50d8e09cc4bf413b8042021c05583790dbe352c09d87d102ca0694074c0e908a5069604380210ce9059601080870d8e09844d4413b810e008432240ab837a021c22880870b0a0c3c0da80ab0042142438085af04e21072055c0870a46149427e80210a12183c06f87230f42408c3cd826f2346113c67a84890b5e02ac1bd84530276)))) (q (q (q (ReplayFast.packedGroup 6 0x741aa834f06a625344d5833b130d00760438013004e115c25c838b0e4e0dcc4dc863d12bd004e0438013037e2532009c08701ca021c009850f0a5e272c04d801d0e660c5481f8581040210a425585f10871026e04388b31372004c28784650cd617bc04d8165207e18a41a989ab0446261a04dc5ef0cb6021c35084330f1a261c130899a8027021c287852f0d46004c16686a71356253418a83530d6a261c05c84711166026c4dc8223139502e6043850f0d4e0d4c4c3852f062a1ad4166894d002626ac35181a7038e02e44dc8213139507c62fe86050c0226ac009811883c7143c04141878312061c04a4141808a05020eec4911cb5075e1a5823c81cf039c7d441d383a625c4133899a83a709fc1368ad8839f0f0c1d8408f8796023a042c085011d0706262808e837b12fc04741bb896e023a0dac3c9011d06761e3808e83270f1404740c386be030a0a9c2cf02a5050e0a18122827b04f408c41838d2a086208cc11913a9004e0eb801282bb06ec02a412183ba004a063c57d0191009e238802703e1001e03e825906461bec19885330c9a1a542f98121063a060c10a832102ba136487c8171000e031a0c2c9ab0da626d20aec17102b9060e03e85f30c9a0fe20b2d03f0f161a8a0b0c47122e207c20acc4490f3215ba0a9c1d316d102d60da80b4828716541258353086617c435341319606284c0988ae4827711dc016410d8e1a0fa40474093954e1b2456340138026024a085ce4f085238e203ec1cf02161b4c03e818304e6058203ec07500fa021a085c075010e01f403a8087039e004c08c8277030903b61f381e3011d02ae086808e812702ac04340918722023a043c055010d023e0768091037a0244076808f183204ec60d810b182603f404982590325042e04880ed0276306c0ce810b035a050c047874a8217054c0e083f702b205940768091011e30640ce8227021607f20e0c0ed01220704607408f812203b40ce813b011e306a0e0c09101da03940ce413b812203b435e8c1903820244076819d043a02ec072813a843b03b4048819d043a06dc5504227812203b40db819c843b07040768091043a304c0ac819d0d7a30640ee864f0e2a1e8467381490c1604245a6827315fd087624586c302860244076819d01ca04ec35e8c1883831b0c0a141bd843a06720c9c6cd028503b60e281c101d905660de8091037e06720a6c4590bd902460a68159011e02440ac414d8d9205320acc0ed002605620aec68902ba1a2a0a1c22718ae050c0c98c16828707140a14227844e277c1369049174d089e0e18142827706fc36481c5036e2a840b2850f03ba071410e8bcf181e304c137813b0e2a36bc3d0815319ce052457f805f04e62d3209dc08f044e04ec83d86c9169a09e410e4227844e306c0a6c14d03860a044f14227838a053210ec1c503fb070c4e4410b981e042c55041d589b213820c7c52b031d02d64a480b5147106d627288608367143c851903f0c220c642e141ab939a08fc4d541938d5a0752048c1c30da60a044f0408f804e070c0489049011d02460e180270122090c0e1902a82cb05940e281c3148e0a044a7415382a62fd40e281aa82a707f40e181aa82830e9414b83a281db01d40a040cf844a008a043c1cf0366021c0a981b5032606cc06780ec83630c340d840cf8636033a0c9c1cf032609dc0d941c999ea1bc419f4153839e0722076c0ed02a5074e11781d309ad079634981e484331a4c10bc2170da61b24502420d841608344e9415f816a057c0588a48842f275435e89d6842b142c376420d8d92280a105c6d90d86275a0ffc26d05022e6200dc6a7207e006c2df417386a2350a05ac0b3016a05ca0fec281137507e669781f883f706dc03a41f7808a449a0f9c6c3155507be3648ac883db1b4c63141eb8002406471f41e58d2a020a0acc6d302b1078e71f8fe907923f3a0efc6c914e9076618a878683731a24017868c81c31b3461040bb81c205a437b405f860e100c0dc855f0ca6017c05d41d78a1e15a20eac6d90d92315a0c2c1850026064a0b9c1d5143e05cc0e18281128907560e2817283a70b3c0588a5e8007000c154415380ea1b240a9416180ea151c00981608363188c35c868880fb070403e81c1002606c20e8c4ad1e7d06c6841847882270c5c4ed406188b2143c349852b0f1e06c408984f30b7607ac20d832d003a167c3d24013802601820e7c013179506ce00989d0835f004c26441ab8026300a0d2c013156906860098c28833b004c60a4193802626420c2c01316e9060e0098b5482e7004c51141658026295a0b0c01312f105660098c5082a7004c4ff414d8026314a0a1c013189d050600989dc827f038c808413d94a202cc611413b8d923042041c08300d71b340354137844a322c81241258cca054a091c5790eed046600981c31875045e35e8aa8804b1a5c34c8024820f16ac0d68107089215bc06c820109b213d4288831f062a0d5c1b983690eba046408b8123024a04dc0e189d4826f070c4af81f1129a26e401b82990a4e05443918559135504960918263022d048e0e185ab01b20da42248201020e046e4be86d312e1045e2d5844901b20da4100810701f6070c08b411981b20c7c66c8683003a17ec21c4117934e1b4c4cd41078ae216ac0ec82810b5603ec13681070a062a42083c26d020e) (ReplayFast.packedGroup 6 0x30741368b9900be1c5413780d117a1017e0d083530f1a30bc3d081a119ce052428786c31856042402f860b17f2054461340d182421b0c61540a3836e0682045c6bd1859007e23080a280370d4c806903f086617bc2b0400582c601f400f81e3038a07942a1810301a2001404581ad01060dac0158763044a0d4c00d408b80fa007c2a1810302c6022c0e2853112d600ac0f38353201a40fc21985ef01b5079e0b1807d003e078c0e280d10105078e0b1808b060e1954275866283870a04060413998461b24633408b8cc2327200fc07d038a14c40458544800b01f40d18cfd02c601f422c801f09c6142c79481c5020610840f2843f031204e4847873f000906b60d585f70385021e043808d1395021e0f38087135e04840f94087810e023436c89ca810f02344e589e703c627a40f78961010e01544a8821d13d606b400389bd05ca36bc4f2827720f6262a10ec6c91395078e04386d303c507ce36989e883df06dc04341e78db2279a0f1c1c51395071e4ba809112ed070e0e1808d130d070e36c8992809f10140278711058d069e13e81d280eb01d47fc41a5838a01f2098c2af0261067e2138abe82db019c80d4137826e3ecc71581b51f4d03be07789d304d6269208fc11f140104de09b8e33032638f209bc08f033a3f32098c1c70671047e36c8118822f37f40478eac82271b4c0f74105822e2aaa081c1c300f9024e04986d903e504067df8faf036a38c207cce4d1ff206d47ee40cf9c9a3f140478ff8814f029c71c8e47032638ba053c0a71f7a06d47d640a7811e06747ea407580ea3f12052c6d903d9022e459808103c601f2040c65502c618c203ac1931fb901ce0dd823e80db040c721404983e2012406781aa809301d4036852d009101b603a8449004501263b0821c80871a3480880c70dfd008e05280490046199c02184b300e603b2021c049014a088c0d580230cce010c0f8822504a60c7c18a837101f208dc045810d010201b42e880828117088c0f881ab044a012405280230cce010c12980f900ea3cfc053808b0959029e11181f10356089402480a50046199c0218253063e0c5411b85b500da418403a406d99e20a942b18145061a0ab2021c43501da0ee43c94023844607c40d580a5009201d407e806d020a008c12780f903ce3aa40808e84804703f40d581f100da0894021890706a6378401181a707c2154a036c225094e1ecc036823b046e02741a9804520c212b2052c04902da01d411180fd014e029483081ab03e208942a1811f020a129c3d9823b022608dc256831504e9047e112852d085a241c18a819f026e08f48064105844a09541298de104b903960478e78814b01d41118049014e02940f881a5026207ec08f80e5020a38da072c19301c907ee215822a826306ac07e802f07721e4c2d88599026206ec23884b1020a38c4234819302d237fa082c105011e06d4739413183560ee42d885990f2639240828e77033a39f208fce87020a3912072ce2d020a39e2053c445014e06ac0f88583044a020418a8353095a1ddc32140a7823e1ec411d81aa814b01d411181ab03e202941a98a550f1a09fc11840a5844606ac0f882250459012603a8223037e07ec07e80a501ca035c3328ca5014e008c13f8049046a08c40988a550aa504c607e81fb014a01d411181bf01ca089c0d28ca501ae1994053802304fe08c421690dd008e012c117812105022c0409880911da508c61408b0d0d862c22117c075044606fc07e80e501ae07ec0528ca50cca029c116c023043901260fd8223014a03f403a81bf01ca329406b8665014e008c13f90dd009208e41a98552844f029407e8075044606fc0fd80e5194a035c33280a700464374023804b009214b4113810d00e607542a2908f0a1e08b42778435005e069425584710aa606ec75e422d80ea03f405281bf01ca14b411390dd009604342a2850f03a103960728074844f00fc39640a580ea06fc07e80a5007e0274332806f0ba9034e7558ea503263a72052c22303f601d40df822d03e2029411581ab044a03f422286650b420c5401582270b5a14b40818543045e08c480685cd047a0954220870520be0bdc1fa85a50906034c25581a508e200440dd8244847b108c3a4821a8463088c10e422f844606ac0f8822500ea06fc07e86650b420c542d6903f043b09fc2a940a5844601d40df822d035607c408180fd1932326c0728ce10bce08942968665014a168408683150ec207442d882b11a210296332804b231e034c10e80a5042908b603a8223037e08b407e81ab03e208bc753808f036a3a6475091611d5108be113822f1d3606741158ea2845f023c0da822b1d2d08b603a8223037e03f46fd81ab03e237e41138df5032637dc115c4b30b0d089e112840d0102199418a85a08447071403a421d8a5a086479c9050843314b42ed904b2179084e7ff81931f8d03be14080ee832b06541fe413d81fa04f435e8ab683fb09b451441f181fa0a040e941c7850218da0d5c27f04f20a0456641a78b6e079c11d41a5850209fc581416581ca01f205cc44900f9026e0ea80a2811b07140434027804e258c53f808d04f62a8a046c1c50349009e0e181a4803b17bc0464013810e004c013801d1396026c65d87270456257a04dc0870026009c25c81f108ca0d541a781ab129900760438013004e)) (q (ReplayFast.packedGroup 6 0x2c02b806380723dca02bc3df1ee5002e014800102de002c02b83df1e15015e000816f001605ec020c0391e15002e014801702ea096c0d2810300160014020816505021b3a020c9bf0122079c04340398b6a11ec13183be8017018c0e68029002e00040b7817509160f541ef801f012a027c76d803b001500a60008fe902de026c0c783b508f5008e0b78071000a008c1248ce502de01c405c8004804705d40b78071024e001404a809f030e0ad400b800102f6122c76f8f9d1e1e3fb41ea84b11fae1694032803b023a055438782b3094610043b482470aa2072c0e78f3b05163f6200bc0011f7e008c1248016804705bc000817b1f0600a40ba8ecf1dfa04742458f6300c6055415987690046122c0b68fa880533bf415a82b900e23d8a011c0011b1205d4767816f1dfa05ec7c18d850206122c01181e307aa0014729842109663cc421f8f63041e0a4c7e1402380023eca00bc103002e00fc011802900de0ed404e402982de080a011c00102de01fc01184b0802f000400b8fb2804701047dd401782c605bc21490210002078c7de81431f7500060bd80170002008c7c484291f01008e0008103002e01bc03b809d007e00a400284b31ca605d40b7815d0916015c0118f171dca398c0e68063023a0ae40aa870f0802028474984351e6d008e08181a5036e05740ba816f04b601dc00280171ca612cc037809d007e000402b802902f6122c14a802314f201f40e0846b017e2864575897b15f204b4157808900720ae415d8e591e0602c405985a30bde2b4c1d38b1a8073072c7758e69029e02b405884090e5600e205fc20f1eca0adc7b440239ca612cc037809d007e015c0038023041e04c47b24023852a02fc0118970817f154c09086c915d9015e75a8ebb1d86395c10782b9142225bc059816315e50006081801700de01dc04e803f000a12cc729816f02f605d40ae80d3029a00040f1842100ae340c6828eb91d8a3afc21f820f057219ec05f405780ee005c081815d02ea05bc7298005096601bc04e803f01a60534000842103c6096c0bd81a5091611a403e868b01aa058c02b40d58d7634cc21f4057891611a40d2800500fa19ac0d7878920ce05ec346868b0842078c08180d5077a1604012843f00ae107a03ec07d02720bd41758c0682732bd41768b1e81ab12cc72980d50046071a000c00504b6014c20c800102723b5a0a6c077002e05ec098413988d23dc410781c7162e2bd450a80b305723972069c077002e05ec06981318b3216d413185b081a701dc00b8005096605d412d816f02f63e547ae8d6d1ade3b2c77981e3084211a421f868b1f3e19c415f8c0680ef0ed400bc017026a05bc00b902109b208941ef81e4802f05bc258847b002d00ce03b8fb4802f05d4098816f000a01c481084d904b605ec0ae8103044a122c0f2801707ee049409c8fab1cf23d947c28eff00660734031811d072a0ae410781551e661c3c6f084010142034a09cc19308d23c1c7c78e7f1ed60ae44df80b3148502060408138802f05bc81084d9044a079400281a50206079c0248086801f003c00b809c82633b440c98ed481473a1c33d8e7081031b4c35e8c2480ef064c7e74069844a096c1188169028a08448864053844a099c0518081029a0694029806900ee1c0c2da810d21ce308431581311855028e040814d0206014c03b80a3010e01a438185b521ce04340f689ec80d30204112806904a609a2051c22504a6028a0f6c0910263119c1c240a380a601dc040814d034a040c0ae85d904d201a4381810d21ce05d40f690e71fe6028c0598e85046604c2051c6d314e101a61da8069014509a62bc81230b6a174c2dd8a2c845f1b4c08f40a3a04205bc076406989d2014c03b8081145a09940b780a300d204d203bc21d08b208bc03b8ee680a7020411281650346094c029408184d208940d281e501020122134c007044a094c0d28103042d096e22c825a829b08940a6826783420792034c57900d105360b8817702f6053410481d5031e1a04086858f0e050536112825302f6089413385b51b660434381821d0299099e0bd8d3b02e2048c32c42638af600f4344407d98562c0c61382ef000a2fe200fc01f00f9006e00d807c84bf410403e4141828201f212ecf2900f9026e04d807c8087010c03e425ba11e01f210cc21900f909662b8807c84af403403e40cd819a01f20acc15900f907560ea807c842b085403e418f831e01f20d9c1b300f9095637e807c817702ec03e406180c201f2083c10700f9094e3b0807c81f703ec03e4109821201f2127c3af00f909163c7807c848715b403e423f9e8601f211ec5d500f9068e0d1807c8473153c03e4209841201f211bc63b00f908d6266807c84631bfc03e4201840201f2117cf7d00f908b6807807c822b045403e422b8f6a01f2113c6b700f90896295807c844714b403e421d8a1601f20f9c52f00f906de0db807c83df113403e41e7888a01f20f2c54500f9078e2a1807c838b150403e41bf8a2201f20d6c50f00f90686286807c826b01f41da8134822710a4385410582260412055c3e5015506562b7807c82c7418403e40e98f46003482e40db8ae6078a068c50720461dbc0ca40a38b060ea202fd18d0476160c3bb40278146068407489cd06a6009c617878d03fd009e01381a101d227340df8a4b1a72) (ReplayFast.packedGroup 6 0x162014c0290b1901660fd81a50092069401dc103034e00ec0e9404f8446099c019817b021a013c0588796809f06940274051813e1b24045404f80660594027866309660004003822500b2094c02881eb0aa5013e0b2830d0066198c02780630f620194016847f02e20822032c6630966000400386850aa6104405e806480c7198c0b2804f084212cc0008007006a154c05e821503c610fc3428b130011013e1de810903f6007a019c1650d0600f40bd800880531b4c0ef400d835a0112002c005001a19ec33b86730052068c10e866b000200cc7fe8fff1b7e450c02784210155013e32d866b006636fc10e8333021d00ce03081a300d20f642da4029800a412400680050cd619cc33b867b0066195c32d81a5005206b400f8433073500a60b286770cf606943358673001a001401986571166122c04080290b6a3ff46eb8fbb012201f2014c6570cd600a42188dd7026900a67fe802901720a840ca40398cd602fa014c657087202e42be802904c900ce11286b11ffe40142da857b019a18b41008039009d001600286d90d86069460082ef1619001600681a500d606b40ca8004801b1b640d28033001a01ac33586c30766300417481b717b2024c26882f1185d003601981a500d606b4349866b05c61b0c36c81030416018c1798bd9050a081c12f816504da2e8c0ca836b0152103c0068e23002d018e0d280330db21b0c5864033834a040c36c904903a5007e081896a803b36fc65081b51b41005e01981ef003e02ac0bd801d00ea005c346807f0d15005e01981ef015605ec00b8377034a018c4e9827f1611018e00e8075015605ec00b86730cee018c7fe807f81a63fea00ec0ab02f6005c0b780cf037606f41bb80cb1e0e124403f80d500ea035c00e8fde81af16e47ef40d5834a1a342438c2a8197064c06540d38b720072067c1750155032e7d5848f1dfd02fe366811e817b066c65140b5843a04fa010c1a5004102c6111825480432f5c54c80fd02ba065c0038721047e2fac5e681a1076e44fc01040ad87c604da052c1a50103040c04080a5010e1c8402440a5814a038461140798ba6126c2eb405199e201442e0858b231a0c3487e834b0456051411b81db08ba420403c817c803b160400e407980f206dc0b340a7937205444af407b817201ea050c1ad0b21027e63886d3185d021611184f280ef165411d80850dc201dc2f5404f835a013c81f409d843e253204dc09b013a05e473e409d891a077204dce611d16123c7404095834a0236081847081130d0c28287bd0d39021611d90551a1d01fe1098fe080ef08a40eb407181221722037d0dd04310166000810c80af096c12e816b0155013e18a9178807b15e40e885b1045a00c201acca11b7e023c6c5400d850a01ec81b8ace801300340048035036a3faa006c00d00123f4201ace410013003407c800d014e16d4017803d001a013c7ea80351dba0024335857d03de078c0f387b118123d3411a8161092e3c340b88f9b052a04cc7a28f74806b371401a404f807a06d4006857d0f263f8a01ac035009d00f60f3803d001a03e40538e471c7207bc60480570d0216d202bc21d001208d42468160807b003407c80a722ee37c47238ca703de00d4712805703c6071401e867b1c0206940ae81e70f6230247088465052a01bc0ec839700b203d403889b280df181c32080b480b307641cb80f500b202cc0408d1917c9016651f86c9146d015e00680f92076029a027c1c5007b013c063400d801a0e3c0678059007a0eac085403d80de166402c85b5085610a421081ef001a0e3c02b8035011e00f403b808502ba045c07f81a51d12035c084855280ef003402c81ef071e015c043809100de16d42148421006a00f4046842903de01c60388d19042d00f611184e7211a00f414e4071939a1b2436989f113de089c81f406f83c60166720800d011e3faa02bc1a103ce4302006c165001a37346c8857d07110036006803500b207bc210842b00ae019c037821501be31246048ff900ca3a347708eaf2012002407f846b0cda1a144f6406f885203a4803405780b210ac214842103de088c00680351f8a3a7c2cc85b500ae01bc04280ff1cf6078c0d2815d01ae13cc3328109040a139c2a9406f9e023f142cc85b51f7a07bc03782e5092200bc004406f83de001c0f181a5042e02f40d94057806a015a02ccfb7006a0164037821518123fc2037c0e91fe1016626d8044801b00d47178e4d194e15f40b283a1074a087400687a3044a01643764067805a088c210847680c7084c7ed40598842079202bc1e3033d00e62ca824b0246042421485b5085a0562011c0230202064c01c40458446079200bc0171f1d01060738041091a123c781404180b23be201dc26b12d900ce0198fe88073067472440239fae04040478e3a803f069423840179f32064c7c2400b844a032c2528189048100060008103001601140ba801f02de040c000800b002d007e0a0872d0479005e1ed809a8017011403783d1013900060b7817b0002002c011801700820ae401c8f98802f008c0058029002e00040b7817b02ea122c1ea83df003e025404f803b1e0a0ae47c6403b839a019c2c981cf0eca00ec15c8f0a80773b24778803b023a1002011c0290046000402b8001004605ec0b7806280cb078c38b400b8052008c000816f02f6))) (q (q (ReplayFast.packedGroup 6 0x373a000c01902ca069401980070d161a2413185fd000200b474880c720ba126c312807f014a01640828029014205f4004814919ce1c8c811806f00aa2f5a000c019000100263e18c428003000401980070d16098c2d885990b2a008a000c033000e1a2c0b281a50012126c08480270b3201ac0b78001012201040464009800e0024019868b04c605940d2815d0b62003c05080610b3205bc000809b01190026019868b04c61e4c2734007800e0594008800100120b840f080168023059400480330aaa098c00080f3002d0026019802d04a23a42003c03302ca0024016849b04a2032400383ef02fa10ec0088043016a084400e401188760594019802d04a20e940088653031a00941f9802f03520074053402f806606e2004c009005e02aa004c15d02ca06942d18109014a012401480a100c612840048035043a01440f18070806b059405281a5008a108401a8051012232f465f80848013018c25085a3021210ec0ae803302ca01cc0048045084200d40be8079008e06240a3808503620092004c1e300a60022031c1a502ba168c0848049005204140b280a1014a10ec1d58639006602341e0852700c605f4094803f0e2a1c6c3bf877100d23a0c6658499198e10840f18455010901a60b285a3021202940d281bb00a202c421483fd011e37ca024c721034a012202cc613042210e4273400780661c840038059018e0b243aa905c80b300cc39080070d160164128847f1d221d541d24035847200cc0b28001008601a401a809c80cb02e4000805321f201942f085ab0221013e02281a10162013c0fb80f70d19004e02281a10162146c254868a8007000c00940a7844604ea010c0210025003e081800e80e301c4009401b8446006a050c13d002501b60368012813f040c09240978356004a024c0490025021e0fe801280fb040c0e94079820607e2039c1030a7101be137801280c7040c3324061820634ba02ec2230b65015663c8012807f31f4009403d818a004a01cc103075900de0598012806309fc009401f84da004a00cc28100250056081803f00dd004e08181a50032004c0db895e802705740818019034a253400a82e5003e004c2fa89868027040c00c81a500261ab41068217024226ac24d822d139a17f4039401f8206069400986ad04b2085a00ac103034a00644a680130d5a083410b8121135606b405d89cd19ea1c5438d87a10ee2339c0a481950206006400986ad041a085c05d89cd02ca021c048860b021201741fe4013834a040c00a801913ae040c00c89d3003e004c82489cd133613444d581b700c2257c17282610546261c08a89b8803f040c00c803913a500560818019034a275c00f80550029007e18d801e802b040c0d28019129a046400a89cd006207244d540318206069400c894d02320d0c00f81b712be0c34018831f0e6a00dc30a84e6806f040c186801f00620c7c39a800705ca00640d28721137205940438097211a0cbc3dd83130bfa1a34083803c80630b5c8bc40158206069400c9049133604644a6800705ca1c8400a89ab02ca08e43204015820600644dc835d06861a3c0b28087036e257c05380370a4e030c5d287230e4a08843de8747002a0c4a00fc103034a00644c3810300320984824899a8033040c05080a9003e0dd401886c913e20064095806280631b2408180a90142187452a8d1902ba059411c803100fa01644ac809f044d00c608180a9014234640b2849b006202ec1728a55066a0c5430e815d036e0dd40438239006601f402c8d2708b6098c04f80d900f2054c4b4866901a20ca439181f50e0902860818375041a040c36c8375209203ba00fc0a9035a065408186d9017a02a43648a0308ca0dd40b28087014202442da8201003e0b9400b81bb08523efa05ec103015206b40b28087032a024423280a1006602f417281bb06ee3e0a05ec223020602a40ae81ad032a048412986c906ea007c06d89b712b2271c33785fd04ee08b44cb40a9836e057408180bd020602a436989668153040c0b280870a0e02a41ba86d3042e08bc3908007138a0b941db8723204606441268129132a02fc0c2837f01f6030205fc1030cf218e457881c2817b1b4c4ab405780ae005a054c103066d00560bf8014808708740214067879a019a04fc4d90285027610e80e281170d8c357406b834a01aa040c1ad073501fe0df8172802b04bc00a407d835a03aa03cc10300f20d8c1ac89d680f3040c4af835b12d10176081815f013a021a001c6ad00521c7c39480b3018a31f4283876b04da09bc02e8335025229ec5d08bd7050a02a4180800280eb013c345406b8206021c13f8b00803f088c0d68693048a0184003904902ae16d40008243003e02ac213801a80cb02e469d405980661a32016c033181200b4346404f834a013c0bd80ed060e12cc186810d19e200cc0f582590aa5013e0bd81a5020600cc0f98255021a093c8c682010e4203b425981eb0092046a019c033009e01640bd80ec80b305ec02c4063820607fc4cf826b1399016602c81a503ce013c01980ab00ca018c07c4065820600cc027801d0156109403283070092060c10a840b01f101960f39049084a013c01983070206088c00e80ab0092060c09d80f90b06102c03c86850ace157c33440638446156c2c18079081501660d2803b83e200ea027c04f060e) (ReplayFast.packedGroup 4 0x2421082150312052c01c825a8013116410e82352042015c025800a800f0694000801900622c22000c0010007069404b4001836e00640b281a5000202e40ca8239001a07540df84dd09be13d405280070006041c08280290142014400790f9011a00540088013015a0eac0044015834a00340bb8171060e1a0c00a8efb1d6e11b47844015811a05440f486bd1801002622b81a5001a1a242fe8009002a05240be8129007e1c5438c87a10ef22eb4239849100d9005622b8527001a069467387230e4a408c04486ef19ea008424f87630c7e2ffa007c0b9001a08e40d2810700a206540df802902ca02940ea86390022004c05683ab001e01940a4808d0a4e115c24f87810f0a408c39483110079003e34080b9032a136c0ea81a50b1e02340be8129001e36a401f4013832a06fc05c816501320f5c00a8dcf024601da008c1a500f9003e094803f0e2a1f143d0867d0c7216ac08380b9001a0694007805d01ba03c45d68c43016e2f62007c1a50436022c0578c008007001c0b280b9001a02940ca81bf034a04d4086807502f6012431c868d020a00a405085fd0012022c3e487cb0112000a003c1a50172003411c8165231a001c03a804f02e205bc009868d009a01246ed8552800f02e400681950b560f3c115804b0472065405c816500be)) (q (ReplayFast.packedGroup 3 0x69400c801f1521000600181a50002024a001c00702ba000c0d286d90d86294c82480108007000c0b2800500320694004800b003e2e82005c6cd000d00260009049010500160d2800704b200640c58181001a01ac28380370012002c0bd8005013e39ba005c00101020d4c035800f033200ac00585b50155002e005807b022600ea007c0070002095c6f680051cde05c400985b5001d004e72f8cc719921a4c02d8067014e056c73e83eb012a124c24a83fe8013001c00080810b8e0d4c34981bd03820254013832d0b6a0ef4004825d02e2028a008c019010d002e1de800a801f0394743400b835a1a4c213801a8013) (ReplayFast.packedGroup 0 0x6dc00090490006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27272 : (runProg 6 (evenMask 217) (s27272,get4 s27272 0) p27272).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h24 h56 h64 h76 h80 h84 h103 h108 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u64 (R u56 (R u24 Z2849 24) 56) 64)
  have u54 := (R u64 (R u56 (R u24 Z2855 24) 56) 64)
  have u52 := (R u64 (R u56 (R u24 Z2858 24) 56) 64)
  have u40 := (R u64 (R u56 (R u24 Z2860 24) 56) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27272 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4031,(R (R Z7824 u54 54) u108 108),(R u1 Z3 1)⟩,⟨Z981,Z4901,Z981,Z981⟩,⟨(R Z1949 u54 54),Z5662,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨Z2958,(R Z6759 u54 54),Z2958,Z2958⟩⟩,⟨⟨Z147,Z4367,Z147,Z147⟩,⟨(R u56 (R u24 Z1221 24) 56),(R Z5203 u84 84),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R Z2183 u108 108),Z5954,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3087,Z7007,Z3087,Z3087⟩⟩,⟨⟨(R u24 Z356 24),Z4616,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u76 Z1442 76),(R Z5364 u84 84),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2335 45),(R Z6208 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3373,(R Z7357 u54 54),Z3373,Z3373⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4799,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5510,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),(R Z6540 u40 40),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3718,(R Z7689 u40 40),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4148,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1056 29),Z5092,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 Z2004 103),Z5722,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2986,(R Z6832 u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z195 1),Z4435,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1347,Z5258,Z1347,Z1347⟩,⟨Z2229,(R Z6006 u52 52),Z2229,Z2229⟩,⟨Z3202,(R Z7137 u40 40),Z3202,Z3202⟩⟩,⟨⟨(R u65 Z440 65),Z4688,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1490 93),(R Z5401 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2383 45),Z6350,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3460,Z7512,Z3460,Z3460⟩⟩,⟨⟨Z724,Z4820,Z724,Z724⟩,⟨Z1759,Z5540,Z1759,Z1759⟩,⟨(R u113 Z2614 113),(R Z6578 u52 52),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3763,(R (R Z7723 u54 54) u55 55),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4231,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1147 u88 88),Z5127,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2029 103),Z5751,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z3020,(R (R Z6858 u40 40) u54 54),Z3020,Z3020⟩⟩,⟨⟨Z281,Z4507,Z281,Z281⟩,⟨Z1381,Z5302,Z1381,Z1381⟩,⟨Z2253,Z6066,Z2253,Z2253⟩,⟨(R u64 Z3268 64),(R Z7210 u54 54),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u76 Z499 76),Z4731,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1508 29),Z5434,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2470 80),Z6408,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3566,(R (R Z7540 u40 40) u52 52),Z3566,Z3566⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4843,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1815,Z5580,Z1815,Z1815⟩,⟨(R u113 Z2720 113),(R (R Z6632 u52 52) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3878,(R Z7751 u108 108),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4276 u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5172,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u109 Z2122 109),Z5810,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3045,Z6930,Z3045,Z3045⟩⟩,⟨⟨Z321,Z4544,Z321,Z321⟩,⟨Z1411,(R Z5338 u84 84),Z1411,Z1411⟩,⟨(R u109 Z2318 109),Z6134,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3319,(R (R Z7278 u52 52) u54 54),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z547 76),Z4775,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1567 29),Z5468,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),Z6496,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3641,Z7585,Z3641,Z3641⟩⟩,⟨⟨Z907,Z4866,Z907,Z907⟩,⟨(R Z1865 u108 108),Z5615,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u103 Z2829 103),(R Z6682 u54 54),(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3995,(R Z7785 u52 52),Z3995,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4042,(R (R Z7834 u52 52) u54 54),(R u1 Z12 1)⟩,⟨(R Z986 u84 84),Z5068,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1957,Z5695,Z1957,Z1957⟩,⟨Z2965,Z6797,Z2965,Z2965⟩⟩,⟨⟨(R Z163 u12 12),Z4382,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1287 93),Z5219,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2188 u108 108),Z5974,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R Z7017 u54 54) u108 108),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z383,Z4651,Z383,Z383⟩,⟨(R u76 Z1451 76),(R Z5370 u84 84),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2339 45),(R Z6218 u55 55),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3413,(R Z7374 u40 40),Z3413,Z3413⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4803,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5519,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6544 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3726,(R Z7693 u55 55),Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z35,Z4171,Z35,Z35⟩,⟨(R u93 Z1077 93),Z5104,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2009 103),Z5733,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2990,Z6839,Z2990,Z2990⟩⟩,⟨⟨Z244,Z4467,Z244,Z244⟩,⟨Z1354,Z5266,Z1354,Z1354⟩,⟨Z2235,(R Z6014 u55 55),Z2235,Z2235⟩,⟨(R Z3208 u128 128),(R (R Z7146 u40 40) u52 52),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z459,Z4702,Z459,Z459⟩,⟨(R u93 Z1494 93),(R Z5409 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2398 45),Z6368,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3467,(R Z7517 u54 54),Z3467,Z3467⟩⟩,⟨⟨(R u80 Z755 80),Z4825,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1763,Z5550,Z1763,Z1763⟩,⟨Z2662,(R Z6586 u55 55),Z2662,Z2662⟩,⟨Z3843,(R Z7734 u108 108),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4247,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1187,Z5139,Z1187,Z1187⟩,⟨(R u103 Z2061 103),Z5771,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z3029,(R (R Z6865 u55 55) u108 108),Z3029,Z3029⟩⟩,⟨⟨Z289,Z4516,Z289,Z289⟩,⟨Z1394,Z5312,Z1394,Z1394⟩,⟨(R Z2265 u12 12),(R Z6075 u108 108),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u64 (R u56 Z3273 56) 64),(R Z7241 u108 108),(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩,⟨⟨Z512,Z4755,Z512,Z512⟩,⟨(R u93 Z1530 93),Z5442,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2492 49),Z6416,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3581,(R Z7544 u40 40),Z3581,Z3581⟩⟩,⟨⟨(R u80 Z827 80),Z4849,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1827,Z5588,Z1827,Z1827⟩,⟨Z2770,(R Z6648 u108 108),Z2770,Z2770⟩,⟨Z3882,(R Z7760 u54 54),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4294 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1209 24),Z5180,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2151,Z5840,Z2151,Z2151⟩,⟨Z3051,Z6961,Z3051,Z3051⟩⟩,⟨⟨(R u103 Z333 103),Z4550,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1417,(R Z5347 u84 84),Z1417,Z1417⟩,⟨(R u109 Z2322 109),(R Z6146 u52 52),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3325,(R Z7315 u54 54),Z3325,Z3325⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4783,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1583 93),Z5480,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2516 113),(R Z6506 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3647,Z7594,Z3647,Z3647⟩⟩,⟨⟨(R Z932 u84 84),Z4874,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1870 u108 108),Z5637,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u103 Z2833 103),Z6720,(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z4006,(R (R (R Z7797 u40 40) u52 52) u108 108),Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4047,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z992,(R Z5076 u84 84),Z992,Z992⟩,⟨Z1968,Z5710,Z1968,Z1968⟩,⟨Z2973,(R Z6801 u54 54),Z2973,Z2973⟩⟩,⟨⟨(R Z167 u12 12),Z4399,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1307,Z5224,Z1307,Z1307⟩,⟨Z2199,Z5990,Z2199,Z2199⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7029 u54 54),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 Z390 80),Z4667,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u29 Z1468 29),(R Z5377 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2359 109),Z6250,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3427,(R (R Z7388 u54 54) u55 55),Z3427,Z3427⟩⟩,⟨⟨(R Z694 u16 16),Z4808,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1723,Z5529,Z1723,Z1723⟩,⟨(R u49 Z2590 49),(R Z6552 u54 54),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3733,(R Z7700 u54 54),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4184,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1107 24),Z5112,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 Z2016 103),Z5738,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2995,(R Z6844 u55 55),Z2995,Z2995⟩⟩,⟨⟨Z261,Z4474,Z261,Z261⟩,⟨Z1358,Z5282,Z1358,Z1358⟩,⟨(R Z2239 u108 108),Z6030,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3258 u128 128),(R (R Z7163 u54 54) u55 55),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z478,Z4707,Z478,Z478⟩,⟨(R u93 Z1498 93),(R Z5416 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6374 u108 108),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3495,(R Z7524 u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u80 Z806 80),Z4831,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1789,Z5569,Z1789,Z1789⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z6604 u40 40) u108 108),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3856,Z7739,Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4256 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1195 u88 88),Z5146,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2069,Z5781,Z2069,Z2069⟩,⟨Z3033,(R Z6875 u54 54),Z3033,Z3033⟩⟩,⟨⟨Z294,Z4527,Z294,Z294⟩,⟨Z1402,(R Z5322 u84 84),Z1402,Z1402⟩,⟨(R u45 Z2299 45),(R Z6082 u54 54),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 (R u56 Z3278 56) 64),(R Z7251 u52 52),(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩,⟨⟨Z531,Z4759,Z531,Z531⟩,⟨(R u93 Z1534 93),Z5457,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2498 49),(R Z6426 u52 52),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3591,(R (R Z7557 u54 54) u55 55),Z3591,Z3591⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4854,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1848,Z5601,Z1848,Z1848⟩,⟨Z2780,(R (R Z6660 u52 52) u55 55),Z2780,Z2780⟩,⟨Z3980,(R (R Z7771 u40 40) u54 54),Z3980,Z3980⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4310 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1213 24),Z5190,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2158,Z5852,Z2158,Z2158⟩,⟨(R u64 Z3058 64),(R Z6986 u52 52),(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u103 Z342 103),Z4584,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1424,(R Z5353 u84 84),Z1424,Z1424⟩,⟨(R u109 Z2326 109),(R Z6156 u55 55),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3337,(R Z7346 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4788 u84 84),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1594 93),Z5498,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2522,(R Z6514 u54 54),Z2522,Z2522⟩,⟨Z3675,(R (R Z7607 u40 40) u54 54),Z3675,Z3675⟩⟩,⟨⟨Z953,Z4888,Z953,Z953⟩,⟨(R u109 Z1906 109),Z5651,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2927 113),(R Z6726 u54 54),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z4012,(R (R (R Z7803 u40 40) u52 52) u54 54),Z4012,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4142,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1000 24),(R Z5085 u84 84),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1973,Z5715,Z1973,Z1973⟩,⟨Z2979,(R Z6813 u54 54),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z182 76),Z4419,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1323,Z5245,Z1323,Z1323⟩,⟨Z2210,(R Z5998 u40 40),Z2210,Z2210⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7129 u40 40),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z402 u88 88),Z4675,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1486 93),(R Z5385 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2363 109),(R Z6270 u52 52),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3454,(R Z7493 u40 40),Z3454,Z3454⟩⟩,⟨⟨(R u80 Z711 80),Z4814,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1749,Z5535,Z1749,Z1749⟩,⟨(R u113 Z2604 113),(R Z6570 u40 40),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3756,(R (R Z7712 u52 52) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4210,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1143 u88 88),Z5118,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2025 103),Z5744,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2999,(R Z6851 u54 54),Z2999,Z2999⟩⟩,⟨⟨Z267,Z4486,Z267,Z267⟩,⟨Z1368,Z5296,Z1368,Z1368⟩,⟨Z2245,Z6050,Z2245,Z2245⟩,⟨Z3263,(R Z7182 u52 52),Z3263,Z3263⟩⟩,⟨⟨(R u76 Z489 76),Z4726,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1504 29),Z5426,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6386 u55 55),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3501,(R Z7531 u40 40),Z3501,Z3501⟩⟩,⟨⟨(R u80 Z811 80),Z4838,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1799,Z5574,Z1799,Z1799⟩,⟨(R u113 Z2708 113),(R (R Z6612 u40 40) u54 54),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3868,(R Z7745 u40 40),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4266 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1199 u88 88),Z5158,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2110 109),Z5788,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3038,Z6922,Z3038,Z3038⟩⟩,⟨⟨Z298,Z4534,Z298,Z298⟩,⟨Z1407,(R Z5329 u84 84),Z1407,Z1407⟩,⟨(R u109 Z2314 109),Z6106,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u56 Z3282 56) 64),(R Z7269 u40 40),(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩,⟨⟨(R u76 Z541 76),Z4767,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1556 29),Z5462,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2508 113),(R Z6436 u55 55),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3632,(R Z7580 u40 40),Z3632,Z3632⟩⟩,⟨⟨Z894,Z4861,Z894,Z894⟩,⟨Z1856,Z5607,Z1856,Z1856⟩,⟨(R Z2784 u120 120),(R Z6668 u52 52),(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3990,(R Z7779 u108 108),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4351,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u56 (R u24 Z1217 24) 56),(R Z5196 u84 84),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2171,Z5866,Z2171,Z2171⟩,⟨Z3068,(R Z6995 u52 52),Z3068,Z3068⟩⟩,⟨⟨(R u103 Z346 103),Z4603,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1436 u12 12),(R Z5360 u84 84),(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u45 Z2331 45),Z6194,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3353,Z7353,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z605 76),(R Z4794 u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u80 Z1638 80),Z5506,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2549 113),Z6528,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3710,(R (R Z7623 u54 54) u55 55),Z3710,Z3710⟩⟩,⟨⟨Z960,Z4893,Z960,Z960⟩,⟨(R (R Z1945 u40 40) u54 54),Z5656,(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,⟨(R u113 Z2939 113),(R Z6740 u40 40),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z4024,(R (R (R Z7818 u52 52) u54 54) u108 108),Z4024,Z4024⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4032,(R (R Z7825 u54 54) u108 108),(R u1 Z5 1)⟩,⟨(R Z983 u84 84),Z4902,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R (R Z1950 u40 40) u54 54),Z5667,(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨Z2959,(R Z6772 u108 108),Z2959,Z2959⟩⟩,⟨⟨Z154,Z4378,Z154,Z154⟩,⟨(R u29 Z1255 29),(R Z5205 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2184 u108 108),Z5958,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3093,(R (R Z7009 u40 40) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u24 Z359 24),Z4618,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1443,(R Z5366 u84 84),Z1443,Z1443⟩,⟨(R u45 Z2336 45),(R Z6210 u52 52),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3382,Z7360,Z3382,Z3382⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4800,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5514,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),(R Z6541 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3719,(R Z7690 u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4155,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1057 29),Z5097,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z2006 103),Z5723,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2987,(R Z6833 u52 52),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z221 65),Z4451,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1348,Z5261,Z1348,Z1348⟩,⟨Z2230,(R Z6008 u52 52),Z2230,Z2230⟩,⟨(R Z3205 u128 128),(R Z7138 u108 108),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u65 Z441 65),Z4691,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1491 93),(R Z5402 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2385 45),Z6358,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3462,(R Z7514 u40 40),Z3462,Z3462⟩⟩,⟨⟨(R Z745 u16 16),Z4821,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1760,Z5541,Z1760,Z1760⟩,⟨(R u113 Z2615 113),(R Z6580 u52 52),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3773,(R Z7724 u54 54),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4235,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1148,Z5131,Z1148,Z1148⟩,⟨(R u103 Z2057 103),Z5752,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z3023,(R Z6861 u40 40),Z3023,Z3023⟩⟩,⟨⟨Z283,Z4508,Z283,Z283⟩,⟨Z1382,Z5306,Z1382,Z1382⟩,⟨Z2254,Z6068,Z2254,Z2254⟩,⟨(R u64 (R u56 Z3269 56) 64),Z7217,(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩,⟨⟨(R u76 Z500 76),Z4732,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1510 29),Z5436,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2476 80),Z6410,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3570,(R (R Z7541 u40 40) u54 54),Z3570,Z3570⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4846,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1818,Z5584,Z1818,Z1818⟩,⟨Z2731,(R (R Z6634 u54 54) u108 108),Z2731,Z2731⟩,⟨Z3879,(R Z7752 u108 108),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4286 u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1206 24),Z5175,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2133,Z5814,Z2133,Z2133⟩,⟨Z3046,Z6949,Z3046,Z3046⟩⟩,⟨⟨(R Z322 u39 39),Z4546,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1413,(R Z5339 u84 84),Z1413,Z1413⟩,⟨(R u109 Z2319 109),Z6136,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3320,(R Z7285 u54 54),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z548 76),Z4777,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1569 29),Z5474,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2513 113),Z6498,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3642,(R Z7590 u108 108),Z3642,Z3642⟩⟩,⟨⟨Z926,Z4867,Z926,Z926⟩,⟨(R Z1866 u108 108),Z5616,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u103 Z2830 103),(R Z6684 u54 54),(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3996,(R (R Z7787 u54 54) u55 55),Z3996,Z3996⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4043,(R (R Z7835 u52 52) u54 54),(R u1 Z18 1)⟩,⟨Z988,Z5070,Z988,Z988⟩,⟨Z1962,Z5701,Z1962,Z1962⟩,⟨Z2969,(R Z6798 u40 40),Z2969,Z2969⟩⟩,⟨⟨Z164,Z4383,Z164,Z164⟩,⟨(R u93 Z1292 93),Z5220,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2189,Z5978,Z2189,Z2189⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z7020 u108 108),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u80 Z384 80),Z4652,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1452,(R Z5371 u84 84),Z1452,Z1452⟩,⟨(R u109 Z2356 109),Z6224,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3417,(R (R Z7377 u52 52) u108 108),Z3417,Z3417⟩⟩,⟨⟨Z671,Z4804,Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5520,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),(R Z6546 u52 52),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3729,(R Z7697 u40 40),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4179,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1082 93),Z5108,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2010 103),Z5735,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2991,(R Z6840 u40 40),Z2991,Z2991⟩⟩,⟨⟨Z247,Z4470,Z247,Z247⟩,⟨Z1355,Z5267,Z1355,Z1355⟩,⟨(R Z2236 u108 108),(R Z6016 u55 55),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3209,(R (R Z7152 u52 52) u108 108),Z3209,Z3209⟩⟩,⟨⟨Z465,Z4703,Z465,Z465⟩,⟨(R u93 Z1495 93),(R Z5410 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2409 109),(R Z6369 u40 40),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3488,Z7519,Z3488,Z3488⟩⟩,⟨⟨(R u80 Z759 80),Z4827,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1765,Z5552,Z1765,Z1765⟩,⟨Z2668,(R Z6588 u55 55),Z2668,Z2668⟩,⟨Z3847,(R Z7735 u52 52),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4248,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1191,Z5141,Z1191,Z1191⟩,⟨(R u103 Z2063 103),Z5772,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z3030,(R Z6867 u108 108),Z3030,Z3030⟩⟩,⟨⟨Z290,Z4518,Z290,Z290⟩,⟨Z1395,(R Z5313 u84 84),Z1395,Z1395⟩,⟨(R Z2266 u12 12),(R Z6076 u108 108),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u64 Z3274 64),(R Z7242 u52 52),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z524,Z4756,Z524,Z524⟩,⟨(R u93 Z1531 93),Z5443,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2494 49),(R Z6418 u40 40),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3582,(R (R Z7546 u52 52) u108 108),Z3582,Z3582⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4850,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1833,Z5593,Z1833,Z1833⟩,⟨Z2777,(R (R Z6654 u52 52) u54 54),Z2777,Z2777⟩,⟨Z3886,(R Z7761 u54 54),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4296 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5181,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2152,Z5841,Z2152,Z2152⟩,⟨Z3052,Z6982,Z3052,Z3052⟩⟩,⟨⟨(R u103 Z336 103),Z4551,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1418,(R Z5349 u84 84),Z1418,Z1418⟩,⟨(R u109 Z2323 109),(R Z6148 u52 52),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3327,Z7322,Z3327,Z3327⟩⟩,⟨⟨(R u76 Z593 76),(R Z4784 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1590 93),Z5492,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),(R Z6508 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3649,(R Z7599 u52 52),Z3649,Z3649⟩⟩,⟨⟨(R Z933 u84 84),Z4875,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1871,Z5641,Z1871,Z1871⟩,⟨(R Z2835 u120 120),(R Z6723 u40 40),(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z4007,(R (R (R Z7798 u40 40) u54 54) u108 108),Z4007,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4048,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z994 24),(R Z5077 u84 84),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1969,Z5711,Z1969,Z1969⟩,⟨Z2975,(R Z6810 u40 40),Z2975,Z2975⟩⟩,⟨⟨(R u76 Z172 76),Z4403,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1319,Z5230,Z1319,Z1319⟩,⟨Z2204,Z5992,Z2204,Z2204⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7085,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z392,Z4668,Z392,Z392⟩,⟨(R u29 Z1483 29),(R Z5379 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2360 109),Z6252,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3430,(R Z7389 u54 54),Z3430,Z3430⟩⟩,⟨⟨(R Z695 u16 16),Z4810,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1734,Z5531,Z1734,Z1734⟩,⟨(R u49 Z2591 49),(R Z6554 u55 55),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3735,(R (R Z7705 u40 40) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4186,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1140,Z5113,Z1140,Z1140⟩,⟨(R u103 Z2021 103),Z5740,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2996,(R Z6848 u40 40),Z2996,Z2996⟩⟩,⟨⟨Z262,Z4475,Z262,Z262⟩,⟨Z1359,Z5292,Z1359,Z1359⟩,⟨(R Z2240 u108 108),Z6034,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3259 u128 128),(R Z7165 u54 54),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z481 u12 12),Z4708,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1499 93),(R Z5417 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2420 109),(R Z6378 u52 52),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3496,(R Z7525 u52 52),Z3496,Z3496⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4835,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R Z1791 u39 39),Z5570,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2678 u84 84),(R (R Z6606 u40 40) u52 52),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3857,(R (R Z7741 u40 40) u108 108),Z3857,Z3857⟩⟩⟩,⟨⟨⟨Z88,(R Z4258 u84 84),Z88,Z88⟩,⟨(R Z1196 u88 88),Z5147,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2082 u120 120),Z5782,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3034,(R Z6876 u54 54),Z3034,Z3034⟩⟩,⟨⟨Z295,Z4528,Z295,Z295⟩,⟨Z1403,(R Z5324 u84 84),Z1403,Z1403⟩,⟨(R u45 Z2302 45),(R Z6086 u55 55),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 (R u56 Z3279 56) 64),(R Z7253 u55 55),(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩,⟨⟨(R Z534 u12 12),Z4761,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1535 93),Z5458,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2505 49),(R Z6428 u52 52),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3595,(R Z7558 u54 54),Z3595,Z3595⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4856,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1850,Z5603,Z1850,Z1850⟩,⟨(R Z2781 u120 120),(R Z6662 u52 52),(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3983,(R (R Z7776 u52 52) u108 108),Z3983,Z3983⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4326,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5191,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2159,Z5854,Z2159,Z2159⟩,⟨(R u64 Z3059 64),Z6992,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z343,Z4588,Z343,Z343⟩,⟨Z1428,(R Z5354 u84 84),Z1428,Z1428⟩,⟨(R u109 Z2328 109),Z6178,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3339,(R Z7347 u52 52),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z599 76),(R Z4789 u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1595 93),Z5500,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2530 49),(R Z6516 u54 54),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3679,(R (R Z7612 u52 52) u108 108),Z3679,Z3679⟩⟩,⟨⟨Z954,Z4889,Z954,Z954⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5652,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2928 113),(R Z6727 u55 55),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z4014,(R (R Z7805 u40 40) u52 52),Z4014,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4143,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1001 24),(R Z5086 u84 84),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1974,Z5716,Z1974,Z1974⟩,⟨Z2983,Z6829,Z2983,Z2983⟩⟩,⟨⟨(R u76 Z185 76),Z4420,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1330,Z5246,Z1330,Z1330⟩,⟨Z2211,(R Z6000 u40 40),Z2211,Z2211⟩,⟨Z3158,(R Z7130 u108 108),Z3158,Z3158⟩⟩,⟨⟨Z406,Z4683,Z406,Z406⟩,⟨(R u93 Z1487 93),(R Z5387 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2364 109),(R Z6272 u52 52),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3455,(R Z7494 u108 108),Z3455,Z3455⟩⟩,⟨⟨Z714,Z4815,Z714,Z714⟩,⟨Z1753,Z5536,Z1753,Z1753⟩,⟨(R u113 Z2605 113),(R Z6572 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3758,(R (R Z7713 u54 54) u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4211,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1144 u88 88),Z5121,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2026 103),Z5745,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z3005,(R Z6852 u55 55),Z3005,Z3005⟩⟩,⟨⟨Z270,Z4495,Z270,Z270⟩,⟨Z1369,Z5297,Z1369,Z1369⟩,⟨Z2247,Z6058,Z2247,Z2247⟩,⟨(R u64 Z3265 64),Z7205,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u76 Z496 76),Z4727,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u29 Z1505 29),Z5428,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2424 109),Z6390,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3503,(R Z7532 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4839,(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨Z1800,Z5576,Z1800,Z1800⟩,⟨(R u113 Z2713 113),(R (R Z6614 u40 40) u55 55),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3873,(R (R Z7748 u52 52) u108 108),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4270 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1202 24),Z5162,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u109 Z2115 109),Z5801,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3042,Z6923,Z3042,Z3042⟩⟩,⟨⟨Z299,Z4535,Z299,Z299⟩,⟨Z1408,(R Z5330 u84 84),Z1408,Z1408⟩,⟨(R u109 Z2315 109),Z6114,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3283 64),(R (R Z7272 u52 52) u108 108),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u76 Z542 76),Z4769,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1557 29),Z5463,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2509 113),Z6442,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3633,(R Z7581 u108 108),Z3633,Z3633⟩⟩,⟨⟨Z904,Z4862,Z904,Z904⟩,⟨Z1857,Z5610,Z1857,Z1857⟩,⟨(R Z2786 u120 120),(R (R Z6674 u54 54) u55 55),(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3991,(R Z7780 u108 108),Z3991,Z3991⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4359,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1218 24),(R Z5197 u84 84),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2179,Z5867,Z2179,Z2179⟩,⟨(R u64 Z3071 64),(R Z6996 u54 54),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z347,Z4611,Z347,Z347⟩,⟨(R Z1437 u12 12),(R Z5361 u84 84),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2332 45),Z6196,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3355,(R Z7354 u40 40),Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4796 u84 84),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u80 Z1644 80),Z5507,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2550 113),Z6534,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3712,(R Z7624 u54 54),Z3712,Z3712⟩⟩,⟨⟨Z962,Z4895,Z962,Z962⟩,⟨(R Z1946 u40 40),Z5658,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2942,(R Z6741 u108 108),Z2942,Z2942⟩,⟨Z4027,(R (R (R Z7819 u52 52) u55 55) u108 108),Z4027,Z4027⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4039,(R Z7830 u108 108),(R u1 Z9 1)⟩,⟨(R Z984 u84 84),Z4903,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1951,Z5670,Z1951,Z1951⟩,⟨Z2962,(R Z6774 u54 54),Z2962,Z2962⟩⟩,⟨⟨Z160,Z4379,Z160,Z160⟩,⟨(R u93 Z1281 93),(R Z5206 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2185 u108 108),Z5962,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R Z7010 u40 40) u52 52),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u24 Z365 24),Z4619,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u76 Z1445 76),(R Z5367 u84 84),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2337 45),(R Z6212 u52 52),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3384,(R Z7363 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4801,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5515,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),(R Z6542 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3724,(R Z7691 u52 52),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4163,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1070 93),Z5099,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2007 103),Z5724,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2988,(R Z6834 u54 54),Z2988,Z2988⟩⟩,⟨⟨(R u65 Z227 65),Z4459,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1349,Z5263,Z1349,Z1349⟩,⟨Z2231,(R Z6010 u54 54),Z2231,Z2231⟩,⟨(R Z3206 u128 128),(R Z7139 u52 52),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4698,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1492 93),(R Z5405 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2386 45),Z6362,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3463,(R Z7515 u108 108),Z3463,Z3463⟩⟩,⟨⟨(R Z747 u16 16),Z4823,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1761,Z5545,Z1761,Z1761⟩,⟨(R u113 Z2616 113),(R Z6582 u54 54),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3823,(R Z7725 u54 54),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4243,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1154 24),Z5136,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 Z2058 103),Z5768,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z3026,(R (R Z6863 u52 52) u108 108),Z3026,Z3026⟩⟩,⟨⟨Z285,Z4510,Z285,Z285⟩,⟨Z1383,Z5310,Z1383,Z1383⟩,⟨Z2256,(R Z6070 u40 40),Z2256,Z2256⟩,⟨(R u64 Z3270 64),(R Z7221 u52 52),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u76 Z501 76),Z4753,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1527 93),Z5437,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6412,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3572,(R (R Z7542 u40 40) u55 55),Z3572,Z3572⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4847,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1820,Z5585,Z1820,Z1820⟩,⟨Z2768,(R (R Z6636 u54 54) u108 108),Z2768,Z2768⟩,⟨Z3880,(R (R Z7754 u52 52) u54 54),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4288 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1207 24),Z5176,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2136,Z5815,Z2136,Z2136⟩,⟨Z3047,(R Z6951 u40 40),Z3047,Z3047⟩⟩,⟨⟨(R Z323 u39 39),Z4547,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1414,(R Z5341 u84 84),Z1414,Z1414⟩,⟨(R u109 Z2320 109),(R Z6138 u40 40),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3323,Z7310,Z3323,Z3323⟩⟩,⟨⟨Z554,Z4781,Z554,Z554⟩,⟨(R u93 Z1580 93),Z5476,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2514 113),Z6500,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3644,(R Z7591 u52 52),Z3644,Z3644⟩⟩,⟨⟨Z927,Z4869,Z927,Z927⟩,⟨(R Z1868 u108 108),Z5622,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2831,(R Z6694 u55 55),Z2831,Z2831⟩,⟨Z3998,(R Z7788 u54 54),Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4044,(R (R Z7844 u54 54) u55 55),(R u65 Z19 65)⟩,⟨(R u24 Z990 24),Z5071,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1963,Z5706,Z1963,Z1963⟩,⟨Z2970,(R Z6799 u108 108),Z2970,Z2970⟩⟩,⟨⟨(R Z165 u12 12),Z4387,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1293 93),Z5221,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2197,Z5986,Z2197,Z2197⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R Z7022 u52 52) u54 54),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨Z386,Z4655,Z386,Z386⟩,⟨(R u76 Z1455 76),(R Z5372 u84 84),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2357 109),Z6238,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3422,(R (R Z7378 u54 54) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R Z692 u16 16),Z4806,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5521,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2575,(R Z6548 u52 52),Z2575,Z2575⟩,⟨Z3730,(R Z7698 u108 108),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4182,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1083 93),Z5109,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2013 103),Z5736,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2993,(R Z6842 u52 52),Z2993,Z2993⟩⟩,⟨⟨Z249,Z4471,Z249,Z249⟩,⟨Z1356,Z5271,Z1356,Z1356⟩,⟨(R Z2237 u108 108),Z6018,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3211,(R (R Z7153 u54 54) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z466,Z4704,Z466,Z466⟩,⟨(R u93 Z1496 93),(R Z5411 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6370 u40 40),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3489,Z7522,Z3489,Z3489⟩⟩,⟨⟨Z776,Z4828,Z776,Z776⟩,⟨(R Z1787 u39 39),Z5553,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2675 u120 120),Z6596,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3854,(R Z7736 u54 54),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4251,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1193,Z5143,Z1193,Z1193⟩,⟨(R u103 Z2065 103),Z5777,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z3031,(R (R Z6869 u52 52) u54 54),Z3031,Z3031⟩⟩,⟨⟨Z292,Z4519,Z292,Z292⟩,⟨Z1400,(R Z5316 u84 84),Z1400,Z1400⟩,⟨(R Z2268 u12 12),(R Z6078 u52 52),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u64 (R u56 Z3275 56) 64),(R Z7249 u40 40),(R u64 (R u56 Z3275 56) 64),(R u64 (R u56 Z3275 56) 64)⟩⟩,⟨⟨Z525,Z4757,Z525,Z525⟩,⟨(R u93 Z1532 93),Z5454,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2496 49),(R Z6422 u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3585,(R (R Z7547 u54 54) u108 108),Z3585,Z3585⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4852,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1845,Z5596,Z1845,Z1845⟩,⟨Z2778,(R (R Z6656 u52 52) u54 54),Z2778,Z2778⟩,⟨Z3978,(R (R Z7769 u40 40) u108 108),Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4304 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5184,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z2156,Z5844,Z2156,Z2156⟩,⟨Z3055,Z6983,Z3055,Z3055⟩⟩,⟨⟨Z340,Z4552,Z340,Z340⟩,⟨Z1420,(R Z5351 u84 84),Z1420,Z1420⟩,⟨(R u109 Z2324 109),(R Z6150 u54 54),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3328,(R Z7324 u40 40),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z594 76),(R Z4785 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1592 93),Z5493,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2519 113),(R Z6510 u52 52),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3651,(R (R Z7605 u40 40) u108 108),Z3651,Z3651⟩⟩,⟨⟨Z936,Z4886,Z936,Z936⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5644,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2895 49),(R Z6724 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z4008,(R (R (R Z7799 u40 40) u55 55) u108 108),Z4008,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4123,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z995 24),(R Z5081 u84 84),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1971,Z5712,Z1971,Z1971⟩,⟨Z2976,(R Z6811 u108 108),Z2976,Z2976⟩⟩,⟨⟨(R u76 Z176 76),Z4412,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1321,Z5232,Z1321,Z1321⟩,⟨Z2207,Z5994,Z2207,Z2207⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7087 u40 40),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 Z394 80),Z4670,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1484 93),(R Z5380 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2361 109),(R Z6262 u40 40),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3451,(R Z7390 u54 54),Z3451,Z3451⟩⟩,⟨⟨Z696,Z4811,Z696,Z696⟩,⟨Z1735,Z5532,Z1735,Z1735⟩,⟨(R u113 Z2602 113),Z6560,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3738,(R (R Z7706 u40 40) u52 52),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4187,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1141,Z5114,Z1141,Z1141⟩,⟨(R u103 Z2022 103),Z5741,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2997,(R Z6849 u108 108),Z2997,Z2997⟩⟩,⟨⟨Z263,Z4478,Z263,Z263⟩,⟨Z1360,Z5293,Z1360,Z1360⟩,⟨Z2243,Z6038,Z2243,Z2243⟩,⟨(R Z3260 u128 128),Z7178,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z483 u12 12),Z4722,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1500,Z5420,Z1500,Z1500⟩,⟨(R u109 Z2421 109),(R Z6380 u52 52),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3498,(R Z7526 u54 54),Z3498,Z3498⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4836,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u103 Z1796 103),Z5571,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2679 u84 84) u120 120),(R (R Z6608 u40 40) u52 52),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,⟨Z3861,(R (R Z7742 u40 40) u52 52),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4260 u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1197 u88 88),Z5150,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2083,Z5786,Z2083,Z2083⟩,⟨Z3035,(R Z6893 u40 40),Z3035,Z3035⟩⟩,⟨⟨Z296,Z4531,Z296,Z296⟩,⟨Z1404,(R Z5325 u84 84),Z1404,Z1404⟩,⟨(R u45 Z2312 45),Z6096,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3280 64),(R Z7259 u52 52),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R Z536 u12 12),Z4765,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1536 93),Z5459,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2506 113),(R Z6430 u54 54),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3613,(R Z7559 u54 54),Z3613,Z3613⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4857,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1851,Z5605,Z1851,Z1851⟩,⟨(R Z2782 u120 120),(R Z6664 u52 52),(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨(R Z3986 u84 84),(R (R Z7777 u54 54) u108 108),(R Z3986 u84 84),(R Z3986 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4327,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1215 24),Z5192,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2161,Z5856,Z2161,Z2161⟩,⟨Z3062,(R Z6993 u40 40),Z3062,Z3062⟩⟩,⟨⟨(R u103 Z344 103),Z4595,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1431,(R Z5356 u84 84),Z1431,Z1431⟩,⟨Z2329,Z6182,Z2329,Z2329⟩,⟨Z3351,(R Z7348 u54 54),Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4790 u84 84),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1606,Z5501,Z1606,Z1606⟩,⟨(R u49 Z2531 49),(R Z6518 u55 55),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3707,(R (R Z7613 u54 54) u108 108),Z3707,Z3707⟩⟩,⟨⟨Z957,Z4891,Z957,Z957⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5653,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2933 113),Z6738,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z4022,(R (R Z7809 u40 40) u54 54),Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4146,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1003,Z5089,Z1003,Z1003⟩,⟨Z1975,Z5718,Z1975,Z1975⟩,⟨Z2984,Z6830,Z2984,Z2984⟩⟩,⟨⟨(R Z190 u84 84),Z4426,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1335,Z5247,Z1335,Z1335⟩,⟨Z2212,(R Z6002 u108 108),Z2212,Z2212⟩,⟨(R Z3183 u54 54),(R Z7131 u52 52),(R Z3183 u54 54),(R Z3183 u54 54)⟩⟩,⟨⟨(R u1 Z408 1),Z4686,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1488 93),(R Z5397 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2365 109),(R Z6274 u54 54),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3456,(R Z7495 u52 52),Z3456,Z3456⟩⟩,⟨⟨Z715,Z4816,Z715,Z715⟩,⟨Z1754,Z5537,Z1754,Z1754⟩,⟨(R u113 Z2612 113),(R Z6574 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3759,(R (R Z7714 u55 55) u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4212,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1145 u88 88),Z5125,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2027 103),Z5746,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z3009,(R (R Z6856 u40 40) u108 108),Z3009,Z3009⟩⟩,⟨⟨Z276,Z4503,Z276,Z276⟩,⟨Z1370,Z5300,Z1370,Z1370⟩,⟨Z2248,Z6062,Z2248,Z2248⟩,⟨(R u64 (R u56 Z3266 56) 64),(R Z7207 u40 40),(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩,⟨⟨(R u76 Z497 76),Z4728,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u29 Z1506 29),Z5430,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,Z6394,Z2435,Z2435⟩,⟨Z3505,(R Z7534 u54 54),Z3505,Z3505⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4840,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u103 Z1808 103),Z5578,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2714 113),(R Z6618 u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3874,(R (R Z7749 u54 54) u108 108),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4271 u84 84),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1203 24),Z5163,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2116 109),Z5808,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3043,(R Z6924 u40 40),Z3043,Z3043⟩⟩,⟨⟨Z300,Z4536,Z300,Z300⟩,⟨Z1409,(R Z5335 u84 84),Z1409,Z1409⟩,⟨(R u109 Z2316 109),Z6118,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 (R u56 Z3284 56) 64),(R (R Z7273 u54 54) u108 108),(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩,⟨⟨(R u76 Z545 76),Z4770,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1564 29),Z5464,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),Z6444,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3637,(R Z7582 u52 52),Z3637,Z3637⟩⟩,⟨⟨Z905,Z4863,Z905,Z905⟩,⟨Z1860,Z5612,Z1860,Z1860⟩,⟨(R u103 Z2827 103),(R Z6678 u54 54),(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3992,(R (R Z7782 u52 52) u54 54),Z3992,Z3992⟩⟩⟩,⟨⟨⟨Z139,Z4362,Z139,Z139⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z5198 u84 84),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2180,Z5868,Z2180,Z2180⟩,⟨Z3080,(R Z7002 u108 108),Z3080,Z3080⟩⟩,⟨⟨Z353,Z4614,Z353,Z353⟩,⟨(R Z1438 u12 12),(R Z5362 u84 84),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u45 Z2333 45),Z6198,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3357,(R Z7355 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4797 u84 84),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5508,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2551 113),Z6536,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3715,(R Z7625 u54 54),Z3715,Z3715⟩⟩,⟨⟨Z979,Z4896,Z979,Z979⟩,⟨(R (R Z1947 u40 40) u54 54),Z5660,(R (R Z1947 u40 40) u54 54),(R (R Z1947 u40 40) u54 54)⟩,⟨Z2946,(R Z6743 u54 54),Z2946,Z2946⟩,⟨Z4028,(R (R Z7820 u52 52) u108 108),Z4028,Z4028⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4040,(R (R (R Z7833 u52 52) u54 54) u55 55),(R u1 Z11 1)⟩,⟨(R Z985 u84 84),Z5062,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1953,Z5690,Z1953,Z1953⟩,⟨Z2964,Z6796,Z2964,Z2964⟩⟩,⟨⟨(R Z162 u12 12),Z4381,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1286 93),Z5211,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2186 u108 108),Z5966,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3100 u128 128),(R (R Z7016 u52 52) u108 108),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u80 Z381 80),Z4650,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u76 Z1449 76),(R Z5368 u84 84),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2338 45),(R Z6214 u54 54),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3385,(R Z7364 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4802,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5518,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6543 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3725,(R Z7692 u54 54),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4167,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1076 93),Z5101,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2008 103),Z5732,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2989,Z6836,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z232 65),Z4464,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1353,Z5265,Z1353,Z1353⟩,⟨Z2232,(R Z6012 u54 54),Z2232,Z2232⟩,⟨(R Z3207 u128 128),(R (R Z7145 u40 40) u108 108),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z455,Z4699,Z455,Z455⟩,⟨(R u93 Z1493 93),(R Z5406 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),Z6366,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3465,(R Z7516 u52 52),Z3465,Z3465⟩⟩,⟨⟨(R Z748 u16 16),Z4824,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1762,Z5548,Z1762,Z1762⟩,⟨(R u113 Z2617 113),(R Z6584 u54 54),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3830,(R Z7733 u40 40),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4246,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1186,Z5138,Z1186,Z1186⟩,⟨(R u103 Z2060 103),Z5769,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z3028,(R (R Z6864 u54 54) u108 108),Z3028,Z3028⟩⟩,⟨⟨Z286,Z4514,Z286,Z286⟩,⟨Z1388,Z5311,Z1388,Z1388⟩,⟨Z2259,(R Z6074 u108 108),Z2259,Z2259⟩,⟨(R u64 (R u56 Z3272 56) 64),Z7238,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨Z510,Z4754,Z510,Z510⟩,⟨(R u93 Z1528 93),Z5441,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2490 49),Z6414,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3575,(R Z7543 u40 40),Z3575,Z3575⟩⟩,⟨⟨(R u80 Z823 80),Z4848,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1822,Z5586,Z1822,Z1822⟩,⟨Z2769,(R Z6644 u108 108),Z2769,Z2769⟩,⟨Z3881,(R Z7757 u52 52),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4292 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5177,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2150,Z5816,Z2150,Z2150⟩,⟨Z3049,(R Z6954 u54 54),Z3049,Z3049⟩⟩,⟨⟨(R u103 Z330 103),Z4548,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1415,(R Z5345 u84 84),Z1415,Z1415⟩,⟨(R u109 Z2321 109),(R Z6142 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3324,(R Z7312 u40 40),Z3324,Z3324⟩⟩,⟨⟨Z564,Z4782,Z564,Z564⟩,⟨(R u93 Z1581 93),Z5478,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),(R Z6502 u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3645,(R Z7592 u54 54),Z3645,Z3645⟩⟩,⟨⟨(R Z931 u84 84),Z4873,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1869 u108 108),Z5623,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u103 Z2832 103),Z6704,(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z4002,(R Z7789 u54 54),Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4046,(R Z7846 u54 54),(R u65 Z20 65)⟩,⟨Z991,Z5072,Z991,Z991⟩,⟨Z1966,Z5708,Z1966,Z1966⟩,⟨Z2972,(R Z6800 u52 52),Z2972,Z2972⟩⟩,⟨⟨(R Z166 u12 12),Z4395,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1304,Z5222,Z1304,Z1304⟩,⟨Z2198,Z5988,Z2198,Z2198⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7027 u54 54) u55 55),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z388 80),Z4663,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u76 Z1458 76),(R Z5375 u84 84),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2358 109),Z6242,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3424,(R (R Z7379 u55 55) u108 108),Z3424,Z3424⟩⟩,⟨⟨(R Z693 u16 16),Z4807,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1712,Z5527,Z1712,Z1712⟩,⟨(R u49 Z2589 49),(R Z6550 u54 54),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3732,(R Z7699 u52 52),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4183,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1095,Z5110,Z1095,Z1095⟩,⟨(R u103 Z2015 103),Z5737,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2994,(R Z6843 u54 54),Z2994,Z2994⟩⟩,⟨⟨Z256,Z4472,Z256,Z256⟩,⟨Z1357,Z5275,Z1357,Z1357⟩,⟨(R Z2238 u108 108),Z6022,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3237 u55 55),(R (R Z7158 u52 52) u54 54),(R Z3237 u55 55),(R Z3237 u55 55)⟩⟩,⟨⟨Z476,Z4706,Z476,Z476⟩,⟨(R u93 Z1497 93),(R Z5415 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2411 109),(R Z6372 u40 40),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3493,(R Z7523 u40 40),Z3493,Z3493⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4829,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R Z1788 u39 39),Z5556,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2676 u84 84) u120 120),(R (R Z6602 u40 40) u108 108),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,⟨Z3855,(R Z7737 u55 55),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4254 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1194,Z5145,Z1194,Z1194⟩,⟨Z2067,Z5780,Z2067,Z2067⟩,⟨Z3032,(R (R Z6874 u54 54) u55 55),Z3032,Z3032⟩⟩,⟨⟨Z293,Z4526,Z293,Z293⟩,⟨Z1401,(R Z5317 u84 84),Z1401,Z1401⟩,⟨(R u45 Z2298 45),(R Z6080 u52 52),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 Z3276 64),(R Z7250 u108 108),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z529,Z4758,Z529,Z529⟩,⟨(R u93 Z1533 93),Z5455,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2497 49),(R Z6424 u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3586,(R (R Z7552 u52 52) u54 54),Z3586,Z3586⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4853,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1847,Z5598,Z1847,Z1847⟩,⟨Z2779,(R (R Z6658 u52 52) u55 55),Z2779,Z2779⟩,⟨Z3979,(R (R Z7770 u40 40) u52 52),Z3979,Z3979⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4306 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1212 24),Z5186,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2157,Z5850,Z2157,Z2157⟩,⟨Z3056,(R Z6985 u108 108),Z3056,Z3056⟩⟩,⟨⟨(R u103 Z341 103),Z4580,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1422,(R Z5352 u84 84),Z1422,Z1422⟩,⟨(R u109 Z2325 109),(R Z6154 u55 55),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3333,Z7343,Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4787 u84 84),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1593 93),Z5494,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2521 113),(R Z6512 u52 52),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3672,(R (R Z7606 u40 40) u52 52),Z3672,Z3672⟩⟩,⟨⟨Z941,Z4887,Z941,Z941⟩,⟨(R u109 Z1905 109),Z5650,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2921 113),(R Z6725 u52 52),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z4010,(R (R Z7800 u40 40) u108 108),Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4126 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z997,(R Z5083 u84 84),Z997,Z997⟩,⟨Z1972,Z5714,Z1972,Z1972⟩,⟨Z2978,(R Z6812 u52 52),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z178 76),Z4415,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1322,Z5234,Z1322,Z1322⟩,⟨Z2209,Z5996,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7128,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 Z397 80),Z4671,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u93 Z1485 93),(R Z5383 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2362 109),(R Z6268 u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3452,Z7491,Z3452,Z3452⟩⟩,⟨⟨(R u80 Z708 80),Z4812,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1736,Z5533,Z1736,Z1736⟩,⟨(R u113 Z2603 113),Z6564,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3741,(R (R Z7707 u40 40) u54 54),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4190 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1142 u88 88),Z5116,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2024 103),Z5742,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2998,(R Z6850 u52 52),Z2998,Z2998⟩⟩,⟨⟨Z265,Z4479,Z265,Z265⟩,⟨Z1367,Z5295,Z1367,Z1367⟩,⟨Z2244,Z6046,Z2244,Z2244⟩,⟨(R Z3261 u128 128),(R Z7180 u40 40),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u76 Z488 76),Z4723,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1503 29),Z5425,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6382 u54 54),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3500,(R Z7527 u55 55),Z3500,Z3500⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4837,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u103 Z1798 103),Z5572,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R Z2680 u84 84) u120 120),(R (R Z6610 u40 40) u54 54),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,⟨Z3866,(R (R Z7743 u40 40) u54 54),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4262 u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1198 u88 88),Z5152,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2084 45),Z5787,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3037,Z6907,Z3037,Z3037⟩⟩,⟨⟨Z297,Z4532,Z297,Z297⟩,⟨Z1406,(R Z5328 u84 84),Z1406,Z1406⟩,⟨(R u109 Z2313 109),Z6102,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R u56 Z3281 56) 64),(R (R Z7266 u40 40) u52 52),(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩,⟨⟨(R Z537 u12 12),Z4766,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1553,Z5461,Z1553,Z1553⟩,⟨(R u113 Z2507 113),(R Z6434 u55 55),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3620,Z7578,Z3620,Z3620⟩⟩,⟨⟨Z883,Z4858,Z883,Z883⟩,⟨Z1854,Z5606,Z1854,Z1854⟩,⟨(R Z2783 u120 120),(R Z6666 u52 52),(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨(R Z3988 u84 84),(R (R Z7778 u55 55) u108 108),(R Z3988 u84 84),(R Z3988 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4347,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z5193 u84 84),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2170,Z5861,Z2170,Z2170⟩,⟨(R u64 Z3065 64),(R Z6994 u108 108),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u103 Z345 103),Z4599,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1434 u12 12),(R Z5358 u84 84),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u45 Z2330 45),Z6190,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3352,Z7350,Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4792 u84 84),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u64 (R u24 Z1624 24) 64),Z5502,(R u64 (R u24 Z1624 24) 64),(R u64 (R u24 Z1624 24) 64)⟩,⟨(R u49 Z2532 49),Z6524,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3708,(R (R Z7618 u52 52) u54 54),Z3708,Z3708⟩⟩,⟨⟨Z959,Z4892,Z959,Z959⟩,⟨Z1924,Z5654,Z1924,Z1924⟩,⟨(R u113 Z2934 113),Z6739,(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z4023,(R (R Z7810 u40 40) u54 54),Z4023,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4147,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1006 24),Z5091,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1976,Z5720,Z1976,Z1976⟩,⟨Z2985,(R Z6831 u40 40),Z2985,Z2985⟩⟩,⟨⟨Z194,Z4428,Z194,Z194⟩,⟨Z1343,Z5255,Z1343,Z1343⟩,⟨Z2215,(R Z6004 u108 108),Z2215,Z2215⟩,⟨Z3201,(R Z7132 u54 54),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z434 65),Z4687,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1489 93),(R Z5400 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2381,(R Z6278 u55 55),Z2381,Z2381⟩,⟨Z3458,(R Z7496 u54 54),Z3458,Z3458⟩⟩,⟨⟨Z722,Z4819,Z722,Z722⟩,⟨Z1756,Z5539,Z1756,Z1756⟩,⟨(R u113 Z2613 113),(R Z6576 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3761,(R Z7721 u52 52),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4219,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1146,Z5126,Z1146,Z1146⟩,⟨(R u103 Z2028 103),Z5750,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z3018,(R (R Z6857 u40 40) u52 52),Z3018,Z3018⟩⟩,⟨⟨Z277,Z4506,Z277,Z277⟩,⟨Z1380,Z5301,Z1380,Z1380⟩,⟨Z2250,Z6064,Z2250,Z2250⟩,⟨(R u64 Z3267 64),(R Z7209 u52 52),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u76 Z498 76),Z4730,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u29 Z1507 29),Z5432,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6406,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3506,(R (R Z7539 u40 40) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4842,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u103 Z1809 103),Z5579,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2719 113),(R (R Z6630 u52 52) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3875,(R (R Z7750 u55 55) u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4272 u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1204 24),Z5164,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2121 109),Z5809,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3044,(R Z6925 u108 108),Z3044,Z3044⟩⟩,⟨⟨Z308,Z4543,Z308,Z308⟩,⟨Z1410,(R Z5337 u84 84),Z1410,Z1410⟩,⟨(R u109 Z2317 109),Z6126,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3317,(R (R Z7274 u55 55) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z546 76),Z4773,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1565 29),Z5466,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),Z6494,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3639,(R Z7583 u54 54),Z3639,Z3639⟩⟩,⟨⟨Z906,Z4865,Z906,Z906⟩,⟨Z1863,Z5614,Z1863,Z1863⟩,⟨Z2828,(R Z6680 u54 54),Z2828,Z2828⟩,⟨Z3994,(R (R Z7783 u52 52) u55 55),Z3994,Z3994⟩⟩⟩,⟨⟨⟨Z141,Z4363,Z141,Z141⟩,⟨(R u56 (R u24 Z1220 24) 56),(R Z5201 u84 84),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z2182,Z5872,Z2182,Z2182⟩,⟨Z3082,(R Z7003 u52 52),Z3082,Z3082⟩⟩,⟨⟨Z354,Z4615,Z354,Z354⟩,⟨(R Z1439 u12 12),(R Z5363 u84 84),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u45 Z2334 45),(R Z6202 u40 40),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3359,(R Z7356 u52 52),Z3359,Z3359⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4798 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5509,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),(R Z6538 u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3716,Z7688,Z3716,Z3716⟩⟩,⟨⟨Z980,Z4897,Z980,Z980⟩,⟨(R (R Z1948 u40 40) u54 54),Z5661,(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨Z2953,Z6755,Z2953,Z2953⟩,⟨Z4030,(R (R Z7821 u52 52) u108 108),Z4030,Z4030⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27272 ok27272)
