import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s28049 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195205) (lf 155653) (lf 155653)) (node (lf 11142328850567594852366) (lf 131953073193006) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912724082829) (lf 1071971070926241872) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057873101) (lf 8707908128071660404772) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1155085) (lf 3309941) (lf 1155085) (lf 1155085)) (node (lf 65424633159703) (lf 138554572243056) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916693) (lf 7674674271766769500168) (lf 14295916693) (lf 14295916693)) (node (lf 17248952557) (lf 9445795929609149972560) (lf 17248952557) (lf 17248952557))) (node (node (lf 1237015) (lf 116559910174766) (lf 1237015) (lf 1237015)) (node (lf 12953559221) (lf 936833944174329870) (lf 12953559221) (lf 12953559221)) (node (lf 6241820749) (lf 8707745986390446866446) (lf 6241820749) (lf 6241820749)) (lf 114852675792889672658419772)) (node (node (lf 99517413499013) (lf 6715425576528734748700) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736550504451858438) (lf 1130517866685792292) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7852564549) (lf 891813885987192864) (lf 7852564549) (lf 7852564549)) (lf 3178761))) (node (node (node (lf 4630618117) (lf 3457357) (lf 4630618117) (lf 4630618117)) (node (lf 16174817455) (lf 9298023804341949300790) (lf 16174817455) (lf 16174817455)) (node (lf 7449747531) (lf 1071986464089030764) (lf 7449747531) (lf 7449747531)) (node (lf 9298240007368016167084) (lf 9076870032243798425638) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 918820095354028164) (lf 3359103) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9076626847213796245654) (lf 1130494775062216712) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14430134471) (lf 8560226073697495678984) (lf 14430134471) (lf 14430134471)) (lf 9224480056519836713138)) (node (node (lf 118209782210711) (lf 109963377180726) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309039) (lf 1130512368053829652) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 7305649324896429572116) (lf 1826911) (lf 1826911)) (lf 115457101795695841518534718)) (node (node (lf 126455515504774) (lf 8855392004271011168284) (lf 126455515504774) (lf 126455515504774)) (node (lf 44535120437257) (lf 1062940781927301158) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 1062958370958917664) (lf 7047274535) (lf 7047274535)) (lf 3375389))) (node (node (node (lf 2617319431) (lf 3490135) (lf 2617319431) (lf 2617319431)) (node (lf 1089971177462849682) (lf 9371909865326282195008) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 7584096337) (lf 6124958618387998687240) (lf 7584096337) (lf 7584096337)) (node (lf 140203773485231) (lf 9445624786226239815748) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 783713206178758790) (lf 123155772080156) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 516139) (lf 1130537656016338952) (lf 516139) (lf 516139)) (node (lf 15101239497) (lf 936825693675978764) (lf 15101239497) (lf 15101239497)) (lf 1135041812513980596)) (node (node (lf 1302683) (lf 139650862661696) (lf 1302683) (lf 1302683)) (node (lf 9371810785588483047582) (lf 1044920335768289302) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114587295) (lf 1107967979624333334) (lf 17114587295) (lf 17114587295)) (lf 70927023611969)) (node (node (lf 11745468587) (lf 9297978755151535980574) (lf 11745468587) (lf 11745468587)) (node (lf 114912455598217) (lf 1130533261190987832) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 1153052355081388064) (lf 15503777959) (lf 15503777959)) (lf 3326247))) (node (node (node (lf 13356032135) (lf 3178857) (lf 13356032135) (lf 13356032135)) (node (lf 134702859493557) (lf 138551887888456) (lf 134702859493557) (lf 134702859493557)) (node (lf 5839167571) (lf 1098953083653980168) (lf 5839167571) (lf 5839167571)) (node (lf 70926084153425) (lf 9002947965552190685254) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 10182981059645083369476) (lf 138549069316126) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 2056371) (lf 1130531059214909452) (lf 2056371) (lf 2056371)) (node (lf 1810587) (lf 9076861010750892507148) (lf 1810587) (lf 1810587)) (lf 140204310323383)) (node (node (lf 86441664369572614550798350) (lf 1835104) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 55531042086981) (lf 129752774836256) (lf 55531042086981) (lf 55531042086981)) (node (lf 942183) (lf 9076897045045469675542) (lf 942183) (lf 942183)) (lf 1157564759124345024)) (node (node (lf 11611234445) (lf 9298023798844391161900) (lf 11611234445) (lf 11611234445)) (node (lf 128656552321162) (lf 1153059506470518852) (lf 128656552321162) (lf 128656552321162)) (node (lf 15906726091) (lf 9445561718239270469668) (lf 15906726091) (lf 15906726091)) (lf 3359031)))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1138821) (lf 1138821)) (node (lf 16040452267) (lf 9297978767246163886132) (lf 16040452267) (lf 16040452267)) (node (lf 130306155323589) (lf 1130538760359821392) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307900154029) (lf 7674674288259443916838) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 42334217805837) (lf 3309943) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730988573316399126) (lf 1130480481410842632) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16443416773) (lf 7305793433487435923464) (lf 16443416773) (lf 16443416773)) (node (lf 16175145169) (lf 9076861061328427384936) (lf 16175145169) (lf 16175145169))) (node (node (lf 10256777044238822162438) (lf 139649654702126) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12685058221) (lf 1062934733740933134) (lf 12685058221) (lf 12685058221)) (node (lf 6241755165) (lf 9445669792535699652622) (lf 6241755165) (lf 6241755165)) (lf 141304224719085)) (node (node (lf 125356406571173) (lf 7084369465202851627036) (lf 125356406571173) (lf 125356406571173)) (node (lf 117661167575174) (lf 1071946881670430756) (lf 117661167575174) (lf 117661167575174)) (node (lf 15638241477) (lf 1098979471933243424) (lf 15638241477) (lf 15638241477)) (lf 3178765))) (node (node (node (lf 10000343173) (lf 3457359) (lf 10000343173) (lf 10000343173)) (node (lf 16107552940) (lf 131953610063926) (lf 16107552940) (lf 16107552940)) (node (lf 7449698375) (lf 1108015261108060268) (lf 7449698375) (lf 7449698375)) (node (lf 9298240007367613317292) (lf 9076689898154307928120) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1171471) (lf 3473791) (lf 1171471) (lf 1171471)) (node (lf 35737953558581) (lf 1130511267736879112) (lf 35737953558581) (lf 35737953558581)) (node (lf 16577650887) (lf 9076734907762302648328) (lf 16577650887) (lf 16577650887)) (lf 68727329169461)) (node (node (lf 12416376969) (lf 123157516910646) (lf 12416376969) (lf 12416376969)) (node (lf 8523341871) (lf 1130531059751780372) (lf 8523341871) (lf 8523341871)) (node (lf 6510338079) (lf 8560181044298291658772) (lf 6510338079) (lf 6510338079)) (lf 140204310388927)) (node (node (lf 2617548809) (lf 117658213859356) (lf 2617548809) (lf 2617548809)) (node (lf 114912455614661) (lf 1130538757541249062) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798663) (lf 1044949469739221024) (lf 7986798663) (lf 7986798663)) (lf 3490077))) (node (node (node (lf 2617434119) (lf 3473755) (lf 2617434119) (lf 2617434119)) (node (lf 29140480991253) (lf 9372026958916594040896) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192777) (lf 7305577260705321746440) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080995317913796782) (lf 9076734940747651481668) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10134659219) (lf 139648446742556) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558540946620442) (lf 698136016963354636) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123159665344712) (lf 8560027917512914272268) (lf 123159665344712) (lf 123159665344712)) (lf 1135041811574325428)) (node (node (lf 18143888187405) (lf 138551887888456) (lf 18143888187405) (lf 18143888187405)) (node (lf 11806492703664705601592) (lf 1130534358420930582) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 12986944728738600452128) (lf 7674584207470803320854) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 70926084087873)) (node (node (lf 15772016811) (lf 112160789856286) (lf 15772016811) (lf 15772016811)) (node (lf 15638077641) (lf 1130538758749208632) (lf 15638077641) (lf 15638077641)) (node (lf 7584161865) (lf 7305658340891777351716) (lf 7584161865) (lf 7584161865)) (lf 3457325))) (node (node (node (lf 1188989884648439812) (lf 3195245) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 134702859460773) (lf 131955086458956) (lf 134702859460773) (lf 134702859460773)) (node (lf 14295916691) (lf 6789140484234552836104) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107217) (lf 9003056051943247773766) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14295408787) (lf 100067101294636) (lf 14295408787) (lf 14295408787)) (node (lf 9224227824150015983770) (lf 1130534357749841932) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826971) (lf 1107963581577822222) (lf 1826971) (lf 1826971)) (lf 1144050111280234678)) (node (node (lf 999903581552459926) (lf 139654083887216) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11953940565910847266820) (lf 135250333057056) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1925349) (lf 936838887815544864) (lf 1925349) (lf 1925349)) (lf 1157563658807279808)) (node (node (lf 11611185293) (lf 112161729380396) (lf 11611185293) (lf 11611185293)) (node (lf 42336231399437) (lf 1062958374113345606) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 7674737337554715590692) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391803)))) (node (node (node (node (lf 1204363) (lf 3260743) (lf 1204363) (lf 1204363)) (node (lf 12819226767) (lf 116560312827956) (lf 12819226767) (lf 12819226767)) (node (lf 130305886822541) (lf 1130533264412213352) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091597) (lf 9445624769733565399078) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 95118293049483) (lf 3219847) (lf 95118293049483) (lf 95118293049483)) (node (lf 135802102669479) (lf 1130484879457419272) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002017000365523092) (lf 9076680864566774104072) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913395) (lf 9076897092324469669996) (lf 7986913395) (lf 7986913395))) (node (node (lf 10671546503) (lf 112162266251316) (lf 10671546503) (lf 10671546503)) (node (lf 16980091053) (lf 1130534357884059662) (lf 16980091053) (lf 16980091053)) (node (lf 16980386013) (lf 9003083042754686468110) (lf 16980386013) (lf 16980386013)) (lf 9445872513900345000124)) (node (node (lf 1368103) (lf 9297978754052024352796) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 828753601303609382) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 936856480001851424) (lf 15906676901) (lf 15906676901)) (lf 3162383))) (node (node (node (lf 11074117765) (lf 3293523) (lf 11074117765) (lf 11074117765)) (node (lf 1466419) (lf 109964048269376) (lf 1466419) (lf 1466419)) (node (lf 12322920488879407054862) (lf 1130538762373087342) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7584210991) (lf 9445777902016500924472) (lf 7584210991) (lf 7584210991))) (node (node (lf 9961448981879698046982) (lf 94568469331996) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 106115288719541) (lf 1130517864806744072) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804653068439) (lf 9076842994153359736840) (lf 135804653068439) (lf 135804653068439)) (lf 13724936101521842143284)) (node (node (lf 1220745) (lf 139650191573046) (lf 1220745) (lf 1220745)) (node (lf 12953575583) (lf 1130534358286712852) (lf 12953575583) (lf 12953575583)) (node (lf 1040479) (lf 8560226080294565445652) (lf 1040479) (lf 1040479)) (lf 9445881521099197104318)) (node (node (lf 7046750217) (lf 139648446742556) (lf 7046750217) (lf 7046750217)) (node (lf 14027399367) (lf 1130511270958104632) (lf 14027399367) (lf 14027399367)) (node (lf 16577798375) (lf 1107999865461932064) (lf 16577798375) (lf 16577798375)) (lf 3440927))) (node (node (node (lf 10134560903) (lf 3408225) (lf 10134560903) (lf 10134560903)) (node (lf 93089501971846011145191444) (lf 112163608428616) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 132506252353737) (lf 738665108095631368) (lf 132506252353737) (lf 132506252353737)) (node (lf 1974385) (lf 9076843027138708570180) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 100066161770526) (lf 14161207443) (lf 14161207443)) (node (lf 1548443) (lf 828747552983023628) (lf 1548443) (lf 1548443)) (node (lf 778323) (lf 9445624755439914237964) (lf 778323) (lf 778323)) (lf 69826975031351)) (node (node (lf 846763051944411276) (lf 138552156323916) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11806492703664571351072) (lf 91269867290656) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 12987084341976316379168) (lf 8560172038198548529174) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 141304358904033)) (node (node (lf 59926403915789) (lf 139648580960286) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560226109437932765320) (lf 1130517868833275972) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1080992019110461640) (lf 9002758795676143108132) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3408175))) (node (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 9002857885867424759956) (lf 131955623329876) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1744981) (lf 9002749773083725561864) (lf 1744981) (lf 1744981)) (node (lf 16175194345) (lf 9445795924111591833670) (lf 16175194345) (lf 16175194345))) (node (node (lf 14295474325) (lf 131952938975276) (lf 14295474325) (lf 14295474325)) (node (lf 4362575901) (lf 747675611723776014) (lf 4362575901) (lf 4362575901)) (node (lf 2056395) (lf 7231862345302922264590) (lf 2056395) (lf 2056395)) (lf 1040507)) (node (node (lf 53328528793629) (lf 7822131141761518780444) (lf 53328528793629) (lf 53328528793629)) (node (lf 117111747289221) (lf 747687708499165220) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 1107975676205760544) (lf 1990891) (lf 1990891)) (lf 3260675)) (node (node (lf 103915460010125) (lf 139649520484396) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551661581) (lf 1098987171132375110) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 9076689887159191650340) (lf 62129722466349) (lf 62129722466349)) (lf 3350935)))) (node (node (node (node (lf 1409359877) (lf 3408201) (lf 1409359877) (lf 1409359877)) (node (lf 131403384938639) (lf 7379562420672666271798) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132620) (lf 1130537662458789992) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590573) (lf 9003056034351061729318) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112710479093893) (lf 3441021) (lf 112710479093893) (lf 112710479093893)) (node (lf 135801968320663) (lf 137997836353544) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 8707754990291166740488) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662515) (lf 9445840982098098176110) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429642887) (lf 1474612) (lf 14429642887) (lf 14429642887)) (node (lf 4362592311) (lf 1130485979774369812) (lf 4362592311) (lf 4362592311)) (node (lf 14832803997) (lf 891794094777696276) (lf 14832803997) (lf 14832803997)) (lf 70927023792239)) (node (node (lf 100617059360903) (lf 7822320292945868685340) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874311) (lf 936839992360697894) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 1107993268392067104) (lf 1892455) (lf 1892455)) (lf 3277077))) (node (node (node (lf 13221798021) (lf 3539285) (lf 13221798021) (lf 13221798021)) (node (lf 12148170899) (lf 116561118134336) (lf 12148170899) (lf 12148170899)) (node (lf 6510223437) (lf 1130538762775740532) (lf 6510223437) (lf 6510223437)) (node (lf 110621361578709332567834670) (lf 7674737355146901635140) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 86871016292486) (lf 105563585773596) (lf 86871016292486) (lf 86871016292486)) (node (lf 105565532897460) (lf 1130533257969762312) (lf 105565532897460) (lf 105565532897460)) (node (lf 14430150857) (lf 9445795890026731372552) (lf 14430150857) (lf 14430150857)) (lf 139104664461525)) (node (node (lf 237595) (lf 123158187999296) (lf 237595) (lf 237595)) (node (lf 17114325175) (lf 1130494776001740822) (lf 17114325175) (lf 17114325175)) (node (lf 17114603743) (lf 9076861015148939018260) (lf 17114603743) (lf 17114603743)) (lf 70927023841377)) (node (node (lf 7046897673) (lf 6715425577628246376478) (lf 7046897673) (lf 7046897673)) (node (lf 13490512009) (lf 1130517868027969592) (lf 13490512009) (lf 13490512009)) (node (lf 16040911047) (lf 1108013059601661984) (lf 16040911047) (lf 16040911047)) (lf 3162407))) (node (node (node (lf 11208351879) (lf 3162467) (lf 11208351879) (lf 11208351879)) (node (lf 99517816152213) (lf 123158724870216) (lf 99517816152213) (lf 99517816152213)) (node (lf 131956429430988) (lf 891787497707929608) (lf 131956429430988) (lf 131956429430988)) (node (lf 70926084202601) (lf 9445795923012080205892) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 29139004465171) (lf 116558836432926) (lf 29139004465171) (lf 29139004465171)) (node (lf 1564827) (lf 1130512367516958732) (lf 1564827) (lf 1564827)) (node (lf 1827037) (lf 9002947933666353479692) (lf 1827037) (lf 1827037)) (lf 113039213249465437307715638)) (node (node (lf 8117414155484147122316) (lf 138552693194836) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17248559289) (lf 138001997414432) (lf 17248559289) (lf 17248559289)) (node (lf 17248821457) (lf 8560226081394077073430) (lf 17248821457) (lf 17248821457)) (lf 141304224686273)) (node (node (lf 11068532865973856059404) (lf 7379517379178834346028) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5167996939) (lf 1130533261996294212) (lf 5167996939) (lf 5167996939)) (node (lf 131957033582792) (lf 8560118002699601379364) (lf 131957033582792) (lf 131957033582792)) (lf 3375413))) (node (node (node (lf 13624254603) (lf 3482023) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 131955757547606) (lf 1499191) (lf 1499191)) (node (lf 12544200348022960848916) (lf 8707610875103090622472) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 141303419347177) (lf 9003056057440805912656) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 99516339626117) (lf 100067235512366) (lf 99516339626117) (lf 99516339626117)) (node (lf 8389107765) (lf 882790748645785614) (lf 8389107765) (lf 8389107765)) (node (lf 6510321749) (lf 8781388847497343172622) (lf 6510321749) (lf 6510321749)) (lf 2056427)) (node (node (lf 1297089473536073756) (lf 7822194192156302082076) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 1026937276696404100) (lf 882795697320525860) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7852597349) (lf 1044926379994693664) (lf 7852597349) (lf 7852597349)) (lf 3449251)) (node (node (lf 61026049777679) (lf 105564793733166) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947084) (lf 1044949473161969744) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110016382146554406048989228) (lf 8781587017975575740452) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3506497))))) (node (node (node (node (node (lf 155659) (lf 3227973) (lf 155659) (lf 155659)) (node (lf 11142328850567594819598) (lf 138550143057966) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130305886871749) (lf 1130534362313244752) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873069) (lf 9003056033251550101540) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 24740957888523) (lf 3162487) (lf 24740957888523) (lf 24740957888523)) (node (lf 93694038668630720082395158) (lf 139654083887216) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832804037) (lf 8560117987306438590472) (lf 14832804037) (lf 14832804037)) (node (lf 16175177937) (lf 9076870055333542608976) (lf 16175177937) (lf 16175177937))) (node (node (lf 47832447049751) (lf 131953073193006) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559213) (lf 1130517865209397262) (lf 12953559213) (lf 12953559213)) (node (lf 8389369941) (lf 8560181040999756775438) (lf 8389369941) (lf 8389369941)) (lf 114852675792889672658288700)) (node (node (lf 125906229502117) (lf 7527082315773431414812) (lf 125906229502117) (lf 125906229502117)) (node (lf 118210990497927) (lf 1044925283906158628) (lf 118210990497927) (lf 118210990497927)) (node (lf 6778560549) (lf 936849882931986464) (lf 6778560549) (lf 6778560549)) (lf 3211529))) (node (node (node (lf 4630683653) (lf 3490125) (lf 4630683653) (lf 4630683653)) (node (lf 16174817453) (lf 109963377180726) (lf 16174817453) (lf 16174817453)) (node (lf 7449747527) (lf 1130534364192292972) (lf 7449747527) (lf 7449747527)) (node (lf 8855504637150434525356) (lf 9076897053841562697766) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 918828891447050372) (lf 3383707) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076653869361651826838) (lf 828747552714588168) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577650899) (lf 8707800026287440527368) (lf 16577650899) (lf 16577650899)) (lf 2007157)) (node (node (lf 7896026205551422750854) (lf 112162400469046) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309023) (lf 936833944576983060) (lf 4228309023) (lf 4228309023)) (node (lf 6510338135) (lf 7674584206371291693076) (lf 6510338135) (lf 6510338135)) (lf 141304358953199)) (node (node (lf 126456052375686) (lf 116558702215196) (lf 126456052375686) (lf 126456052375686)) (node (lf 57729259970569) (lf 1130533259983028262) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986864231) (lf 1098987168514752544) (lf 7986864231) (lf 7986864231)) (lf 3391773))) (node (node (node (lf 4764803079) (lf 3539287) (lf 4764803079) (lf 4764803079)) (node (lf 1482805) (lf 123158187999296) (lf 1482805) (lf 1482805)) (node (lf 53331750395977) (lf 7305550239107557474312) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773452463) (lf 8560226106682844512324) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1543675923) (lf 131951865233436) (lf 1543675923) (lf 1543675923)) (node (lf 516123) (lf 1130538755527983112) (lf 516123) (lf 516123)) (node (lf 1843413) (lf 1062926485121400844) (lf 1843413) (lf 1843413)) (lf 1135041812513849524)) (node (node (lf 1269907) (lf 112163608428616) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 1130531059885998102) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 1153003976569126934) (lf 1843297) (lf 1843297)) (lf 70926889525345)) (node (node (lf 11611234443) (lf 105563719991326) (lf 11611234443) (lf 11611234443)) (node (lf 15638012101) (lf 1071957876786708536) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266164902) (lf 1108019656671526944) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375405))) (node (node (node (lf 7305658333200028598407) (lf 3211625) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716973625493) (lf 139651399532616) (lf 101716973625493) (lf 101716973625493)) (node (lf 12470512451469814947858) (lf 1107960283042938888) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 111225898279995991999184976) (lf 9076734941847163109446) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10182981059645553156100) (lf 139648580960286) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1400987) (lf 1062934733606715404) (lf 1400987) (lf 1400987)) (node (lf 1827027) (lf 6051198666989325418510) (lf 1827027) (lf 1827027)) (lf 140204310192311)) (node (node (lf 86441664369572064459407374) (lf 138553498501216) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 46734412128261) (lf 130852286480416) (lf 46734412128261) (lf 46734412128261)) (node (lf 942187) (lf 747687700647411744) (lf 942187) (lf 942187)) (lf 1157564759124213952)) (node (node (lf 15906218155) (lf 7527172396562072010796) (lf 15906218155) (lf 15906218155)) (node (lf 1679437) (lf 1130517868967493702) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 7305793448880598712356) (lf 15906726059) (lf 15906726059)) (lf 3424567)))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1204357) (lf 1204357)) (node (lf 12819226791) (lf 9371765743541136310324) (lf 12819226791) (lf 12819226791)) (node (lf 114912724033677) (lf 1153035864219058256) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091621) (lf 8560118003799113007142) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887797112474035109892) (lf 3342711) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 101717107957927) (lf 698136016694919176) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295802005) (lf 7674728314962298044424) (lf 14295802005) (lf 14295802005)) (node (lf 17248952529) (lf 9445795942803289505896) (lf 17248952529) (lf 17248952529))) (node (node (lf 10671546515) (lf 100067638165556) (lf 10671546515) (lf 10671546515)) (node (lf 12685058205) (lf 1130533258372415502) (lf 12685058205) (lf 12685058205)) (node (lf 8389369885) (lf 8707908115977032499214) (lf 8389369885) (lf 8389369885)) (lf 141304224653501)) (node (node (lf 125355869642884) (lf 7527091322972686172188) (lf 125355869642884) (lf 125355869642884)) (node (lf 126457260597382) (lf 1130534359360454692) (lf 126457260597382) (lf 126457260597382)) (node (lf 15638241445) (lf 1107986671322202144) (lf 15638241445) (lf 15638241445)) (lf 3195149))) (node (node (node (lf 11074084997) (lf 3490127) (lf 11074084997) (lf 11074084997)) (node (lf 131954281660588) (lf 138550679928886) (lf 131954281660588) (lf 131954281660588)) (node (lf 7449665551) (lf 1130538762238869612) (lf 7449665551) (lf 7449665551)) (node (lf 1957999) (lf 8560226100085774745656) (lf 1957999) (lf 1957999))) (node (node (lf 25840603750411) (lf 3506559) (lf 25840603750411) (lf 25840603750411)) (node (lf 3825655861) (lf 891797947497889800) (lf 3825655861) (lf 3825655861)) (node (lf 14430036119) (lf 9445669789237164769288) (lf 14430036119) (lf 14430036119)) (lf 64328208916533)) (node (node (lf 1237129) (lf 131953610063926) (lf 1237129) (lf 1237129)) (node (lf 8523341855) (lf 1062934734143586324) (lf 8523341855) (lf 8523341855)) (node (lf 778327) (lf 8707754996888236507156) (lf 778327) (lf 778327)) (lf 9445881521099734106334)) (node (node (lf 7046750245) (lf 131951865233436) (lf 7046750245) (lf 7046750245)) (node (lf 13490512069) (lf 1153012774474874918) (lf 13490512069) (lf 13490512069)) (node (lf 7986798631) (lf 1062963868517138464) (lf 7986798631) (lf 7986798631)) (lf 3522845))) (node (node (node (lf 4764917767) (lf 3539291) (lf 4764917767) (lf 4764917767)) (node (lf 31339638464533) (lf 138551351017536) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716473473078755400) (lf 7674512142180183867400) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1144046262788374702) (lf 9445669822222513602628) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 12013707411) (lf 94568603549726) (lf 12013707411) (lf 12013707411)) (node (lf 1564861) (lf 1130481581190922252) (lf 1564861) (lf 1564861)) (node (lf 778333) (lf 9445471633052583362572) (lf 778333) (lf 778333)) (lf 2023543)) (node (node (lf 85837127663781805736280084) (lf 116561923440716) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 96718788228421268288241696) (lf 1130537656955863062) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 12987084341976450695200) (lf 8560027923010472411158) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 141304359002353)) (node (node (lf 1053937981860438154) (lf 116558836432926) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14027399305) (lf 1153059505665212472) (lf 14027399305) (lf 14027399305)) (node (lf 13282160193960349040712) (lf 7674593222366639472676) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3506477))) (node (node (node (lf 13490004103) (lf 3244397) (lf 13490004103) (lf 13490004103)) (node (lf 134702322458773) (lf 138552156323916) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309215443) (lf 7674584199774221926408) (lf 16309215443) (lf 16309215443)) (node (lf 16175194349) (lf 9076843028238220197958) (lf 16175194349) (lf 16175194349))) (node (node (lf 99516339626131) (lf 105564659515436) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548349) (lf 1153059502712422412) (lf 1548349) (lf 1548349)) (node (lf 1728715) (lf 1152999578522615822) (lf 1728715) (lf 1728715)) (lf 1112522164304265398)) (node (node (lf 999903581552459918) (lf 2064508) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 117111747322053) (lf 138005219033120) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 1044925280483049504) (lf 1990885) (lf 1990885)) (lf 3162371)) (node (node (lf 15906218149) (lf 116559775957036) (lf 15906218149) (lf 15906218149)) (node (lf 59928820162629) (lf 1130533262130511942) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 8560181053094384680996) (lf 1941613) (lf 1941613)) (lf 3440955)))) (node (node (node (node (lf 80273610948740) (lf 3293511) (lf 80273610948740) (lf 80273610948740)) (node (lf 16040583343) (lf 131953475846196) (lf 16040583343) (lf 16040583343)) (node (lf 8707854109071898132676) (lf 1071984265065775208) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091565) (lf 8560226090190170095654) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112710479093899) (lf 3375485) (lf 112710479093899) (lf 112710479093899)) (node (lf 135802102669463) (lf 698140414741495816) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 9445615746041636225032) (lf 1761367) (lf 1761367)) (node (lf 7852679251) (lf 9445840980998586548332) (lf 7852679251) (lf 7852679251))) (node (node (lf 12282224791) (lf 116560312827956) (lf 12282224791) (lf 12282224791)) (node (lf 16980091037) (lf 1130537656418992142) (lf 16980091037) (lf 16980091037)) (node (lf 15101304989) (lf 9076870019049658892302) (lf 15101304989) (lf 15101304989)) (lf 9445872513899808129212)) (node (node (lf 3691372583) (lf 7822284264148849655836) (lf 3691372583) (lf 3691372583)) (node (lf 44535120453701) (lf 1130504672680280102) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 1044942872669356064) (lf 16443547845) (lf 16443547845)) (lf 3244303))) (node (node (node (lf 13221601413) (lf 3375445) (lf 13221601413) (lf 13221601413)) (node (lf 3691421747) (lf 112163071557696) (lf 3691421747) (lf 3691421747)) (node (lf 12322920488879407022094) (lf 1153052356893474926) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 8523735147) (lf 9076861034940148318264) (lf 8523735147) (lf 8523735147))) (node (node (lf 96217938911371) (lf 95667980976156) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416639157) (lf 1044920334828765192) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 9445777875628221857800) (lf 135804116066455) (lf 135804116066455)) (lf 139104664576213)) (node (node (lf 1515669) (lf 109964048269376) (lf 1515669) (lf 1515669)) (node (lf 17114341567) (lf 1130538756333289492) (lf 17114341567) (lf 17114341567)) (node (lf 778271) (lf 9076734914359372414996) (lf 778271) (lf 778271)) (lf 9408965512754617893054)) (node (node (lf 3825508361) (lf 94568603549726) (lf 3825508361) (lf 3825508361)) (node (lf 128107132035271) (lf 891813891691561016) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 1153035862406725664) (lf 15638257863) (lf 15638257863)) (lf 3473695))) (node (node (node (lf 11208302727) (lf 3490145) (lf 11208302727) (lf 11208302727)) (node (lf 93091568025198314593337380) (lf 9298077857433082495048) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1080987069898653896) (lf 747672307484590088) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946281) (lf 9445777908613570691140) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161436819) (lf 105563719991326) (lf 14161436819) (lf 14161436819)) (node (lf 2056381) (lf 1130504670935449612) (lf 2056381) (lf 2056381)) (node (lf 778315) (lf 8560226075896518934540) (lf 778315) (lf 778315)) (lf 65427854778423)) (node (node (lf 990878240020267148) (lf 139651667968076) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575609) (lf 101165472088096) (lf 12953575609) (lf 12953575609)) (node (lf 15101321425) (lf 8707745990788493377558) (lf 15101321425) (lf 15101321425)) (lf 141304358904001)) (node (node (lf 11068316684945203691532) (lf 7527082324569524437036) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1663051) (lf 1044942876092203076) (lf 1663051) (lf 1663051)) (node (lf 131957033582820) (lf 9445480653445977653284) (lf 131957033582820) (lf 131957033582820)) (lf 3457327))) (node (node (node (lf 1006739467) (lf 3375473) (lf 1006739467) (lf 1006739467)) (node (lf 9002839869819446395028) (lf 9372026969911710318676) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135158293) (lf 9445471630853560107016) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303419363537) (lf 9445804931310846591046) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 12147925125) (lf 1409068) (lf 12147925125) (lf 12147925125)) (node (lf 8389140541) (lf 1130494775464869902) (lf 8389140541) (lf 8389140541)) (node (lf 1663131) (lf 7305649321597894688782) (lf 1663131) (lf 1663131)) (lf 2072827)) (node (node (lf 53330676293663) (lf 86871887822876) (lf 53330676293663) (lf 53330676293663)) (node (lf 1026937276964864197) (lf 1130494776941264932) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 133056612319460) (lf 1153011673150554144) (lf 133056612319460) (lf 133056612319460)) (lf 3293443)) (node (node (lf 130303739076749) (lf 7084369475098456277038) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 1130537660177088582) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792429613) (lf 9445624768634053771300) (lf 68726792429613) (lf 68726792429613)) (lf 3375425)))) (node (node (node (node (lf 2483101701) (lf 3375437) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959233624260750) (lf 7527136373262611120182) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854107422429315212) (lf 1130538761970434152) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307497500845) (lf 9076843010646034153510) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552835717) (lf 3473789) (lf 112711552835717) (lf 112711552835717)) (node (lf 7010591510958326464662) (lf 738675560167014408) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104422856248672326) (lf 9002902895471056437256) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 16577880275)) (node (node (lf 14429905047) (lf 138550545711156) (lf 14429905047) (lf 14429905047)) (node (lf 4362592303) (lf 1130494775867523092) (lf 4362592303) (lf 4362592303)) (node (lf 16980353229) (lf 1044916484389994516) (lf 16980353229) (lf 16980353229)) (lf 115457138711704186634747998)) (node (node (lf 127005875364007) (lf 7822338307344378200092) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 1130517866820010022) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449944167) (lf 1153029265336860704) (lf 7449944167) (lf 7449944167)) (lf 3162391))) (node (node (node (lf 1105927) (lf 3359063) (lf 1105927) (lf 1105927)) (node (lf 16308936883) (lf 9298113881832055013440) (lf 16308936883) (lf 16308936883)) (node (lf 7583965261) (lf 1153059509691744372) (lf 7583965261) (lf 7583965261)) (node (lf 140203907735787) (lf 8560181070686570725444) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 95667109314694) (lf 109961632350236) (lf 95667109314694) (lf 95667109314694)) (node (lf 516157) (lf 1071941932593037320) (lf 516157) (lf 516157)) (node (lf 1761493) (lf 9076897037348888281096) (lf 1761493) (lf 1761493)) (lf 139104664461493)) (node (node (lf 253979) (lf 131954281152576) (lf 253979) (lf 253979)) (node (lf 12819226783) (lf 828747553654112278) (lf 12819226783) (lf 12819226783)) (node (lf 15101321375) (lf 891795194289324054) (lf 15101321375) (lf 15101321375)) (lf 70927023841345)) (node (node (lf 1400875) (lf 98966650126366) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 1044936279022436408) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 1153049056546455584) (lf 16040911015) (lf 16040911015)) (lf 3211559))) (node (node (node (lf 13355835527) (lf 3195235) (lf 13355835527) (lf 13355835527)) (node (lf 134702322573477) (lf 131954818023496) (lf 134702322573477) (lf 134702322573477)) (node (lf 131956429430984) (lf 936823494652723208) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856913489) (lf 8560226107782356140102) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 29139004465157) (lf 123155906297886) (lf 29139004465157) (lf 29139004465157)) (node (lf 2056383) (lf 936833944040112140) (lf 2056383) (lf 2056383)) (node (lf 1810643) (lf 9445669791436188024844) (lf 1810643) (lf 1810643)) (lf 140204310421719)) (node (node (lf 1302559) (lf 139652204838996) (lf 1302559) (lf 1302559)) (node (lf 1153027620231151800) (lf 114359611818016) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942032) (lf 8707908120375079010326) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 141304224555201)) (node (node (lf 90673421238057828838834188) (lf 9371765739143089799212) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 876619) (lf 1130534361507938372) (lf 876619) (lf 876619)) (node (lf 131957033566408) (lf 8707691955289546227748) (lf 131957033566408) (lf 131957033566408)) (lf 3391797))) (node (node (node (lf 11476787339) (lf 3178869) (lf 11476787339) (lf 11476787339)) (node (lf 31339772698647) (lf 131956428636256) (lf 31339772698647) (lf 31339772698647)) (node (lf 12544308438262509879316) (lf 9002758780282980319240) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507057856721) (lf 9076843033735778336848) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 117110136348821) (lf 105564793733166) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094009373) (lf 1130511268139532302) (lf 4094009373) (lf 4094009373)) (node (lf 6510321741) (lf 9002749776382260445198) (lf 6510321741) (lf 6510321741)) (lf 2072701)) (node (node (lf 1351717) (lf 94568469331996) (lf 1351717) (lf 1351717)) (node (lf 1026937276964839556) (lf 891802896575283236) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7047258181) (lf 1107976775717404704) (lf 7047258181) (lf 7047258181)) (lf 3482023)) (node (node (lf 11142112669538808283150) (lf 9371810776238875213870) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344827939109294114897932) (lf 1130531063778312272) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110016824881924623630434348) (lf 9002947946860493013028) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3522881))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3260741) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 11745452199) (lf 139649654702126) (lf 11745452199) (lf 11745452199)) (node (lf 130305886871693) (lf 1130537660848177232) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639757) (lf 9445777891021384646692) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 42333143932939) (lf 3211639) (lf 42333143932939) (lf 42333143932939)) (node (lf 93696104730989123407855654) (lf 139654889193596) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443482325) (lf 8707691939896383438856) (lf 16443482325) (lf 16443482325)) (node (lf 141303419314385) (lf 9445840965605423759440) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10256632915856606773254) (lf 1425454) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559197) (lf 1044920335231418382) (lf 12953559197) (lf 12953559197)) (node (lf 6241820701) (lf 9002902898769591320590) (lf 6241820701) (lf 6241820701)) (lf 114852675792889672121417788)) (node (node (lf 125906229436549) (lf 8855247889082935050268) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023044231) (lf 1130531060825522212) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906709733) (lf 1044936275599491104) (lf 15906709733) (lf 15906709733)) (lf 3293449))) (node (node (node (lf 4630814725) (lf 3539277) (lf 4630814725) (lf 4630814725)) (node (lf 12886327468) (lf 116560447045686) (lf 12886327468) (lf 12886327468)) (node (lf 5436399631) (lf 1099008061853302892) (lf 5436399631) (lf 5436399631)) (node (lf 9298240007368015970476) (lf 7674737348549831868472) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 918828892453707914) (lf 3408255) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9076653868811560468630) (lf 1130504670667014152) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430134423) (lf 8781587002582412951560) (lf 14430134423) (lf 14430134423)) (lf 68727329415253)) (node (node (lf 10134659209) (lf 116560447045686) (lf 10134659209) (lf 10134659209)) (node (lf 8523341879) (lf 1130517865612050452) (lf 8523341879) (lf 8523341879)) (node (lf 794719) (lf 8560027921910960783380) (lf 794719) (lf 794719)) (lf 141304358887647)) (node (node (lf 1035927981531652230) (lf 9298113862040845713436) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729796874249) (lf 1130534359494672422) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927751) (lf 1107994367903711264) (lf 7449927751) (lf 7449927751)) (lf 3440925))) (node (node (node (lf 1543626759) (lf 3359067) (lf 1543626759) (lf 1543626759)) (node (lf 31339638579237) (lf 9371954901322555981888) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843418185) (lf 8559928836122088685576) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144046262788374758) (lf 8707800059272789360708) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5570207763) (lf 1277980) (lf 5570207763) (lf 5570207763)) (node (lf 1007679) (lf 1153006725885853704) (lf 1007679) (lf 1007679)) (node (lf 1745097) (lf 1107962482066194444) (lf 1745097) (lf 1745097)) (lf 1103514964915290292)) (node (node (lf 1269899) (lf 131954818023496) (lf 1269899) (lf 1269899)) (node (lf 70922862534689) (lf 1062934734277804054) (lf 70922862534689) (lf 70922862534689)) (node (lf 70925010214945) (lf 7231862349700968775702) (lf 70925010214945) (lf 70925010214945)) (lf 70926889525313)) (node (node (lf 15772000427) (lf 9371810767442782191646) (lf 15772000427) (lf 15772000427)) (node (lf 13490495625) (lf 1130534360702631992) (lf 13490495625) (lf 13490495625)) (node (lf 1908841) (lf 1153056753127964704) (lf 1908841) (lf 1908841)) (lf 3391789))) (node (node (node (lf 1122313) (lf 3228009) (lf 1122313) (lf 1122313)) (node (lf 134702591025317) (lf 116561923440716) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430150867) (lf 1152996279987732488) (lf 14430150867) (lf 14430150867)) (node (lf 13577380161132323242064) (lf 9445669823322025230406) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10537312403) (lf 95669054717996) (lf 10537312403) (lf 10537312403)) (node (lf 2056363) (lf 1130533258238197772) (lf 2056363) (lf 2056363)) (node (lf 1827019) (lf 9445408583757311688718) (lf 1827019) (lf 1827019)) (lf 1144050111280365782)) (node (node (lf 855771350710796430) (lf 1966192) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11953940565911115726917) (lf 138004682096672) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 1594336947366314084) (lf 828752495148040224) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 9482770506746634698944)) (node (node (lf 130303739125901) (lf 9371846803936382615596) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388921925) (lf 1044943975603830854) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943819) (lf 7674728330355460833316) (lf 16040943819) (lf 16040943819)) (lf 3473719)))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 1138823) (lf 1138823)) (node (lf 11745419407) (lf 105565196386356) (lf 11745419407) (lf 11745419407)) (node (lf 130306155323533) (lf 1153059507275825232) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057823949) (lf 8707691956389057855526) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9887797121270128132100) (lf 3449251) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015777091751) (lf 1130481580922486792) (lf 105015777091751) (lf 105015777091751)) (node (lf 16443416725) (lf 8560172030501967134728) (lf 16443416725) (lf 16443416725)) (node (lf 9445818464107210014928) (lf 9076897090125446414440) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12282159251) (lf 105565196386356) (lf 12282159251) (lf 12282159251)) (node (lf 16980091061) (lf 1071941932995690510) (lf 16980091061) (lf 16980091061)) (node (lf 15101305045) (lf 9003056021156922195982) (lf 15101305045) (lf 15101305045)) (lf 9445872513900345131228)) (node (node (lf 125356406513796) (lf 7822239228152575868956) (lf 125356406513796) (lf 125356406513796)) (node (lf 1035945575462789254) (lf 1153011674963247140) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16443613413) (lf 1153022668266995744) (lf 16443613413) (lf 16443613413)) (lf 3244301))) (node (node (node (lf 13221568645) (lf 3539279) (lf 13221568645) (lf 13221568645)) (node (lf 16107700398) (lf 139650191573046) (lf 16107700398) (lf 16107700398)) (node (lf 12322920488879407054918) (lf 1153059509154873452) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 8523751535) (lf 8707908139066776682552) (lf 8523751535) (lf 8523751535))) (node (node (lf 2080497675) (lf 3539327) (lf 2080497675) (lf 2080497675)) (node (lf 4362543159) (lf 1130512367248523272) (lf 4362543159) (lf 4362543159)) (node (lf 16577650839) (lf 8707908112678497615880) (lf 16577650839) (lf 16577650839)) (lf 13724936101522781667380)) (node (node (lf 1515671) (lf 1490998) (lf 1515671) (lf 1515671)) (node (lf 12953575607) (lf 1130533258775068692) (lf 12953575607) (lf 12953575607)) (node (lf 8523604055) (lf 9076689878363098628116) (lf 8523604055) (lf 8523604055)) (lf 9445881521099734106302)) (node (node (lf 3825524745) (lf 9298239962830412316700) (lf 3825524745) (lf 3825524745)) (node (lf 128106595147973) (lf 1153059504457252902) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 1071971067906097184) (lf 6912794663) (lf 6912794663)) (lf 3359007))) (node (node (node (lf 4765048839) (lf 3318163) (lf 4765048839) (lf 4765048839)) (node (lf 64325255864357) (lf 139650862661696) (lf 64325255864357) (lf 64325255864357)) (node (lf 132505178579145) (lf 8559955857719852957704) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144046262788341934) (lf 8707908145663846449220) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 14161191059) (lf 95668115193886) (lf 14161191059) (lf 14161191059)) (node (lf 1548467) (lf 1130484879725854732) (lf 1548467) (lf 1548467)) (node (lf 761931) (lf 9076680866765797359628) (lf 761931) (lf 761931)) (lf 69826975260759)) (node (node (lf 85837127663781805736280076) (lf 131955086458956) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705601568) (lf 1153059503383511062) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 106390194929471084095471648) (lf 7305793441184017317910) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 141304359002337)) (node (node (lf 1417261) (lf 131951999451166) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 891820488761327684) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789404873) (lf 8560036937906308562980) (lf 132506789404873) (lf 132506789404873)) (lf 3522861))) (node (node (node (lf 13490004101) (lf 3260781) (lf 13490004101) (lf 13490004101)) (node (lf 6936804533563976614036) (lf 139651667968076) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134419) (lf 8560027915313891016712) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363561) (lf 9445777909713082318918) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10537312389) (lf 112161729380396) (lf 10537312389) (lf 10537312389)) (node (lf 4362575925) (lf 85221680873486) (lf 4362575925) (lf 4362575925)) (node (lf 2056403) (lf 6125057700878335901710) (lf 2056403) (lf 2056403)) (lf 1144050110474928310)) (node (node (lf 8191210140077751713934) (lf 2080894) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 112713432342661) (lf 140747891277856) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 1062939679260966944) (lf 1925351) (lf 1925351)) (lf 3187075)) (node (node (lf 12684992653) (lf 131952938975276) (lf 12684992653) (lf 12684992653)) (node (lf 44535388872717) (lf 1071965573368102982) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930637) (lf 8781541981979301953572) (lf 68727060930637) (lf 68727060930637)) (lf 3473723)))) (node (node (node (node (lf 1089541) (lf 3342663) (lf 1089541) (lf 1089541)) (node (lf 16040452239) (lf 138550545711156) (lf 16040452239) (lf 16040452239)) (node (lf 8117504253868195217548) (lf 1130534363923857512) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057627309) (lf 8707800042780114944038) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112711552835723) (lf 3391869) (lf 112711552835723) (lf 112711552835723)) (node (lf 135801968418983) (lf 1130485978969063432) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426781003847) (lf 7674737322161552801800) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577896691) (lf 9076897093423981297774) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429708439) (lf 123157382692916) (lf 14429708439) (lf 14429708439)) (node (lf 9298023808193998979228) (lf 1153006726288506894) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 14832804045) (lf 9076897040647423164430) (lf 14832804045) (lf 14832804045)) (lf 9335178535360133824700)) (node (node (lf 3154436103) (lf 105563585773596) (lf 3154436103) (lf 3154436103)) (node (lf 57729259987013) (lf 1130511269750145062) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 1062957271447273504) (lf 16443547813) (lf 16443547813)) (lf 3391763))) (node (node (node (lf 11074183301) (lf 3391829) (lf 11074183301) (lf 11074183301)) (node (lf 7717953587) (lf 9298077853035035983936) (lf 7717953587) (lf 7717953587)) (node (lf 1712209) (lf 1153059509289091182) (lf 1712209) (lf 1712209)) (node (lf 8523735143) (lf 9076897063737167347768) (lf 8523735143) (lf 8523735143))) (node (node (lf 96217938911367) (lf 98966515908636) (lf 96217938911367) (lf 96217938911367)) (node (lf 12953526455) (lf 1130531058946473992) (lf 12953526455) (lf 12953526455)) (node (lf 9076798001593970114710) (lf 8781713103371979554824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139104664576181)) (node (node (lf 1515657) (lf 112163071557696) (lf 1515657) (lf 1515657)) (node (lf 12819292335) (lf 1153002877058244628) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 8707908119275567382548) (lf 8523603999) (lf 8523603999)) (lf 2105473)) (node (node (lf 7046897701) (lf 9371720695450234617886) (lf 7046897701) (lf 7046897701)) (node (lf 114912455614601) (lf 1130512370469748792) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 1062977062656868384) (lf 15638257831) (lf 15638257831)) (lf 3490079))) (node (node (node (lf 13355786375) (lf 3514795) (lf 13355786375) (lf 13355786375)) (node (lf 93091568025198314593337364) (lf 9371864833728054919240) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159329734856) (lf 828737101985218568) (lf 123159329734856) (lf 123159329734856)) (node (lf 70926084202605) (lf 8781713136357328388164) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 7748434236364146507923) (lf 109961766567966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564851) (lf 882782501033508876) (lf 1564851) (lf 1564851)) (node (lf 680011) (lf 8707800028486463782924) (lf 680011) (lf 680011)) (lf 13798732086116386390102)) (node (node (lf 990895282651873428) (lf 131955623329876) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559225) (lf 107762541953056) (lf 12953559225) (lf 12953559225)) (node (lf 15101305041) (lf 7674737329858134196246) (lf 15101305041) (lf 15101305041)) (lf 141304358772929)) (node (node (lf 11068532865973856059428) (lf 98967589650476) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 630859) (lf 1130531062973005892) (lf 630859) (lf 630859)) (node (lf 1080992019110461640) (lf 7305739405685070168100) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3506479))) (node (node (node (lf 9597722763) (lf 3408241) (lf 9597722763) (lf 9597722763)) (node (lf 9002857884217955877012) (lf 138552693194836) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 6789149491433807593480) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248952559) (lf 9076897071433748742214) (lf 17248952559) (lf 17248952559))) (node (node (lf 14295408773) (lf 138550008840236) (lf 14295408773) (lf 14295408773)) (node (lf 4094074925) (lf 828747553117241358) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956932425629850) (lf 7674584203072756809742) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2089211)) (node (node (lf 53330676293661) (lf 9371657643955939688476) (lf 53330676293661) (lf 53330676293661)) (node (lf 954875284611965060) (lf 828752501791981604) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1876069) (lf 828753594659684384) (lf 1876069) (lf 1876069)) (lf 3318163)) (node (node (lf 8707709974640019669132) (lf 7896026214343152943150) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344237589254090412032012) (lf 1130538759688732742) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792233005) (lf 8560226089090658467876) (lf 68726792233005) (lf 68726792233005)) (lf 3408193)))) (node (node (node (node (lf 4630585349) (lf 3391821) (lf 4630585349) (lf 4630585349)) (node (lf 12953444525) (lf 7822284278442500816950) (lf 12953444525) (lf 12953444525)) (node (lf 8707854109071898083468) (lf 1153049058358591592) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127393965) (lf 9445777892120896274470) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112711552966797) (lf 3506557) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653869361651925158) (lf 1130493675550572552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12617996332616565440534) (lf 9076689871766028861448) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 16577880243)) (node (node (lf 118208171532435) (lf 139650057355316) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362592287) (lf 828747553519894548) (lf 4362592287) (lf 4362592287)) (node (lf 14832738461) (lf 1107966880112705556) (lf 14832738461) (lf 14832738461)) (lf 115457138711704186634616894)) (node (node (lf 100067236438150) (lf 112160655638556) (lf 100067236438150) (lf 100067236438150)) (node (lf 57729259986953) (lf 1044926383417786406) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986815079) (lf 936857579513495584) (lf 7986815079) (lf 7986815079)) (lf 3277079))) (node (node (node (lf 1006706695) (lf 3408215) (lf 1006706695) (lf 1006706695)) (node (lf 12282388627) (lf 9371900858127027437632) (lf 12282388627) (lf 12282388627)) (node (lf 6510223433) (lf 1153059509825962102) (lf 6510223433) (lf 6510223433)) (node (lf 140203907735783) (lf 8707755023276515573828) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 95668115988618) (lf 112160655638556) (lf 95668115988618) (lf 95668115988618)) (node (lf 499763) (lf 1130534357481406472) (lf 499763) (lf 499763)) (node (lf 1843415) (lf 6051171644292049518604) (lf 1843415) (lf 1843415)) (lf 139104664330421)) (node (node (lf 221203) (lf 1572928) (lf 221203) (lf 221203)) (node (lf 17114325167) (lf 1130504671606538262) (lf 17114325167) (lf 17114325167)) (node (lf 17114587351) (lf 936831191234117654) (lf 17114587351) (lf 17114587351)) (lf 70927023743073)) (node (node (lf 3154485291) (lf 7379517371482252951582) (lf 3154485291) (lf 3154485291)) (node (lf 14027399365) (lf 1130531062167699512) (lf 14027399365) (lf 14027399365)) (node (lf 16577781959) (lf 1108015258624950304) (lf 16577781959) (lf 16577781959)) (lf 3260711))) (node (node (node (lf 11208417415) (lf 3309923) (lf 11208417415) (lf 11208417415)) (node (lf 134702322573461) (lf 9298239987019668127816) (lf 134702322573461) (lf 134702322573461)) (node (lf 1080987069898653896) (lf 1044909887320227848) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 70926084186217) (lf 8707800060372300988486) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 46732801187861) (lf 131951999451166) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466539) (lf 1130517865075179532) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 8707908114877520871436) (lf 1810635) (lf 1810635)) (lf 140204310421687)) (node (node (lf 18144022421519) (lf 131955757547606) (lf 18144022421519) (lf 18144022421519)) (node (lf 1613893) (lf 127553751547936) (lf 1613893) (lf 1613893)) (node (lf 876645) (lf 9003056025554968707094) (lf 876645) (lf 876645)) (lf 141303419248833)) (node (node (lf 11068532865973856010252) (lf 7822284272944942678060) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15772262603) (lf 1130537660042870852) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 9002839860469435924516) (lf 7449976939) (lf 7449976939)) (lf 3424565))) (node (node (node (lf 13624270987) (lf 3195253) (lf 13624270987) (lf 13624270987)) (node (lf 65424767508519) (lf 138553498501216) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295916741) (lf 9445480638052814864392) (lf 14295916741) (lf 14295916741)) (node (lf 16175177961) (lf 9445777915210640457808) (lf 16175177961) (lf 16175177961))) (node (node (lf 117110136283269) (lf 109962840309806) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389107757) (lf 891797947900542990) (lf 8389107757) (lf 8389107757)) (node (lf 8389402717) (lf 9445471634152094990350) (lf 8389402717) (lf 8389402717)) (lf 70926889558125)) (node (node (lf 3557138469) (lf 9297933718055750565916) (lf 3557138469) (lf 3557138469)) (node (lf 1630279) (lf 1130512369127571492) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 1153012772662198304) (lf 7852630117) (lf 7852630117)) (lf 3514795)) (node (node (lf 11142328850567594852390) (lf 112161863598126) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 114912724082885) (lf 1062963871671484496) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016824881924623227781164) (lf 9076734923155465437220) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3547567))))) (node (node (node (node (node (lf 1106053) (lf 3293509) (lf 1106053) (lf 1106053)) (node (lf 11745452175) (lf 8855256909476329340980) (lf 11745452175) (lf 11745452175)) (node (lf 121510062301381) (lf 1107999867945271376) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127639725) (lf 9076861023945032040484) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 24740957888517) (lf 3252619) (lf 24740957888517) (lf 24740957888517)) (node (lf 93696104730989123407855638) (lf 698134917183275016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832803989) (lf 9445561702846107680776) (lf 14832803989) (lf 14832803989)) (node (lf 17248952553) (lf 8781713156148537688168) (lf 17248952553) (lf 17248952553))) (node (node (lf 10256777031044682629126) (lf 138550143057966) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16980123837) (lf 1130531059349127182) (lf 16980123837) (lf 16980123837)) (node (lf 8389369933) (lf 8781587005880947834894) (lf 8389369933) (lf 8389369933)) (lf 114852565098911132447113276)) (node (node (lf 98967590576260) (lf 98966515908636) (lf 98967590576260) (lf 98967590576260)) (node (lf 126458200129735) (lf 1062939682415673380) (lf 126458200129735) (lf 126458200129735)) (node (lf 16443580645) (lf 1062950674377408544) (lf 16443580645) (lf 16443580645)) (lf 3326217))) (node (node (node (lf 9463472261) (lf 3359055) (lf 9463472261) (lf 9463472261)) (node (lf 131954281660588) (lf 117659958689846) (lf 131954281660588) (lf 131954281660588)) (node (lf 7449747471) (lf 1130537662727225452) (lf 7449747471) (lf 7449747471)) (node (lf 9298226494919463764140) (lf 8560181064089500958776) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 918828892453707908) (lf 3441023) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1515577) (lf 882790748243132424) (lf 1515577) (lf 1515577)) (node (lf 14967038151) (lf 9002947931467330224136) (lf 14967038151) (lf 14967038151)) (lf 64329148440629)) (node (node (lf 1237141) (lf 117659958689846) (lf 1237141) (lf 1237141)) (node (lf 4228243487) (lf 1044920335634071572) (lf 4228243487) (lf 4228243487)) (node (lf 8523620447) (lf 7674737328758622568468) (lf 8523620447) (lf 8523620447)) (lf 141304358887615)) (node (node (lf 3825524773) (lf 9371900838335818137628) (lf 3825524773) (lf 3825524773)) (node (lf 12101532526851584983048) (lf 1130537658029604902) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7449927719) (lf 1153030364848504864) (lf 7449927719) (lf 7449927719)) (lf 3473693))) (node (node (node (lf 4764852231) (lf 3391835) (lf 4764852231) (lf 4764852231)) (node (lf 64325255864371) (lf 131954281152576) (lf 64325255864371) (lf 64325255864371)) (node (lf 62128917192781) (lf 8707502788712033533960) (lf 62128917192781) (lf 62128917192781)) (node (lf 9372026984762366017710) (lf 8781587035567761784900) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 82814444134824463330082835) (lf 138548935098396) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 417835) (lf 1153059502443986952) (lf 417835) (lf 417835)) (node (lf 1843401) (lf 7305649320498383061004) (lf 1843401) (lf 1843401)) (lf 9298262528114529304756)) (node (node (lf 1286173) (lf 1638472) (lf 1286173) (lf 1286173)) (node (lf 11806208975238779568160) (lf 1130533258909286422) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 12987084341976450695248) (lf 7305649325995941199894) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 70926889394241)) (node (node (lf 11745452171) (lf 109961766567966) (lf 11745452171) (lf 11745452171)) (node (lf 128106595131529) (lf 1130537659237564472) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047258185) (lf 6789149506826970382372) (lf 7047258185) (lf 7047258185)) (lf 3440941))) (node (node (node (lf 4899020805) (lf 3309929) (lf 4899020805) (lf 4899020805)) (node (lf 103915996881045) (lf 9298113888429124780108) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309199059) (lf 6125057697579801018376) (lf 16309199059) (lf 16309199059)) (node (lf 132507192107241) (lf 8707908146763358076998) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12147925139) (lf 98967589650476) (lf 12147925139) (lf 12147925139)) (node (lf 2056347) (lf 1071941932861472780) (lf 2056347) (lf 2056347)) (node (lf 2056415) (lf 738668406630514702) (lf 2056415) (lf 2056415)) (lf 1144050111280365750)) (node (node (lf 999886538786652302) (lf 138554572243056) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11953940561512800755716) (lf 134150821412896) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1892581) (lf 891802890870751264) (lf 1892581) (lf 1892581)) (lf 1157564758318907584)) (node (node (lf 12684992677) (lf 7822338316140471222316) (lf 12684992677) (lf 12684992677)) (node (lf 59928551710789) (lf 1130531063107223622) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 8560172045895129923620) (lf 16040943787) (lf 16040943787)) (lf 3359035)))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 1204359) (lf 1204359)) (node (lf 16040452263) (lf 109963242962996) (lf 16040452263) (lf 16040452263)) (node (lf 130306960629957) (lf 1062977065811017832) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823917) (lf 9445561719338782097446) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9887797121271134789636) (lf 3187075) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 101717107859607) (lf 698139315229851656) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470204565) (lf 8707745983091911983112) (lf 134704470204565) (lf 134704470204565)) (node (lf 1990771) (lf 9076870070726705397868) (lf 1990771) (lf 1990771))) (node (node (lf 14429642899) (lf 109963242962996) (lf 14429642899) (lf 14429642899)) (node (lf 12684992669) (lf 1071934784895041550) (lf 12684992669) (lf 12684992669)) (node (lf 15101305037) (lf 9076861011850404134926) (lf 15101305037) (lf 15101305037)) (lf 9445872513900345131196)) (node (node (lf 1026919682631049348) (lf 100066027552796) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 126458200121478) (lf 1153059504323035172) (lf 126458200121478) (lf 126458200121478)) (node (lf 15906676933) (lf 891820483057057824) (lf 15906676933) (lf 15906676933)) (lf 3260685))) (node (node (node (lf 10000375941) (lf 3244369) (lf 10000375941) (lf 10000375941)) (node (lf 16107700396) (lf 8855337980866691924032) (lf 16107700396) (lf 16107700396)) (node (lf 12322848423588385046542) (lf 1130537662861443182) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 69826572574767) (lf 9076843020541638803512) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3154370575) (lf 86871887822876) (lf 3154370575) (lf 3154370575)) (node (lf 4362543157) (lf 936833943771676680) (lf 4362543157) (lf 4362543157)) (node (lf 135804116164759) (lf 9003056017858387312648) (lf 135804116164759) (lf 135804116164759)) (lf 13724904574675183108148)) (node (node (lf 12416360585) (lf 138550679928886) (lf 12416360585) (lf 12416360585)) (node (lf 12953575599) (lf 1071941933398343700) (lf 12953575599) (lf 12953575599)) (node (lf 6376054815) (lf 9445624759837960749076) (lf 6376054815) (lf 6376054815)) (lf 9445881521099733975230)) (node (node (lf 7046897703) (lf 138548935098396) (lf 7046897703) (lf 7046897703)) (node (lf 110514274869385) (lf 882806692436803640) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 1098992666072973344) (lf 16040927463) (lf 16040927463)) (lf 3408159))) (node (node (node (lf 9597689991) (lf 3375457) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864341) (lf 8855355999663247949896) (lf 64325255864341) (lf 64325255864341)) (node (lf 132506252353741) (lf 8707538817509052563464) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144045712696983726) (lf 9003056050843736145988) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12013723795) (lf 98966650126366) (lf 12013723795) (lf 12013723795)) (node (lf 1548459) (lf 1130494775330652172) (lf 1548459) (lf 1548459)) (node (lf 1007709) (lf 8707754992490189996044) (lf 1007709) (lf 1007709)) (lf 69826975162455)) (node (node (lf 85837127663780156267462668) (lf 1671244) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11806492703664705568800) (lf 90170355646496) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 12987084341976450596896) (lf 7674728322658879438870) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 141304359002305)) (node (node (lf 24741897609229) (lf 138549069316126) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012041) (lf 1130512371275055172) (lf 15638012041) (lf 15638012041)) (node (lf 132506789388489) (lf 8707610890496253411364) (lf 132506789388489) (lf 132506789388489)) (lf 3359023))) (node (node (node (lf 109960357789828) (lf 3162479) (lf 109960357789828) (lf 109960357789828)) (node (lf 9002857885867424759972) (lf 9372081008709192351820) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1089988771796639890) (lf 8707601867903835865096) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 132507192074449) (lf 9076861042636729712710) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12147990677) (lf 116559775957036) (lf 12147990677) (lf 12147990677)) (node (lf 4362575917) (lf 738675560569667598) (lf 4362575917) (lf 4362575917)) (node (lf 1728667) (lf 6789140487533087719438) (lf 1728667) (lf 1728667)) (lf 1024123)) (node (node (lf 35736342749213) (lf 139654889193596) (lf 35736342749213) (lf 35736342749213)) (node (lf 125908377247941) (lf 140754333728800) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990887) (lf 1098968476816801824) (lf 1990887) (lf 1990887)) (lf 3195139)) (node (node (lf 15906218125) (lf 138550008840236) (lf 15906218125) (lf 15906218125)) (node (lf 59928820162573) (lf 1130534361642156102) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930605) (lf 9002902910864219226148) (lf 68727060930605) (lf 68727060930605)) (lf 3522875)))) (node (node (node (node (lf 872488965) (lf 3375433) (lf 872488965) (lf 872488965)) (node (lf 131403384971407) (lf 139650057355316) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707800064226900869260) (lf 1099005862830047336) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590605) (lf 8707908129171172032550) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95118293049477) (lf 3416479) (lf 95118293049477) (lf 95118293049477)) (node (lf 135801968418967) (lf 85221278220296) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426781003799) (lf 8560181037701221892104) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443662547) (lf 9445831974898843418734) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282159239) (lf 131953475846196) (lf 12282159239) (lf 12282159239)) (node (lf 1564735) (lf 1153059502846640142) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 882786895388737556) (lf 16980353237) (lf 16980353237)) (lf 2089087)) (node (node (lf 10847144912193109417990) (lf 9298023790048298139676) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 40136939708425) (lf 1130512369261789222) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 1098986069003108384) (lf 15369543845) (lf 15369543845)) (lf 3227925))) (node (node (node (lf 13221666949) (lf 3424597) (lf 13221666949) (lf 13221666949)) (node (lf 12282405043) (lf 9371864829330008408128) (lf 12282405043) (lf 12282405043)) (node (lf 5436448841) (lf 1108019656671526939) (lf 5436448841) (lf 5436448841)) (node (lf 8523735087) (lf 9445840952411284226104) (lf 8523735087) (lf 8523735087))) (node (node (lf 783713206178758790) (lf 100066027552796) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12953526453) (lf 1062934733338279944) (lf 12953526453) (lf 12953526453)) (node (lf 15101255893) (lf 9076861008551869251592) (lf 15101255893) (lf 15101255893)) (lf 134706483601589)) (node (node (lf 101165137297544) (lf 116561118134336) (lf 101165137297544) (lf 101165137297544)) (node (lf 12819292319) (lf 1153059503249293332) (lf 12819292319) (lf 12819292319)) (node (lf 15101321431) (lf 9003056024455457079316) (lf 15101321431) (lf 15101321431)) (lf 70927023841393)) (node (node (lf 7046733833) (lf 95668115193886) (lf 7046733833) (lf 7046733833)) (node (lf 15638012103) (lf 936849887965347896) (lf 15638012103) (lf 15638012103)) (node (lf 16577847527) (lf 1099005860212703264) (lf 16577847527) (lf 16577847527)) (lf 3277089))) (node (node (node (lf 10134610055) (lf 3539297) (lf 10134610055) (lf 10134610055)) (node (lf 101716973740197) (lf 8855401035659521736776) (lf 101716973740197) (lf 101716973740197)) (node (lf 131955422757064) (lf 882780298318970888) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856946257) (lf 9076861041537218084932) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1220629) (lf 112160789856286) (lf 1220629) (lf 1220629)) (node (lf 1564843) (lf 1130511268005314572) (lf 1564843) (lf 1564843)) (node (lf 104576584825608356753915930) (lf 8781587004781436207116) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 13798700558169410289718)) (node (node (lf 990895282651873420) (lf 1736788) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17248559293) (lf 108862053597216) (lf 17248559293) (lf 17248559293)) (node (lf 17248821469) (lf 8560181045397803286550) (lf 17248821469) (lf 17248821469)) (lf 141304224686305)) (node (node (lf 11068532857727317475340) (lf 7084369473998944649260) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7181279307) (lf 1062957274601717828) (lf 7181279307) (lf 7181279307)) (node (lf 128108541542600) (lf 7674674287159932289060) (lf 128108541542600) (lf 128108541542600)) (lf 3522863))) (node (node (node (lf 11476770955) (lf 3457393) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424645268) (lf 139652204838996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308438262509879364) (lf 8560036922513145774088) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16175194321) (lf 8707908152260916215888) (lf 16175194321) (lf 16175194321))) (node (node (lf 14295670933) (lf 139649520484396) (lf 14295670933) (lf 14295670933)) (node (lf 4094074909) (lf 1130504671069667342) (lf 4094074909) (lf 4094074909)) (node (lf 1810525) (lf 8560027918612425900046) (lf 1810525) (lf 1810525)) (lf 2056435)) (node (node (lf 1297089471455674396) (lf 6715389547731715719196) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 1026932878649892996) (lf 1130504672546062372) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7315726437) (lf 936839987327189024) (lf 7315726437) (lf 7315726437)) (lf 3326211)) (node (node (lf 1433647) (lf 9371765740242601426990) (lf 1433647) (lf 1433647)) (node (lf 100344827885064449117683724) (lf 1153059506604736582) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 110016824881924623630630988) (lf 8707800041680603316260) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3473729)))) (node (node (node (node (lf 1409392645) (lf 3440973) (lf 1409392645) (lf 1409392645)) (node (lf 16174669997) (lf 105565330604086) (lf 16174669997) (lf 16174669997)) (node (lf 5436432455) (lf 1153059508886437992) (lf 5436432455) (lf 5436432455)) (node (lf 9298240007368016167116) (lf 9076861025044543668262) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 774704907278172292) (lf 3539325) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9076653869361651925142) (lf 747682759421771784) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248672278) (lf 9445624753240890982408) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16309182643)) (node (node (lf 118208171532423) (lf 105565330604086) (lf 118208171532423) (lf 118208171532423)) (node (lf 8523358271) (lf 1130504671472320532) (lf 8523358271) (lf 8523358271)) (node (lf 16980353181) (lf 6789140490831622602772) (lf 16980353181) (lf 16980353181)) (lf 115457138711704186097745982)) (node (node (lf 126456052433063) (lf 9298077833243826683932) (lf 126456052433063) (lf 126456052433063)) (node (lf 57729796874309) (lf 1130531060959739942) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 1044943972181000224) (lf 7047274567) (lf 7047274567)) (lf 3326231))) (node (node (node (lf 1543577607) (lf 3424599) (lf 1543577607) (lf 1543577607)) (node (lf 16308953267) (lf 117660629778496) (lf 16308953267) (lf 16308953267)) (node (lf 7583965257) (lf 6051171642093026263048) (lf 7583965257) (lf 7583965257)) (node (lf 140203907735727) (lf 9076689904751377694788) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 95668115988614) (lf 116558702215196) (lf 95668115988614) (lf 95668115988614)) (node (lf 499755) (lf 1098963530357309448) (lf 499755) (lf 499755)) (node (lf 1761481) (lf 882782497342226444) (lf 1761481) (lf 1761481)) (lf 1135041812513980628)) (node (node (lf 1286299) (lf 138551351017536) (lf 1286299) (lf 1286299)) (node (lf 17114325151) (lf 1130511268676403222) (lf 17114325151) (lf 17114325151)) (node (lf 14967038111) (lf 1044917583901622294) (lf 14967038111) (lf 14967038111)) (lf 70927023743041)) (node (node (lf 7181017131) (lf 100066161770526) (lf 7181017131) (lf 7181017131)) (node (lf 128107132035269) (lf 1062950677531951160) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 1108016358136594464) (lf 16577781927) (lf 16577781927)) (lf 3309863))) (node (node (node (lf 13355901063) (lf 3342691) (lf 13355901063) (lf 13355901063)) (node (lf 103916265447589) (lf 9372026963314640552008) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728595) (lf 1062924286098145288) (lf 1728595) (lf 1728595)) (node (lf 62129722695761) (lf 8781587036667273412678) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10182981059645553156114) (lf 1294366) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1466523) (lf 1044920335097200652) (lf 1466523) (lf 1466523)) (node (lf 2056413) (lf 9003056020057410568204) (lf 2056413) (lf 2056413)) (lf 140204310323415)) (node (node (lf 86441664369572614550798358) (lf 1753174) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 46734412161093) (lf 138004279394336) (lf 46734412161093) (lf 46734412161093)) (node (lf 942181) (lf 9076861016248450646038) (lf 942181) (lf 942181)) (lf 1157564759124345056)) (node (node (lf 11611234469) (lf 105564659515436) (lf 11611234469) (lf 11611234469)) (node (lf 13758980235) (lf 1130538759554515012) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 9076626836764408348708) (lf 16040960235) (lf 16040960235)) (lf 3473717))) (node (node (node (lf 7453250302387237781643) (lf 3277173) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424767508503) (lf 139653010145376) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443416787) (lf 7305739390291907379208) (lf 16443416787) (lf 16443416787)) (node (lf 141303419347153) (lf 9076861048134287851600) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 7822230220957683957892) (lf 112161863598126) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8389107741) (lf 1130512367651176462) (lf 8389107741) (lf 8389107741)) (node (lf 6510321693) (lf 8560036925811680657422) (lf 6510321693) (lf 6510321693)) (lf 114852675792889672658419804)) (node (node (lf 6778363941) (lf 95667980976156) (lf 6778363941) (lf 6778363941)) (node (lf 5839069255) (lf 936838892849070116) (lf 5839069255) (lf 5839069255)) (node (lf 7315693637) (lf 882806686598234144) (lf 7315693637) (lf 7315693637)) (lf 3547567)) (node (node (lf 11142328842320922066958) (lf 116559910174766) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 130306155323595) (lf 1130533262801600592) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091627) (lf 9445669804630327558180) (lf 139104396091627) (lf 139104396091627)) (lf 3178821))))))
set_option maxRecDepth 524288 in
private def p28049 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xedc1c54ffb8d1e1a446fd85870d893fb67f68ff9841a3fde6fc842b19e93fc601b8ff09feb16d479d4071820a00140ad8071015a030467a4ff3802a007400c8d231bca122c2c48ff187860de27f7c5dd1bf13fb61078f329fd71ba47f4c33f0a8205a27f3c6910dad3f96003859309120de20f0c1ed03c20ba27f1cefd10193f8637486eb0b6e0fea7efc4e508253f762b886469fb710ac6fc4fd98c4215c435f4fd78e160ba27eac6e70c8215ca7e9c9650c5a25b2789c0611e253f460258395093220467e6881102113f3e2c984891efd20463ce88109f9b16a424c8380854716f402a838c85430a8416a82a29f97009c7d74fc98b0e175a7e3c6bf047618a23c9c8870f253f16255838c8f3b21c43ce427780b60e2a139c277059a09ca77dc0611df53f0e25483868dab159436a885b112222121dfc3bf0b1217427e0c4df09b20ce43974fbf9f7e3f046b581b31b093f060db81b91ac93efe62e8c55036a3142364c031030d1b0e18e85291ec918a6364856b0d85189631485690c493ef644d87c990f21f223e6c7fd0f993eee2cb818e912b080444a88970fa13ee603a809e9f6f1a543604fb5829226aa7d9c33505353af610086f11d793ec603a80ba9f5f01d40514fad8dea1bcc3b14fab85d23ea634e82408ddb1a5436246e98dd215bc3764fa78176070c03a81f49f4b22b43f7c2c90ffa1fba143c2871f47229c3f1c88d0fc53e862db87230dcd3e7e1f084f482af04fc0ab4f9d828a04fc0504f9b88ce1a827ccc86310fb224443e4f9780ea02e27cac1c300253e4e03c83e09f2305244604f8f8b7619227c6c04d070121fe438887e9f1708dc1744f898b7615ca252c0d1094a11ba7c3c2d109e93e162dd805303413e0e1d2839915593e0623b8899106f223441b48758dde21d27bfc3c51efb00b41bc4f7b8ae61bdc34d84f49ef316bc2e944c189821da27bbc31b06913dd627e86fe9ee7223c4054f7189c213cc20a47018dde1c0237fc6ef0dfd3dbe37782f90e013dae37b8f6a9edb15ec1cf83669ed71a5c27a4f698d7a1c427b3c1150a7e05b2053c541067e1cc2052c0a50012029a3dcc3370f713d967ac854a9ec71bd429e86e30e5d3d8609d8327015e0582792c31b1e493d7e35c86b30ae53d7617e85f50e093d6e2a68f59869a3d5e42988550ff105a60a081688e271bd419985390eaa1cbc2db83070a221c4c7aac5df1e990fee29c8f5487ef0fdc26683fa9eab1bd43aa8f5386661cc27a8c49f0ef21ec27a7c51b0e253d3637987110e261a542c685729e9700ac7a4c59504ca06327a3c03706e93d162f283e09e13017c7844f438a9a1c7c7a0ceaf109d3c262598f089e7f0cf43994f3d8b120dca79dc28f03453ce619c872c9e6f1a241d985d89e6b16d40d14f338b6a0682798c2991e3d3cbe23e848309e93cb611f82e89e57145420c4f298b660e32793c23705393c96179834c8e671bd439948818072004a437c88f10dd1dd63ba8880961b2c4458684f49e47165c01c83769e431a241164f1f8d2a1baa78ec4ab07620e2278dc3b31e3316cc1c54f0d89560ec41c6407f828a01fa363c20b040a0ba212dc25b0b2a1a6436347ad9e1a1eb2760c77b0f6520a676088289e2f177c3224f158dea06942dd85bf0e653c4e2e0838a9e2316fc0d147a98a261ea2787c30f02a93c36451884e9e1703a407a801282ab14640aa4f098b7a0e3a420c8410a993c1e2e0838e9de704fc779478d910e1e32778c13f1de1209e45188268f3321c43cc486b910e21aa782c6950d7d3c0e28784149e0314441868eff8de61c4a77ec89110013bee2e081a29df321ac44388029def213c41dc8a310751f663ec883a9deb1e8c428477b8ef620a23e2c8970f89210675c8850907f215442047798ef220fa439c13f10e53bce28e8ef1860a055a751c51d1d453bbe3ee888d0f493aa62b28ea90ffd21ce28f88728e5b1bd43964eed900222444314eeb8282051405c48738626055a332c8730cc91f6645187d89dd316c42e845db8ace1b9a2ecc5d90ace176a773c56f0ae21912772c5670ad21912771c77d113922862db86e690e72284451887290ef1dec43b4ecd85f63b32770ceaf11253b7e37885310c5a1c6a76ec6f30622187438a48598dde216276dc1ab1ae13b66027806f001202e276bcec506953b563fa87a3912e1e8a769cec5069105ae05a816a8fb7225c3ed4ed188c2127a04dc09b030207d2767c5ef03b13b3628585ef0e093b2e11b8ec983820c241744ec78272142c0a54ec59d721fd2761c30b01de0d3a42cc50b0e051ee60a0811302d119362c983788c97223c3dc40bf8c9615b432640bd817a003405f47fb915a0d243bfc77f0ff51f5e3bf87d68edb1db442c85649d7b3af438f4ec190f222a275fc2011d7b22a43e9c8790fa5283e51182a9141d1f3e45187ce819303240094ebb828205aa43ac6650e0a21d475cc89711293ade02780b89d6b1fcc759c8a30f593ac645587b590aa1ed2757c8a311413ab626684309d5715944308ea9911e2162753c34d1d4b228445187f29d4704fc04e87a9861e055a3bec77d0f513a864798089129d3a7e22085250a99055609f80f102a90d462b8856d028205a408a81130dd50d3e09f815485770d4415d834e9d3b04e427f82f102ea052a74dc3dd08251546220843914d1153e2a884cb0a9d) (q (ReplayFast.packedGroup 6 0x1266a48dcb1bae09ec0248071015a0a8c150892c9d9716e41c542a3877212a41514dff866a3b2a6fac20f1f09289e0298a268f831fc43e040719bea01c26fec3df083137d609880ac9bcb0a2c174479f8d221264140879e9ad316dc7f84071815a04d40384d2380fa02ea635cf9505d120462938f4280e3375c0388de910220e441ca8de518d602b467ac02d1117014c037479f82121b5c445879e98d706bc6e54811815a20440958d4896ff0a6478848119bae348c6f480ad018620446fe8c6b1b96014c5bf4c6b835e01c25bfcde90b7e37fc0d040ad80e231ac0dc8dd7015a010c6fa8de8815b31ac03881b91bae06c46e580ad00c22e046a485c10342083467a8efb051a2dfc8128d68815b01c46358de90362372c0dc8dd71fee02b2808c2911bf716fc0cf40ad815a3522405c1a303420a2c36340ad98d601c40dc8dd7202237a440580ad1bf637f2056c07118d606c46e5805919ea0e7424c80ac9bf701c463581b11b9606e46fd8dd6901731ac00c80711bd20e740d88dcb0372375c5138dfd1f9a202c447878100d13f0e2de8fc2a07712ac6fb503990a220d644b8834a06f3b541a350359ed613d4819c0d108dd407e1068fb0a03301847834fdd9fba1b92805c5c107193fe62f1901e9fef0a3c02e8f3b033a16ec7fc4dfb852216fc0d1819f00b237ea7f8c7230dc937fe1068dfb841e3fda6fcc05f071937de02f83889beb010401f8dcb1a922e061478efa944f16fc80542618dfa2a02038ca271bea09842d9807107223f242ec85d71bf615d42c286710d0e37dc6fc8dff0b4e17747e18dfd0d221c645c086d49fb71f042b287f110bd3f1602f8fc48903120427a44b380be12cc1c64b8189260e1a513cdf504c216cc0388391144e372a516c5b300aa0e2a513c06107152846196829e90d319c42ea4801912221a2260c58108ea1aba130cde9098201c41308de5072e04d46354791911e1e42130cdf500e20e442ec86711bf219f46fb85dd0b4a1a1c6ff8b810b12175c2b785b1203237f46fd871904c215f41bf86d4898337a47f88dd700e20e446fa8b81100231ac2ec86870ce219f46ff8df7144e16c42eb8fc91bf61bf40988d2304e613041278a111fb62852513c12b1bfe37e46fe87191bae372c13e8b811a920a8424c8a2d144e14f439547e78b121f9a400cde91fe22002818c7511fe714e42ad4003800604127f8cdf50b6a375c03883910bae3f242c48dfb1bca0e5c63581311a4609cc511c24f12311f9e2458ff0820f228c3f382c880e337d4038810700be35240308a231b953f6e28b870c944716cc1db85d90d0e19c46ff8df91f8637f4140871914463ce453148019b9606b46eb476f8b661b62083c0711bea041c09a8df50ede01c23cdc56d0ba51e1634a86e48edf041c0968de90ede372c63581070076018c7f980690266348c7f98d490b5a1e0c3c387850f0222443f8884d111e200440a87bf0f363f341c08dfd092616c47ed82791e3e1bac6fd856b0bae0f0c8138de49fb7030c2d68197020a07dc0ad80bc898316242c384c11bc91dbe083803b00ba016467a8d4918d61dbc6f440ad8032030c05680688edf16d47f981331a46030c03480ad092612646fe842b052237e437586e9033e15ac31f85d2820f3f6c0358946815b1e04447879b0f0622443b78107015a0012816c5710c91204624c827f10213f6e6f48dd718d606b46e5805919ea16d47ed805919ea16d40cc842b20593f6e0cf820f1fb5409e2c0880f88ea0da2038cdf500e2409c63547938f26203a817c51902a540b66fc86710ba640ae2b48648a05316c42e95027879e251a812c1652047057446f5021804e01ba80dc5b51fdb0f1c7f65015911e1e6a809c20705d140362ee85f8a00b177475450038d3a0ba27e2c5b3076e3f12403c20d1e651b662c4900c898311d46fd40719bea01c42ba84c10b663fec2e98de50cfa15fc6fb44c1900e400c6e58de9203640142b785af035a375c80d867d0bb237f402085750abe0f0c6f285811bf6130480a8df91bfa37fc38c86d92025407e10381e3203b01ec0e544c186b2130280dc575170237dc2be857f1bf6379480b856f20330f0c24485d90d8a3cf435f8687061a3d3a80bc3c30bad201e2ba85b1100e175c6fb857f07863792801c5750b6a175c1e18de50afe40146fb468f8d320ba2038cdf500e2161434785b32005222e3f8888a8d1f01c44038de9200a16d46e581ad0d1e375a80ac2812025216e448885b0ac922263188a828db316a47e6849910261b64426888889831c2426086be900f16142d890028eeb1dd44034883911e220a807c7190c713fee2d983ad1fdb16242eb40719ffa37a47f68dd700e216c434742618d2237ec5c083c3091217647fd86bf1e7a1a1c1308f4e9fdf1c64531468f9bfa010c7f980690f0e1fc440a8fee80e337dc7f9900f1b9616b402180690f061e1c3c2878111221fc4426888f10b61dbc40a87bf0f360e0424980710d1e1bac6fe8fef9f9a404a347c56b0d1e174c2b286711fdd01c613c819703ee01c4809c12d1a9101c603880c3202304cc691500f808616d479d81a31a920a446fe8fcd1016223c3c080431fe601a27f6cde9035a372c2da8fed034140361d685d0a0170a440d150098bbe1922803c5b5200b1614801c67d0ba5400633885d89fff1e8c3d74ffd8b66) (ReplayFast.packedGroup 6 0x3d7609a81af1c653cc632885ca912f225c0278c2b18523d74703802b1e623a240d78e1f00e208342b3819d0316063411b81e703be0ba419b80bc9e630f3c7984f5d836a069c74488071c3d3cc6027806f0056381c7988e89100e387c0d388969e6306d444bc1351c65223601683c700dd221e077830b0a3a0d3a20ec55908b5105e20b84dd083921c63918896890f08644384481890e1202082c0c30209022e0458053110e22347838cf2911b022c029804910f22232776c57b197a26ea767c5bf1e613b361748def83ca178c03b4ded846e09b26f5c5bf0341379e11f8f9a9bc707242b94ddf81aa004a6eec8630b95123e247837a80ef01dc0e54dd587ca1faa65eceed0b95221e024808b00a621e465e8886914716dc4514dc98b5e161433385d29ad314744c34cc787d63db23dbc6711ef1022e04583cf198e1eda6a3c33905d1331e65e8049198e10946f581af026a37526a2c3590cea08b2692c359045d3486288870c8f7f1dcc3df81969a3f15dc32f85ca99e316e41c74cef867e339e2a08eba99c7143c2094cc7884a372265ec3b9011526ee0108ecc922b13942ad41778b62175a045c1771992022c013888b19da0124679813519de06bc67b9001111905de66481770116009c09581350092222c2128d471ace37546e4815d04f6235448a8920930f0c141a749298662059248ac33702c9244e11c80d482ef01240bb8cc91faa379c09a8131125209cc21e84251bc634846ea8def049e11d448984c3122924a62c3904682ef01240bb89291eba33cc446895d8b122122494c0551e52402c3dbccf719da04d40d78cee8f3f24ac081895c82ef04c4664808b004e04ac02481351f9e05dc2c48379098637b4824901b02ba011481f816502ce150419b86e90f6e375468f8ddf1b8e377406185a90f3d05de7e7812b0092332409a82731ed234946b4815d02ee059c0b283370a82411402486e90f6f10f4212892904fe37c20bbcfdd073234846f7824f1375022e0958049130e04c40bb808b197a33c46718ce707da05244a188bb0ed714740a9408b809233240458425198d022e024812b130e04c466487b720920114039802107da109469090430186022c3b587888f6f10946f1417782ee3b3c8208fd482ef33246a284251bc6331c6b3904300420fb4039815d01161e3c3db843d02ed35166a383931a893f8e7f18380a09713ac20a5049884a351a417c82f1005411e4248886a08b14ec0b35043998e359c0a48d20930f261c4a34fed90c2172a67dc48f0c99332602a8388930f00b4664858906f23fb465e8131026a3f3c6718ff704e6339c6778cfb0292093c4c3504180aa3ca27f6ccc9009240bc02a8fed0b5e221a81fc43d11b5221e2128886a07b15040b6502f805a01ba664c12b009240bc02a80531eba33246b4502f809240bc67b8f5d026a402c67781af19d940be0958049071235a466488791fba0e644434fdd884a37aa6a5c3df00fd2df65bd8b7d09e934966a583991a8d332609a8f6902623f741cc80471a9633246e68d2504f6030c0ae8073003e0414002c79d000940964df82ab13753f766f58f69035e37227eaccf3072633c26f3cde71bd60e7c6f14f699bb20e646ea4f5d99ee0e646794ecf99ee0e7c6784ecd87da3db26f6c4251acd379e1cc83931bcd35a66b583991acd33e634385d8844f19d411348a39dce1b9244bcee71ad1224629d8eba82f301cc0a4801f011605e43db878e911f144c0a9488d884a108c67c4887884e37b243cc20f10e316ec0d0485f8f32001242ec4ff0a9521562db8fd48d8705cc36148538b6e3f72426c2fd1d9d212e02c806e909316bc43448478dde3d72422c6f31ed11c4e38983fa829704e40a5416182760582383c6ef0e0d053609c814c829f04e40a741638276058a0afc13b02bd05ae19d816a8e431bc4390471d8de21c7238dc6f10e351ff63778ecc8e071bbc38147058dde1c1238fc6f10e3d1eae3fe87aa90572154429482390aa20aa3f8c85510451dde3f887768f0f1fc43c34463909a118a3b9c84d0ee5204e4268812904321e441047dd911a1f723f4c8970fd11dc644b8770818f225c063481d912e20723f5c8a30fd51f8645187e08f6f21c43db482f910e20ba3c5c8910f151dae447876a8acb217c2b2483190ba159226bc84b09ad1fb642484d68fd7211426b47e9908e135a231c83108c50b263f582c88f2b1fb416447718fd20b22063c795018d00163b880048ed71dac00247738ee600123bbc77700093f66384858d1fb13fde09f902e9feb16e41c34f9b8dee3e6a7b3c1411ecd3d3e3798f4e9ec314cc7b04f538dea3d4a78ec05f1e393c3602f8f0c8f5304fc3d440d582860352350c6f70d411cae37a872a8e5f1bd439747318dea1cc20a8c13f02a1054e09f815282b304fc0ac45e98df217a2388c6f30e211c3e379870e8e1b1bcc38641678282059a0b6c14102d905960a081648e2b1bcc38a485985fe21625bfc05d16fd12ce2de84b29fe301747fa480780b2201a7b1c3391ec5029e37a80a69dbb146c76e4f8588160dda7a1c2dd05ae0a72788c149118937a600480ad841a02ea024c0ad025601226a4c10b002501c6029820d0341012603880ad0092014c6a4804b1e2237a2038c0ad0092014c0388f118b82372e1dc838a8093372c0244dd78ca6172a6e5c1350159))) (q (q (ReplayFast.packedGroup 6 0x42b60de81d88e0f17d42838706a1570c4c77f50a98a0e211a853c31302a91f1e3ee87c6a14b0f541fc50a3906e11ea3b9c1991f65183e3b988308c07183c3018572a1430c7c38e50838a62420a84fc2f90d521c0a842c31121094276299832b21050d261578348a13718bc38f509989ca10621f2c7eb106e0f9423b50978b1e0de284aced30e05424e7628704a12318b4332508f8a221c421f9c3d507e5423628987a9069e00bc04880e500251ec63f187b0a10b1444842508b8b76067a844c5b71e99421e757871e88d311a406a48398f5620e2842c75720e1420e316871ea1030a0c0ae81faa0ff14cc0578162a0fb0c0c3a7907b90e6147c0f78efea0f303bc138428583260a1283bc3d5086141d607b8270a0e718bc332502b8ad640aa3f2c7d30fc941c63098efea0df227441585468ccb199438f506d9d8210c2835c53b0f7141a611981930f2a419e3e981fc9f4b1bc436882331f4941962de8386a0c714c41ea8828a0c33dac362505f8c6e1c7a53cc6d114f120a638f882908614176040814ea05b3f842db902c9f4b3e94390505b88fe13d282cc53106fe1b44230849aa0af144c4c350558da21c72829c233020d414617a85010112413e06e814e8faf1f5c416504d90421e9a41fc83f1155412644d882107f140ae2b8861ea03700d40c34ffd82021b2c14f4ff18b160622778c5131de13e1628981569ebb0cb415a835a9e77162c79bc02b0315032602b80c89e43032c12047d18ee21f441004e898a721cba3f6c05b1d9519be33785d48ef71dec3f6448780b2121a737c5710d89387e08387c303b132de2b7902c83e300c40c540058fe60d32001c0031d1207c470f8005036232da703c5971cdd000e0f88e1f000a32dc00181a91c0d000e001858b0f6d343e01a8d0e8d331a641204f1b8b2e00e480d4e9180ba3cea747c0350b2a09ac0c64e3380660dd2615c59700720dea614c0791e8907c600185bb000a32dc6158c29041e06840cf800d000e07c43388e89037206dc7198e07051a0a2c1d982e903be179e2f381ca83e3000c10785bb2056000c10785bb0342001c0cf8005196e30ac6148e8f1d1206e40db8e331c0e0a3414581f09d1f3de40014e7f8ae215a43624e6f80720de2253c4a7094213d272bc48b1e8d36f62cb83bd1b7933ee01b8cfa9b7b00cc7c24d5f87f234e641087ec9a1f162c670c2630319160e2c18366901f1a242ec478187ba17a22e7c5b30ba90efe11b829e8037162480b40039d1e000c00d8e89000e3ff473780ad084639fa056c689007b0f242ec401b802a001c0048005196e06c40db8e1f1c0e00e401a8e571a72006c737842b015a343a00dc57b000a32dc1d181b71c0e06e471981b11c3e30ac61485cf0b82343c405803d03ce097c03481890f06165477e880f1d21000e7478005196e30ac614800319c2006c1df8e070f023a240d881b9073a387c7198d5f1cdd1e061c88005196e17643c086891cde0e6c73f43bf800a32dc1c881b703523a2470f85b5077e39bc0308f188f03001465b8ffb1e6e395c1d08e7e877f001465b839b072e39fc72b8689077d0eb61d9880b0ace06340c5825703be1b1c174828d0339006e0028cb7002e30ac614801b1cde1e04687803d00d21e0c3c583ad1d1206c40dc81b71c3e38cc7038d5f80c2170440583b383ce097c0c343ad800a32dc03983ad1c0e06a470f8061084e3c6a1d6c5b3000a32dc00b858b0316073404683e3075a395c1f68e7f076640021d6c3ad06ed1e060028cb70b9e3a244038e1f0352381c2c583b78b660edc2eb45cf80b6001465b81b11c3e0834108c5c10341006e0028cb7185630a42118e7f0856343c00d8e89036206e40db8e1f1c66381c02c820d033a0684145828d0ace07c60c6818b04be07b60ef82e88037001465b8c2b1852201c70f81a9035a381c719858b031a062c0f381df04ae0ba410883531e41000e7478005196e30ac61481f11c0e06dc0d481b31d12387c71988070b6a343c00181ed1eba202a001c005196e07c470381a91c3e06dc74488071a1e06cc7198ff11abe006c74780031b7a0574824820b02ca001465b81b71d12162472b81b31c6606a470f88cb02fa233c15b82b3045e3bec2e78e6f072e2352001c005196e201c687803d1fe2357c2da8e8f1b7a057482481f7209a068c13c80030f0201a41c885d6a093201c8248f32a09b3a3c40390499a1e3d760308f5c83e3001465b904d1c6607c470f81b1209141360028cb70372412674481e90f2107c66158c2903e207a40c586c90ace15a412b880b0d8e00340cf81cb051a0ba20f8c25f03e1411e2ca818ca08708dc19a829ea083159c1c5503f8ace062a80ac10f01a91e462c5818a800701143c89015000602c278dcf1b1cfd07c60f88186a037068c0d0818d1bfe062a749c5970319225e0ae88d6800b3a4c70f8df51d1e225c68780051eb9400634485d49fbb00b41e0806e8213165c0c540059d26387c029800519c2009c1dc806e800b3a4c70f8efb04f2014c0988d39112e343c039801f1fba0ed480584930236357c02280c3000a04227eec8971a1e39fc7498e1f1bea109c7474fd583d2062a749c8971a1e3a4c1dc83cb1cde109473f4f698056061a7aec42b1cdd3a4e0c888971a1e3d747448cf91d2604d4719812b1b7a357c150834502ba09ec48f892911a1) (ReplayFast.packedGroup 6 0x50c4408b871802303c01681b7156d44a62c991449f233004607878317fa30945eb913d004e2adc619c3a3128d3096019840b1f39301e0d48b8698031e0c0568bfc96b70e5c4a347838f062d6c5844b158286051403080128f072c545c3878315c610d427984e1028a0504603805b180202dc209820d1f3a2e8401381a9156d301e0a08c07183b085405e4c0797d2108c6104c018f062b8c0198143028a016c0094b158f062b8c3c5c031027e05140f4809e8f072d6c584878b0f0603045d0478b980e2c5455b843509e61384040841907220e847918bd68f072c5455b80410322301c5ad8b09035a2c045df858b0f06016c5f4842318011e0e6038d0f1656162c58a8ab7002e050c0a2888117ae0fb45b0814900d21e0c77e878b204e023c61281cd2261301e58a8ab7170e301c0db8c0e98172c24060c20d0181301e5c38b15156e2d6c584880703522e8258acb5b162a2c225adc143028a301c55b8c0b1742109c2128c2117d216e402a838b0776303c009802b16b5301e6038c0b9816083c108842517d1301e6038ba09817109c6104c07960206a45c3858b084e30063db8c2096c7131c25e838696b706ac5c34b2f8a6a0582580cba10362303a417c82f06cd03060a281410181289e0a28141144e2c0410680c180b20302580c6830d0219f43358b00964704fc0a0915f027e050489f4b15809e3baa580c13502662be416c84e90e6213842ad8aed183a06c45d54af989c213a42ad813f155e2b1454b8a8716c62a3a576c96115cf25b43a0893c95b7142c17f870495933ad41a54a278d0619ac27482d909c21a043988af91592302c2ad8adb16b62c0460082e3027e0b640a08a2704362e648ad81f922ba22ca513c143027e05140298a270026301c0148719164605244644ac995f21a0433582e305b22c5410d805322b22bb45648143028a004c0148ae7027e109c6198b2f16c715147c84b158cd60b6427486810e6217ac15382250c2a184c58a8aed95da109c5b14b15827e13a427081410ab644a458a854522c2456a894c13f028244a48ad915d22c702bc4574afd97da2bf2108c06104211fde3e487f695f319ac15382e305b2458c10f821b22d22b2633584f309c22b245808afd22de105457c83ed129d45a6335916915b62b9e2138ae6a2d319ac33e916922da3dc48b78bed884e10945f6516f80c217041d5838aa2db04fc8b3516b971206dc6095169955e2fe4279813f09c206dc0248591031600e420a91679d4223128b1c6810cfa17ac11286150c2607ac16c84e90e6244a48b180af1516459658281b715dd458e16c84e90e62050447088d311c61cec31b8c3295fb13cc27484e109de2c04586842315f944a609f814111f622cc466890911fe241c178816f063a142439d9128a2c34574460515fa2ba22bc0b988c0a2bb05d40b788daa2b7050409f88d3117223ec49c8171015e2bb28acc4e909c2156a8abc16f1189217e42f80e0954f2a9c55951558b0a175289fce4312710f062c7802d078244fa593c149164d2f361cc839f1799454e0a18145005a004a8a8c39317a545161de9144a29f2ecc1cb8baea29b16d42e9514b87220e5c7658be4a29316bc3224aa795560e545535147811223928a2c48906e5450e0218380a283163c1de913f88120dda89ec143028a004a89dc71914a944e61f883a306cd44de294910c96f32de41cb8b7a9e1b3c3489ac4a9053d44ce18e834a908b145c18688449e3717040308f1aa26309940c4512f81120532896c6010c1a15ca895c43909f602240a6904d223d44a676b8704a24f1be4892c5e509e9448e439802f21e5047e08e811f0025448629386f1027213fc3f4511f89f6429288ec60b0bfe15ca88dc6b50d7615ca090c3370a7e04840b451198ade159c3625117866e044c0b251158a7e04540b351138a7e04540b451119dea1532887c59319f60de404c8158a21b05840eec7ad0a95075e0ee82bf03ad390e45c817111a532867218ca1072e396a885c3130e21442625184f4a20f118423d47078a0e412438350ab8a3e42aa879c51f21e5441617790ac98df31bc70081b11b9d43de28f90f6a20714f43974ff781e23fda868c30b21a1211e27d906f108d440623087eaa1ff1d4487ec63f21f5436637190d8a1f70cf439850f98a263b0a87bc0ef21e543d628885390e9a156a879c313069d43c61898873081a3d3a877c0af0c6e0802752cea50e3943b6199875521c9431e28890c69d7f18dc75f8720a1d70cbc11450e9860e1d6c7ae50e7860e3bfa85ec53506561b4485e50e586020adc1ad50e380b20672870c1bd0be2437e04481d883fb06f40c981fca1bb12cc805829ca1b7356c0ae8d0aa147428c44c50d982360a7a86bc32b0a6a1c7a86ac3330e9e0d6a869c53d1ea5434607781508ccb111c33250cf8b22062a866c0af0faf08043eb8430a1970bec82886a90f56227c38350c98eb61c4477f8e6f8b1a39bc31150c78eb63bfa862c5070e09387e0de8e1ea1870334860c69b08dd42fe7d18720a17b040c3908eb102c53fce3aa8ff28f87041c3e181d4a1771ed410050b980ba06723e3c2f504660aac0be82510f8e0772840c59103111e560c9832302760b243ca87e30fa642023dac7b50fa90926124814ea16f113c2879030a16b0fe42698546a1670c141ad50b1831242be2ca85910e29)) (q (ReplayFast.packedGroup 6 0x10743ba8a2711022edc0dc8bf8944f2f0c0dc8c129103109c58281b915e910762c8841c85c702dc1dd82e311022a8c5779007156522061dd80b705c622048038b0891030eec05b82e3200e220220ec67d22990b8e20e8a9b153e069c55140b7807a0eec27482d90282289c05b85850cfa0edc81485d90ba6372439985b505c607bc54580bd043a04cc263876715f22bb45434a8b951e1dd2171c5851b9219f42e985b50bb20f0c171813f05b205140a0879b04523dc410d809f000e3e5a513c4f305a213842c8878303d600c489880390312105426087110c4a0adc51344c18d02349205bc4c1018202dc43c877522d645942138a92816f130403080b7155e2aac2128a8a816f459405b8425152701240db8bf8951f2bf402481a917312a1e5c681a917551e6e33e879b156d1dd65578a8b084e2aea260ca9316022aca206c775098102de5f281b716f500f61dd80b7152e02dc341840d0b2207ac0c4822f056e00f42eacb5303722d722e7cb1d151d103605b80ad0819107620e81b3035a2dc220ecb9103522dd2206cb4f036e2d7205bc68307760b4420e83c90762173c59d80b7000e016402e840d0f0622045848a87036e1754107908b1a8a3d741164a87827e05045828b4115be05744578133164d02de59d85cf083a0ec41e480b710f22a1c2ea81b715a12c265dd81b716e922060dc8880950f1a0c16882d905be16443c181eb006a2a1c0c48b09045d2cee2e7841d07921a0c549878303d600d41178a8707922a4c2c8818905a20b6416f8b0984e20d6c2628fd895272a4c5ce81a917052a4e0d881b716e12a3e5dd81b11721173e20e83c90d060eec55985cf153e06bc0d58aa315362a1e2c881eb03120adc11745cf883a0eec0a085cf00b2017454590231525173e1d88aab016e21e4545842b157510761dd82d905be10742e78a8715662c245478aa3035e2a7c2e08efb1e1a402a584c3bb000e01843c18b01953e06ac54d4a8f928e173c1dd8ab30b921a0c17182d91d963bac5458a8f153e086c0d5822903d62a6a547c14117022a4c0ae89cc950f10743418a8f128e1a0c5438aa78b922592543c9470b9e1a0c17182d917a63c4c5ce81a917061e0c0f580070452452c775821a883b251c34183bb083a2c245438a8f160206dc0568be5072e2f4a547c4090b1e0dcc261845c950f251c34183bb027e02b45538ab32282309401b85c9150e3ed45474b098d060eec2c8878303d600e40c4822f161202b45534b09856e453a20ec68305a20b641538b0903d608bc20e835a963b06e40d68b9c96131a0c1dd8aef0bb22202580cb7915352bbe0da81b91535220655981b317050eee16884e905b20b7c0a0813516122b8c1dd8aef128e22040298df522a62cac098826d163a17042df8b010e661a0c05b812b053e409459d8b0502ba2d0258ecae3026a22040298aef128e2cac8a98df5077613a416c807103462c74580868308b615643988ad1167706d47e98b8896032c040da8bcd00912c065808bf8963b014c16c82df16392cae33e85b522a9220657783bb15c604d45a2888116c12bbe1dd8ae3026a2bbc5a283cf16c12c560358b1495df0ee457183bb1bea014c05b900715dd02de0a28141041a02da577c5d5036a2b465828be50856304a2eac4f309d213842778b7d15de10ac5c443bb826a2b441dd8b2b0baa251a595c05322a60b6416f8b2b1df62c7678384ab226917561dc8df517862ecc58e820d0ba92c760298df5178605140a080b70bab10ac57a43bb9bea161433e85b5100e175457a83cd07762fb45db4ad1826a05140a08ad11d6e2bd2568c13515c62d145dd8b9116120b8c0a1813f05b205140548b3b00a22d440f78ad1170e086c5e181f911660524009802916392e1e2c283cf10912d4633e82e305b22d441144b3b961204d459d815d05be0b6414d80a9026a2b8c5a28bbb17220b8c16c814111a2064c4668b519b92086a595cbbb17660e545d741f38b2207cc0c54b0996562c248038b50961304d45a981a716112d865c181a717392d165a281b5035e2dc25a2cb7503562e42595c13516a62d740da8b08881b10347ce4b1580da004a584cae3169d2c068a88be495c700ac3c14ab78cfa161431145cf8cfa16142e748818cfa17623c5c5b70c911e0e0f590ce8db31e0c5fe86d90f160f24607478b8db21e0c5fe878b07962ada3c5c6d90f062ff43c583b117d11e2e2e28b0103722efc0998b2b0f1630842158c0a8f171e2c5eb88790b76083c02e819f20222d1413c800301863f423c5c78317fa0ef436cc78317fa22044a386d91612016c027878a8db3251c440878317fa1b645a2805100be1e2e55b8be9073a02b460746d98db22adc0808b1517421e2c5eb878317fa04fc16c82df028230945718b6102ba22bc0a48b2b025e2efc14d827b11a11b6658a8101110202a403280630f162f5c3c18bfd160216cc34486d8962b251c3c58bd7110201840298be9156e0e7460785890b6a405a3c5c9471102001c3c58ab707460e5c6078be9162a2e8460385b30f062ff42c590008f170d74440878317fa13cc270805300aa2fa41ca8c0f170e1e2c20d868908ad2e1e5d08b87026a069c5df488185a204fc16f8c01181e3e44571888117ae44f44a383a3156e00a4015813516562e1c5b08bbf04da052412588b49103050c0a28013028a) (ReplayFast.packedGroup 6 0xac13641f181de07c4868519d84421d7a8cdcac70cba2ae263ec1af18f9466656086fd1571465e0e380931a9546562c5858704e5464e2b8856d0dd5464687d872d0a7a16fc37540e381c61c7a8c7cfbd0e011ec629e873285071ec4141518d84da45e40c5518b9f7a076a8c4c5910c411c8636887209e0f1bdc7835187805e00c413951858b76068a6a2cd451485460e19f9024a2ff001c05d45e780f6179a844d17f14f9177e28f90ab2112177c05351818bd61c3a7a7c51b1e9e1814844517f94fe1cec52145db8d2a176c35f517d85de0d328bdc6a301ae441a0f8d17903e209b27fec53506563acc7578ffca2f309b42ca8270a2ef0f543eb5175903a20d41fa84d508ed2ff611b8bfca28b06f48a24fd184de16447e84ebf8a623afa8b9c51b0c221c528b8c31f0e760d328b7c3330ea643928b6c515082545163188f9c98ef451414f4c75a03a0ba2633cc7518ce06d463b46018c761802898d13118aa35d40d88d84a19f16bc8674aab88c214bc55548298a6220a28b5c51f10e607bc38a486590d621928b4c1ab1ae91dce08b8772a1132a2c84480a6a2cb0cc41ad516185aa0d6a8afc4e5012201fa8aec2ff1d8d456e5bf8d24a1230cac29a909121ad456626f8bba992b0e5464a5155846e0a6a8a9c16900ae3aea07cc30901f2025c0a851519f6205927bccf790ba6433e2d887329d9f433c63e4ab786123b3c0f48263156d03ee28c80faa29f2f2c60f81b5171d452e5e58c1f03722b1a2eac5d5152d45162df8059034144fe4528af8a27b174c7bc85b10e59358e23784f498a714bc1958af902064242628cc51036606b46b14c5198a6069c6285131a26206bc0d68c5ca26335e40dc8c52a25f0964174512b9c1e31f40d98dd2a23f06d46b1510f86660d6a885c05d10f143668458dfb0e59405e2a090169f6b0cf47da50d5846209d27f6c76d1fd9433e63981ab196535166a28a7c99cf150419f8ce6a18f0bcc3814fad8dc61cca2fecfad16dd17ee3f982ba8abb17f42ae85fa94f71cfc53d46018c021e02279c4f30bd13ed632186411f6943162f581d8a17716fc692509f867a15cc7ea8643043542763088f4ea13718ac3658d24a0bf14c482f5099825a05a2071cc0b1159037e1af83f68003038c00080dea1233ac40af4ffd95fa3ff40af508d89b613ac20d507b8c7e029a83ccb6d16de37fa839c4d92131415627b8ec29a9304446a45027809e01ba7c8c09d1f211f8608584688f9f1f843e78193055a409a764c14304723b227eac0b51fa940f603e8418a06f05ec13647a78f921e9a814d02521a1409e14282c703f5409675d80751dad408e02e81a0a03f15043dc501785d23aec808c07b1dad402e35f82709df33be42fc4ed59daa0d32800ceb506993f661b584169e2b0f7c76b4ce79e2a01646734fd58166004a350c23b0d4110362068b829fa309bc1388fcd806a062a7ddc23900253ed6764823b0ae53e767b0832721753e4628e815898431b846104f51869e3d440ab4f8780621e427b8c0311f713dbe02c81a29ea300bc0514f0d82ae0d3c0178fae9e0f08ec1744eeb8ad6159c3754bd797ae09d276bc1691d76015c05d4ed19d6a0d1a767c30904ae07b2765c03306f53ade34d85729baf0dac2094dc984ae0ba26a2c74514f534962a0833f0e653096321857298431b742b94c13838a1e02607c3191dad302e3bf834a980f19043c04c018efe0d325fec33705d12fe63e4910497db00c47ea4be9820614bc0af40fb861203ec04e815897cb17b48624bd785ba07d25e9c6a510b52f360fa81c104592f0e0ec83f9177f1fc43e54bbb86160d3a5dbc32920e520463788810969f2cec5a74b458a362d125a0c73d16812c1639e8b0497670bec8954aef8b262bba5d7c32921352eae2918ed09083166c4204ba1867243625cec439223d2e661859078827b0c4483d40c7827a031a5c8c2fb16392bf629a8afc95f30c9457c4a2d85fe28b2591c059203d160e2a18b22804b00942c14b8d8b2a44c25c4c503213d2e1e18390d49707008c8134b81895a3b3a5bdc04b1f992de6198889096eb3b4c7b7416b828205aa12ec30502a9032e12e80ca891f164c2474109807204225b8c307218d2d8628f910a96a701848054b5180723eea5a7c541014e2a2c3dc85b70dd52d16379840907fa3e1c77f4b41a13a3d0474f4b3b8662444a593c4fb088e153258ec509225d2c262849037225d2c16293844121212c060ab912301452bf6195871c95f314b482a4af58a720ce43974aef86e614748874adf8e82149c2a54ad1861e423255dc7531ea52ade26f8158955f148c42e4aab9ea2057a551c2ad05752a7e1858154953701cc00f885e952714ec3ae855a951f152c7a0871c9517150419f872e89af0f5428084d6950f044c19b829a945b142c0a64a278ade1292440c61d1e9d1a6619e863f0e590c5e299872f0e560c5c315906d02c1103e19f903c8807100c20784f48c73177431c40cb81961a62247c037091d21062bb8dd68f370f1c51647758ab21d7a20ec57b06cd0ea61d4841c8b9f1d0c4208704883b102479141f3806207ca1ddc3590ec10b8e01c8782818321fc35740b78cb229c201ec3bb09e6138401e80b705c616443c181eb006200e420a879b0b9e030420e45cf8b9e2acc54f81af1545107601e82e30f06001c05b83bb10f2)))) (q (q (q (ReplayFast.packedGroup 6 0x2f9c5ea8397156920be2bd857917b9112e1f5857f105e112a92ac30724a937660298dd8a1431d0485045cf888e17b42e75265a4ca259c2fa894ca4cb17c42f78950a4c70c140a8504b8a2a412c248422786b2089a408c62f1021498618e85291eb545160579144a4bf0bf42f785ce9f6b1bd47da51698a5213f43a191ee9b930cd46e4512b8a760cc40b45023806207a40c5856720453e3613291689f0f0b7c16c829a98e744ac0d681a718e53b560f481089aeb07a47c34d658b5a3e3262acd651aea06a462a4e9d9d3a05d476a4ea5863e14b47529170a3eb47d48504afd8a521cf42a68f4115f9274e1f881d113a549768b2925b860608a292cc9450886253204fc09f2041250e2248942a4af3bd42a4500f860e1c3a2d1c5a3201d441e27c8523220e40e42a44b7585da17bc5ba52558eb61c4283ac237056641d2929c33b0a8233bc0b4810b1fa9494617985ef212645f2927c4ff11894936308874b0e19492e18387592139492619e872ca48f16cc1c347818c0a1e02922c6170d721c52851cb890d52428a921c2f702953cce02c8f32a2d70c448b54a7b8e8229ea4f0c2f113c1058e19181628fc303a43f04c078392301a82fc32920bd41a61909068a19314448644fa5864a3e922e7c4fd0b9d437602f90dca2b304fc13191591a8d27ce19289f2a10f149c843854aa4830c7c18d831913ed48fe17e8702a47b0bec0a6523b85960a7a4f0c2fb13c140560739014a44b16249125239891209c291bc5270a52238a91ac0d7026d027e0068007013d48ce2e085729d9710447654bd797ae0dd2918c5271eb548be1788f5aa45b0c3438a51f5a3ea22aa843d087109d09be16a82cb04dd33061f88cc0a457147c38a5229863e20424f0c2ff13c12ff60a08bfca44f184c8d4522580660de290bc443242d488e178814ca2e30bcc8b852218b22189a90fd1871f5d40562369014a43b438c6f583bea43713ec27c894aa43347b415d5217917a05d449a5205a32a481290acd83242736a40dc8c5a9e8f3c8c1b98f470b2609ca908c5870b1609ba901d203128d483e2c48378947713f427c8a3a947f1b4451f520d85e2482e177897a933713fc27d84f913352f5e01c8bd696130bec5845209861a446c38a4a8f8a4e2a3a902c18b2409481e28d84129ac708e4170823b1ac548168c68fc704e5480e221894ea02b08e480a520182ea25ca82dc4fd09fe13ec4cf4fff9ffe3592242c48520b547fe4998175117547f6692833f096605a24d2c4fd09fe13e44d251fb9466277c5c88994a3f3163c1b94ecb8b1e3b2a8f6d1ed138525f617882ef05e625f2705c0551bb300ac0374dcd8f5a057a0eec52903ba057a6e4cc210e65371e01590269a8f097c6e44c6d8dea08dc6a34c699dd63c12092c12502d1319e6368dc718d206ac0db8c669b8f31b40dc81af18cd31a663481b11b8d31b66368dcd034e06cc6334dcd9c1606a46414c6d9bb237340d68c6c97af0c24019803717ad0e361c691f78ade11ba721ce4302ea05cc4574a3589fa13ec51a4fbb9f760ba28fac82b0a9947ce2b785670d7d47c6294831d23df15343d68160a3db0ab44df428586420a128f5c4fd09f613e4533510d8a520c7488651e984e21a54805d1792015479e17782f311e94796291849a8e0f17d417e870682c714bc08181628eef02242f88776a3c7145c7af8710a3c32ebc7708be4a3bf3b8438251dd84661dc28edc11703320a8214ac2950d8d476628f8f4c8d83165436051d7860a443a8eacb51031e164420951d3819e0ba22efc3130bbd0a5e04b80ed02a1033e14b80cea2ff00248bf51d1825205a287dc009000e02e275bceb709e93e8e29e90fa819f033c7d44721864a1b443908fa30509413e17b8505209d473e054911682a714740768152a39b1fec57c4ec585e60aa45c48ec51eed43ae08180da9f230c3c7c84701864a1c82126d0eb06b5073e17a81cf049a091438051cb84663bba12ac2ed04a9054e04c8152a39307bc1154f7b8b7a3dea78ac4e51e291dc60de82f50ee1079617481e510e5220618888809da30aa476851c7898a116a8e2c31105d142fe28a841b217e10628e1c5930d8947062c8861e9ddf0bdc77791b8a37f004400780baa17f0dac22d429d847e0a72129c23304a5038e18f80e285130c9485f8288a37b3d0c38f4fad88b636ca390c52d0e413b8e8dc8ee317113d0e17f88a5115a302e2f38c0a9ddf03747774ec78c221c3258ec2151a491fbe19c8fac8f4f16cc2b94777a15a1e9c58e45e785fe3b1a143c2150455085e10b85e683a70b1c12281d281b70c94368828715f1036606c80db0eed1c063f7889f0e0131de3a9907a950f445c0898c77150d0b062c5818c840708147a141ff84060b040ff4fd9889a3f62763c7a31d723b1c1278858a37719c405351b985ee141406e814aa36f0c641a54be986462fa28dac10b04813a4e19290828fbb1e8c0a547a580723a4a128c7a50fba0942777ceef04a945a601890469fff45a46c246b18e9641ea356cfff1721157e358855f0d5946ce18f9082a3630bbc0ea4c258c8230928d7c5bb0c8946b601b826ca3570c3488d8271006a09ba051c00d000e028a8d4c30d0d7a145c38a51a7804e222a597c32b165d46868d08ceea34b145420d84eb0921468e88b820d150d468610a80a683e30c2c0f8519fa31a) (ReplayFast.packedGroup 6 0x1bdc0d085728aeb462460841a1811e16440d085750ca619542e38c1e8aeb023c60886590b8e30b20d0c08f0b2a16442ba85a9002e06846088bd9184e172c43188611dfa3dcc9408b7b165a049c5a341a18bba023c2ca85750b52005c0d085c70de61bd452d8a81150612e438c8a71183e30ec3528fec8b8f1bcc37a8774834316542ba808f002e1bcc37a81a10b461c643ba8c1e8b471bd454141a18bba16a437a85cb10c23dcc4378b7b08561db43488b4b1626015c2d186cd14be18e41e581f7158206840d88ba68b47295c8a183cb158109de37c86f70ae5023e1e4868904ee115a01fc6310c6e297a01dc7191579005e01d8391011e3c8c01f8017015a168c1cd839717a1168e5588393155100fe01d8391011e3c8c01f8017155a2f3c1d080ad17c5023e00b83910b4604242ec81e9011d168e13b801684fb16bc337427781f613c426f91891aea106a07dc4f109be10540f98412811f13c426f808f0212105433d841a811f13c426f86150d12106200bc0fb007600fc1c88bdd156a2f9c08487a51e46381c1cd81cd04860f8c2388bfb1b7a122c5708b29002e00065af8149011e00043cc878e820b0b4c37a84bb20ea04b43748b5f168609dc60d40fb807600fc1c882d309ce0b6c1708051020a04243d28f231c0e102c07d80f704fa0e7424484c304e2426415b88c116b109f607b810505a61bd41708aad15122a4424484bb20ea09c4374812d15862a6454a8277893205244d44105a4e62ab41ca8aa880a33e0c558839d17c500ee01f802b0b8e00ec1608051020a2f9a028c03b0f4a00ac160818d0b22061c16d85c7009e139c028816d00a613c426f81e9083609dc1ca8c11160e2d0c57083f1112e2d7a13bcbd5172a04d40d78bb08077171c027803f072200ec13e82a504ee162c42485a307262c0c2158c028b472bec2158bda854b216c7914277a4e209da13ec03b007e09f42c5859724e22f9a13ec03f15c62fac2e38053172e013c57f803b17c600ac1c884f109be062c0e681e908322b6479183ef00e649c45e78be7004205dc4248cf9011a2fd45f78bf70f1207e432b85dd10de168a01dc03f007609f44368be684fb171c01f810580a62e5c0d78135176900ee2e3805300760e5413e82a7035e0b4c1708b950262041213ec2d305c204d40988bb1020b3f3c138403b8b8e013c0288053007600fc4368b07173e2d0c13e81f7020a04d45de41058b5a09ec0cb87bd0f3a2d7c0ae810502622ca213ecb43173e0b6c27386f90dea0b84276887b0cee191c11685b7056e0a9460d84b5177a126413e892690f72c1c2158c1490db0e4440745c780560e4403743a997ce09de5ea839317f500fe1c8803f1c1609da01fc03f0b560e442e38bd51e46381c171885b18220ea42be84891831216e27884df05c63b5420c43a98b8e16ac01f8bd50b2e0e4493485b9182a0ea460885dd09ce137c37c84f105ce3dec60d8e0708e216643d282430912306434886af0eda21ea2e3c03f07220e942e385c9037206c40608f13172903061be86f909e20b9c27384df007204242cb87a524d23c8c70381cd17a63dec12185b907c611c493a8b9317522e947a4900d174e21b434880c08bf3177432985f88f830b8c5ff45c7807e0df41c885770b8e2f44319d18917b1171e703848924f909de2d58ab50b8e00fc554859724d216e455e84e709be1be427882e71ef62b0c1c88e0708e249a42cc87a50486122456086910d5e21ec3b685dd05c62ae201fc6f905ca13c437b82e709ce0b6c26f86f505c200fc2bd83a304ee2f4c7bd85730b3216e43e0803b00be016c02a8385152a0a9410d8a8d15422b0c55e828103f227d44fb81970c661b347ed47c1807e0e8c13b8bd307220e7c7058aa10dee1be42b985b9157a139c26f84f105ce3dec5618ab10b3215ec78e8389152a124c14081af154a1b0456086910dae221442d85dd0f4f462455c4277807e0e7c1d1839105b60b8413b8ab1025604d489a8bb9035e2e6a13bc5950b22159c2bd8277208200ec02f806100aa2a545508ab915822a342d0928b157a17740fc87a724fe2b0a3d3c6910502159436ac7c1032d00fe2d5803f156a0e4470545ab8b161e9a01fc3a107222fec94286c124fe306460d85810d223c745a1803f250e3bec5cf82810b564a2c60a928900b60e2424986c11832160436a84bd08b51b56348868b0d06307c60887190bba1b52945c6f90dea16e433b8644a5132c1c5cf82e505b61bd460a821b03f2065c4fb87bb0c66216a943d27f05b60b8478982a4a50b0e4478e8bbd05b60b8489a9233835a2e7a89acefb226a2d4a663c01d198d2f4e37c86f7246517de4008bd30bed48e6703848b24714a0e37b86f50b7e1b9293fc6f70dea49fa940c395170549fe2de84a90dc949f62bb8579184e30141d48bf2a4db1be437a926c8d831bdc37982650d81283e5078a308f4f1be437b87a6a4f700c40f48faea3131a0c8c44017802e006456652778b2e1bdc3799276a273005c2bb9138a4f30fc41b3527789121afa93acb9b172a2e5c1d48ba2a3131be437981eb231149ce1ce83a3179d3a9639d8ea4a2af12f466448dba2ae24f2460ce4311b624e40b788c0a4e349c41cc839f179d49c65f1839517a149be5da804d172549b62dc864ea4d7159c37252698df21bdc2cb8572a4cf167c2d08b9697bb)) (q (ReplayFast.packedGroup 6 0x2de2d78572811f03bc052403b804249e2011c3eb07da2cb40f98acc802b01340d083cb004600542bc859f0076023c00b86f3229646242d186fd0cba172c5408863089a3bf453580b7154a2aa40d78aa107c60fc454481e91646028c546887908562af205bc023002a15e401d8017037206c45d88b93003a44e41b38ad307c607a459180a315ee21e42158bc4809710a43f54015802a023c60d8bd5004600ec00b86f705b61bd417080b70ace164437286e71822124c2568b430536012c4248ab48097012c60a81978cee1e22025c01d00961604351801705c216941c0880d1dfa0d9c1f183f115c207a43648b99014902de00a808f183600ec01186f90dee02dc0cb8bbd173e06b40988ab4816f2ef435186f90dee0b4c1708271031a00ac2b98ab50b7e48ca011c03b002a023c00b86f705b61bcc37a82e1016e2f545de8c19183616547478b290d7e008c2389189182215fc1b487ff1ee60a3c5cf81ad1aca2ad42498344851f165437b86f9032d02de2ba803b016e3a3c2ca859f0076005400b86f70de60a3c5e48bb1163e008c35f847106d21ffc7b985ad17024a0c59e849300960e022d6c59f06fa005c16d86f505c249bc5c983810362124c55283458dd204ac14d428f802e06e40d7828f10922a82147c5950df21bdc3cc8ac3032f16fc2b940b7978e06e40d78ac10f322e9a01dc015011e1b0401d8c19187202dc5d381b1026a2b0201dc6c1002a023c00b803b18362f7c2cf882f009a30f40cb85cb10c63bf494081331665065e32e91890005013634585c6807f194432e85c7187900ee360808f002e00ec01f804d02662ca2026cbd5016e2e7c02685ad09be1bd427680d708ea2e0c24887ff0c963dcc1478d650b6e124c60a86e904f2065c31b8a76807f02dc32886c1002e167c417803f172a04cc1a28b1a816f1bdc37a85bf05221b9a01fc6510d8220bc2cf8017026606c401f80b7197a4a0205bc135155100fe09a8a9080771b0404780170df21bdc26f86f509da04cc248803b0b3e02dc37286e7092612b413c82910c66013401f8d650c8e20540fb86d48c672e5458d8b391706012c7f140b7802e023c2e3813309be13b43608491007616fc2db8633172a2c6c5d68ba508ea02da319c5b70d82005c04785c70266137c2768491007620bc2cf86f5007e09e437484930c66359201fc6c10b8e18e401f4633901a204c77e88670c6518e6417859f002e1eec3258efd10c218ce3ba85cb0cba19643ce403f809a1b04417859f0b8e0a9c00b8197036218cc2e588631dfa00fc52d8b8307962aa201fc6f515222cc41e5803e8c6718c461a8abd0cba18ca01dc6f517aa2ca45c184750ffe192c7b9828f0b3216fc2db8b9f182a01346b2849300761ba2147c6f70dea1b943738493052235945cf403b84f2065c31b863114e500560d0803b002a19442d4808f002e1b041e5886f051e2ad4560857b0b96218c77e928102662a42147c03b0266005401d886f0d82023c00b828f18322ca45c187ff1ee62dec0968b42851f1b042d480170af618e443188611dfa3dcc5bd8017036222145c18b4b174e3a44147805d0b7646242b3819d185e21ec613488583622c6458d8e91051e01742dd91890ace06745988b2d10f72fb4106842b22722b2a437c0170d82023c5ea882f0b5219442e588611ee62dec0968b3e8f7b06c45ca46398ca2005c2e54345997a2e0a01dc0150076023c3458677182a023c60f8719011e307c5de82d305b61bd45af835b068900ee3de80150ca216a400b857b007621ec2e5886310c23bf47b9886f16f62cf40958aa5003a06c48c48677083a2e4c5e08bc507e218e456981f7204521ee16982db0dea06e4436868b158e0d6c54c8345868a250201dc87b037221b4345867700762b1a43dc68b17961c6433b8bc490db005c424c3cb128d1ef60478bd5176206e40d78aa9172a1e661e58dd88343005c4a341298de61bd43af40158b8e06840478015025230548c48c110f122e7c3cc83cb156a1ef437e8c190d8206b45de47bd8de625aa3cccc11002e1bcc3cc8a61002e13c426f86f50e6e17bc2f689e514aa07a420d4799802e0b4c16d86f30dea297c52e873b0dfa28bc60c86c106b504a600a81a102522f6c3cc879da312308a3ccc57b0b52005c32e85cb10c6218477e8f7316f62d240958abd003a0d9c1f184590f1f131c22b47898df21bd48d741298b52005c37c86f5017e3b9432281f70b7604a44308789172a15ec2e5865d23122e8a3c4c5a9002e15d42e581af0cba06c43d38633a31204d45e04129825215d62bd85770c6504a600b8f7316f6192c2d48129009a06bc0d881971aca1b442ba812b026a2cf22bac4f109be1bcc37a8aa9154a46245f686c11572106c544919907e229ba094c017172a2ce40958aa123122fb45d18acf0cba32f489c40158342023c60f8c3517c2462461686f51dca005c00a8bed15d60fc420e87ff1ee62dec5a6812922162eb2094c1af03622f2c0948ac6802b0054010818b03d22baa0d0c5750b8e06843298659231230b20d0c08f0342159c2ba85c7002e1bd43c486c11506296c38c83cb22951e262d4808f002e1bd44178a8314b6172c38c83cb10c6452c77e867b0eeb30ec5f09281166d19ee01a8ce08cdf1a443b645a3978206e455c4575811e171c60f85750e3219542d141a18df2) (ReplayFast.packedGroup 6 0x684544827784ee26ea0d0c071086a03ec93d84271519065e0cb81a084ef3bf413b41a1834200ac0c581e90056062c0e6857700e2005c1f88ad707de11d642088650bf10fc6015818b039a166c2bb8071002e0fac2fc880104ef218c68f41a1805601c432b85dd002e2f542bf83eb032e062c5f681cd0c3e2b820cbc0550ace372a038c01500e2065c0d0827717ce023c55a42778b1616ac55683cd04fa11d45f741a1832e01c41f88015002e1be437b81a1179e2f9c2bf858b04ee343c3608b2117e62e0c3ff8573077716642d785b117de2fd42ee866e84ef00545da82770b6a06b45cb42778b1609da0d0c1a100e10a4637986f50d160eea0cbc56100e2065c00a829110da2ab2148c08f25162af20cbc56100e200541488bef0362065c5cb42918ac201c41f880170b021b049458c2f0522194432e85c718690a462bb829103622e92148cefb04f20a44618859d0d22172c430888307621b5c2498b528b031584038928b03722f122b0c071034215842cd83f10ca615dc00a8017179e2ab42c08cbd002e00ec56c81e91f1a1b245f9826317062c822c0c1b91769158600a808f079611d6015862b002e0b9416d8dd9204e2e5c57f821b03f223f21f8c015034246245f543b5a2922fba0d0c0170762251a047c3b51c1501c607d8071051e2ffa038c07117a200545f185ab17f615ec00b8561011e2ee400a8be30b560fc45fd408f802a2f8c2d58bfb011e30145e8801703422e6c77d80610522302423a8879180511d62ce86910af617747558840834300545f1808f180a2f4423a81a08ac3300c2b0884088eb16ac23a8bfa8ac3218c77e803b0c0511d60d8812f156106860d085ab17f616842bd80170dea2c945c18efd10c6172c42086511dca300a0d0c5ab17f616842bd80170df213c437b82e709ce137c7bd867b0ae6302459285b90d222e0c8028c02811f00545f185ab17f616545e9858080e300545f185ab17f603ec00b807115ba06845ff808f0b4630121f8c1b9035e2ac46fa8b9a83431be43799220811f2f4437983f114d62f442bd803b1dfa218c4208c0307e21bf460689e90bde19d45344071802a2f8c2d58bfb17a203ec00b81f300621b245ff818b04861654602807104c62c9423a8b830086201443f855f0bda17bc4f4407181f6023a021c57b1706103477e85611bb9005600a80fb0342010c0388bfb0af61694602828f0b5a189c56e80310d92062c0478263164a4a0477e88630b3e005c37a927b160610ac6018f311dc9023e018818b0d920b4c170808f22f1189e00a80fb0342010c0388bfb0b4a0a3c2d68bff0af6167c00b86f90dea00ec77e88630c4e406c1318bb9035e2e6c42084871805189e2bd803b1dfa218c1f88c0509be1bcc2768b25092211d44f38a670bde172a2d6c1cd03420054021807117f615ec00b8bff0b5a300c2ee865303d22b741f8861f9df200ea301c1e915b916b6021801500e22fec37c86f5090e2e6c0d881af156204d45dc45a58af6005c37c86f50b2a0a3c5f68bff15ba0fc401d880310d6168c0e685f91806121c2c0cb9b036206bc2c045a38b2a062c5c6802b177206e4558458195623d2c5dc4071802a03ec147858b0086068400a80fb002e1be437b8bff00e2300c2d285dd0ae616c42da8c09173616046ba8adc8b0315fc37a83f100761ffc7b9876d1aca1b3453640718ce21be42d786f50c89010e37c86f5008601c42d786710c89112e37c86f30cce187a038c1a100e20fac1f6801501f60a3c572927b084a2c2a038c04300e2112c37a8575042a02fa225c0710086005407d837d002e1be437b82d30de61bd41708581149e0f44015844b042a04d43238567098a04c4805818c889701c42c080430dea3b945f6842508962b2a2c0c04300e21e2400a80fb068a1bcc37a865f0cc22e8c61681af07762f02038c0710086005407d86f90dea121c2c084250b4649ec56781b1035e2a2409a8ad28b470b9416d8af3159606bc0f48af70d924564052458195c200c40f48faf0aeb109458340718ca2010c0d0801501f60df400b86f90de61bd421280710cea121c2258c11183e2c1c2bf803b042a1ffc7b9864f0b6e306c5bd8b430aea1b0409a8c1907a21bf45294575973e2ef40d6812b1569112e0d080170895121e10785bb0c9d01c600a806981f60a3a021c1a1002a03ec00b86f90de6108c021865100d2308c0f985910c4e2ba41f68071182a112e2cf8eec80e31bdc30185cd14a101a602184230342005c2bf83eb00d22af400e83671dfa218c038801d0ca2005c3438c35089615145b24071982a167c68f40698086108c27884e709be13b40348071084a2c32038cc1500560b6c09a8071009e2f142b381af031606345d2821f02564872034c6f90dee162c2128b110ae617346e34043884600540d080fb090e30542c5834518460fac2bf801717da2ba4010803b100620243c687870aea2af402180688aeb162c5f68ae909e2139c26f84ed1e7607342ba8b0d00e602322bac3cf1b8d121e0d08423002a03ec1a28c2307d6197c4a64071826a01c45e281af174910a60f481871d8602921a2c6f90de647020d0c01517a206841a28bd50b160da637c86f7016d0a3e37c86f3051d0d1600a8bd109ce0b6c211842517b62bec2438b95035e06c45d88aa923a23072147c59103d6189a0d0c42317b5))) (q (q (ReplayFast.packedGroup 6 0x173630890aa8b8f1eb42a445c185620d6a2d6cf6107aa02bc21c906c8b5710ec1ea90488b03147c18990ab213a16022d2c3110c261c3a2d1c31120e1167618d83468b03184c580457fa37220e423d4579837a02bc7ce4577887642922b1c4591b5515863ac861321cd157e3ac88448abb0c4c0ac43f186020fc2243c33f222511d61cb8c5c88970bcc84a442985f23b4c5c443f1846e0ac4138429b846e0ac4196829a879b10e442343bb8652421a1dacc65035235f21b4c677014d0d966288c54868b0ccc87242e790a23ae45c442e38a4e4282152c71d051f3d042a342778676444a132c4d9069d098e1d18c9484c30cec0b44105863e0d2a07dc3ef1b290306275916c816f16dc3359008811b0f344074071851a3792021c5670ada188a01fc6bd20e900ee17e85ef09fa1c12011c58d0e123eda010c57f0075007e1e3895c802f144492a40158cba0982000c0150f4a0b4c1708001002e0ef491c40178042007c00b8c04803f49dc00a4017800200543d282d305c21a8c138848b0045000601080150b2e005c37c86f7003e3e24000803f1806010c42087c0808700fc01080150f4a0994602800124d2007c2df8c090af21a44121886310fa1abc2388022807f000400a9269003e1be437b85971f121e941328599048600e400b9141077a01347038471007e308c61a8c2f0aee1bf432e85cb1f32157a01fc015077a3c8c1f1803922820004934801f0b7e166408481cd002e010c001803f0aee17e443285ca8087005c00a87a504ca00e48a083bd009a3c8c1f180010212073437a8fef016d000600a9269003e16d4000401f802a1e9413282e3003e000403883bd009a3c8c1f18043026a005493485990212073400b8ac70f4e2b048cd86fd0aee172c432855c808700543d28265011a007c0008071009a0ef417182a7004249a41ae80430b860df493e81b117462e945d686550181010e00a801f00020b8c02180150f4a099400f800100e219dc02683bd002e03ec3798bad174e1bf432e8a5c81f7007c0d88000803f00541e180ad0549000600a87a502123b542cb867b0042090c0e68bfb16522b841de801f1e46381c1f184710001023600a85970cf61e94132802124d2042417382db0b7a16c476a8ab7011a2fec5948be715c20ef40828e06811b005417192690b6e01c402680150f4a099407d808d184630d437e8c2e811b00541de8f230f4a099408481cd002e1bd407d808d14c503ee00a83bd002e1bcc530408d87c6023405bcc3b185a15e423a408d8cb21ce452d844f14b101c600a802117360a941e281b1156101a621284231621008e42d8c2a8043005421a885b002a00842628c2a804310d41528015802e01c401080150b56008c03482110b823bec0308bd304f2165443c820d071e124c254808d016e2f6c2138afa816f331c3ff8efd1106218c05b8c2f084e2c4a05bc0b7084e30c42ce8fe6816f2104588406f884e2c1a034c023002a16ac0108071086a03ec00b806917aa2e7c00e857f07d60d9c3ff81ad177a1b0460c80b7182a02342d3806e816f1be437b86f30dea16e42b98ee50cea254437e8c1e811b2c1c2138c1480df2f542bf806f182a17743b6869124fe306a037c21524d901a601087bd00e2008c00a8021002e331c77e88630362347c2ce927f1751008e00a85ab004201a46088023008706c45d1402380d2005401181a11845008e0348bd900e200542d58c110cb601bc5d18bd30b2a309c0308efb0b82084402183ed15ca00c400b81e9030e0e3c12184ab0952410c131802280df01a400a85ab182206c4010404380e210d407d8561002a16ac038843501f60fc4010801d00e23db477e88630af600540108071086a03ec00b81b1051e2e8c93f806110f2000c611859d0cb6172a00ac071086a03ec00a8043051e2faa021c015179e010c5f380710042005c37c86f5198e3bf40d88863172e121c4208bee8087008400a8bcf003a01c400b858b00862fac2bf83eb06ce200c435806f039a02341b48bee811b195c806406f802a2f3c038804317d60fac010801d002e15fc1b387ff0b161be437b8ff10ae616d41dd8b9717e606b41328bb4808700542d58bcf0b1601c421a80fb002e1be437b86f503e60d142258ad90cf22fbc1f68bf70ae616c42e6913b17e9008601080150b562ab479d81cd179e162c038843501f6005c37c86f5051e2fb45f58ad90afe0fac01d880310d6010c32886570769010e37c86f7201a02dc5f7402180e2005437c86f500862f3c5568be70af600ac0348beb07d6197c2148ad9004226ec401886b0f1a09dc037818d030e159c0e6808d201a01cc5f78aff042a193a13bc01500d22fac029926704ed01be37b82d30de60b840378135098a04c4805427780e200545e7801704ed065e2138afe808701c421a80fb032e0d941478ab88047010c0114429805601c421a80fb09be10a2034c071086a01a22b0c28f17b10fc61478c10832f005c0cb83b9128d0d961dc8e0a832f065c03880170df21bdc55a8abd155215dc32f85b907d615cc2ca8ac10ac22a241f88d1f10c6218477e888317060d9454885f70ac6160455081e90d92098c0d78aa48b0316e477d806104f20e3c24984a90dae2b0a1f8c3f11569158632f857713763bf443185cb07e3168455081a180c221e20cbc071002e065c55a8aa90b36) (ReplayFast.packedGroup 6 0x73e0e881ce94e70c1c8644a6f867a4642536c52d1f4929a68fc8bd694cf0b7c6b14a6382e647c2530c1732219074e15e81d294bf0ca475f43ad80020eb252ec54123f9296e0008d468f0314f479f87811029296629e88150e5d295e29e8a55860e0ccc36bc74f10321b5a416c3131dba187404e8f911d1e2f32266c74b2139132e0788f90857f0c6c26584cd08621f5c41682bf18010d2e1a5854a8ccf199c42745e18e9a1782529c1930c6e1b447104a4f8de64712517c33d05d128b618e8ed117d1282e154823304a9282676d8d7a940f0bc474e49f7863e1d0491849f58a721cc24f3c46f1f3d279605786310876341a4f1c4410c65274e39c8af893770bc48004895837a18c444a87fc93731d14928457588c215d24c1c6d11d49260629c90fe92bb146c92649438a4e1c7a493c74d16c1157628f855c912f1cdc5d748858c6e02bc85e488382e246e2226c44d1bad21fe38f86570a99036e08080da90fb04ec29983d51abd21ee3b38efe8fd31fa415d486f8bfe21bc39884d909ca3bfc16785e890df0b2c16b8eff09ba17a2436cc211e71219e36f878890cb0aa48e54861887641da42dc63f0e65212e21e84411289212693288ed11e217b447a40a1801a001c05048419592057a138c237056609c226ac3f509aa11e2219c37f086520e633387a08f0307243c0482f9d6a3d8240fc5871e092066273872e90270c142898f8510260d3a40bc52305c9205636f86db0ae51fa67ab854a883f1bc420f84230fd2229438d4813a25600bc5bc481185e6424c1a6457f8e8215fa404d03908f5201629c875506661cba3c4c53d0e55199e7598f608bc314e4288872f09ce1cc22bfc31f151d15d628280dd0afd03262d8869d0ae500be03a802f019113c6288853b06260d3c7c29123112205a403a80c889cf16dc7aa8efe8753016c1c4435d86561cdc84142e589f2152a170d15d153628b20cbc5291b9a1522034c5bb041e01c40cf40518dd631b4372404d80663b2c1bd85930e2900a62f08f92803701a40148197128e0b9400d806900523c4c170804d00a10b8616d82e100a604ac1ae42e5803600a478985c505ca13c417084ed041a01342ba8053234e04c44a3807f09ce0ea22bac051128d139e095802d1bbd0fbe23083a78a06428a1bec02d06e90d766f5829f03390a8e4498eaf20bd065e00082a3032e2dda151c001036a06bc5b94291855246da0cbc1b503562e4a037d027011500a61f7802880cb0e6c4a3402980022e140348bbd005206cc55a402982562d7c00d8069009a2fec0008b85177a13c416984df05c201943408675182201bc8138029005a009c1368b29069e2f542098ae1049605241f5898280df30540378bfa80cb01a400d804d09ce0b6c0b48947032e2f540168bfb00022e145de82d309be0b84098826d16520d3c125806517ce409c2ba4065968601945de82db0de61bd4170837d05460e9c60d829f102e206413f8eaf1d7226e45058a071412260486b865715b5065e5a18001170a2ef416982db05c20d741d482a30262306c14f826d165209fc125890a80d3006c148894707de01a40008197170a2e7c09a81a91569065e034819717360e9409a8aa0832f00040cb81ab0091065e1d28135000206ac54e4069803601a433a878880d30fbc789806917f630542118be680d33c4c000806900922f8c60181b71562201433340699e2601a40cb800108462e2c0db8abc832f000427884e709be13b455681b716f901a64028069032e2fba402c0531bd2212a1d4d27107510fbe67c801b8036204c60f8811100a2b1a00dc813183e0fbc0008b8f003616d45d681a91011204e1f78001171e06dc4044811826a0fba404c135158d1be61ce894687df2f2c0008b8f07de06cc56343ef87de2f2c0008b8f05ca13c416984df05c21be48a781a7166e09b45d6824b234e014c5958aeb1fba30b40fa841b13a62f821f7c001229e20245e58001171e20448d38b2b07dd20265e58001171e2024408c1a71759202660682db05c237d44048c1f07322fdc0959134901330d46068807084e2c5a37cc001171e1be45e581b3034e2b1c5d6802911151be60008b8f0df21bdc0978ac7036e06a460f8bad0b6a15cc2c48805901e2f8460688038742251a1f7cc2d181a00045c782e509e20b4c26f841915d607d41f781d113c51ec619987b0900305f40eb47ff94da1d04519429d8d2a0a723e0c2af05751ef682f8eb11ec11eee1599042892f125c3f547ad85da0d221dfc33702260acc1df471d906e207a025c52d0de2118427c8547109e3abc41d871d0e36126c161804a8f4f21149138766820b13fc56f8f5702091e9631b90868f3b0bcc36147998a721caa082c2f102091e3626f84e70ab51e1e2a086d68edb1cf43b646cd865a1b323bbc2b11e4d1dd62938bae8edb0ca44084295852a3eca36bc74f1ea51b5639c90a88d9b0ac41df46c19d9e06a40db8e1c876b0ed46b946af86661cb2348d06f007519e62f88bb68cdf0e641d28c888ccf10ac58146618e8248a232fce4b1cca0e5c655465ba3be435a1f6c3ed07d6330a32ccf1f0e5d193e18e917c8c9712f47ae8fe08c8f36446608daa8c8b44445c8463985f61dda319c4ff05e24982313c4fd05e6498230fd259088e250a301c39d191517e60b9926086973d5c1a545f7887215322e3c5c71ec1)) (q (ReplayFast.packedGroup 6 0x42b231dc63b10dd1e6e371885a8f2f16c42c2c5850ba5161e189879b15de1e5c2ae406b80d621cc04cc0930132004a273c72309cd16162c3858515291fee0aa82cb22251ede15484b08f3700dc67d909715291e5e7658a948f0718f443343cd8a4a0f3208ec85b0ed103ae236811d01d6244a1d5cd4907551dbe19d8fd502c91cae27e87470a95123e28b8a5486f715041e5404d8626147c026855d006e123c1bd858f15290eae19883ab130d1c767f4887321e600bc6774717837a1f5a240c5530a26261c778813f0dea0fec03c848087eb0fd438e84788ddb113c2ad46e7881244a438646d7a1ae109c59743dd87ba15ca360ccef0fda2972347d0f50e9a43c233dc6bd1db919a6019864c86ef0e1c1c48567000e0dda313c751070e4194313465d8d523e02313c63d0f3117fe3a88513206204fc29c86f5124e42ac43991190b1a17fc33480291d6e1e6213cc71704f2189a32ac6e90031189e37486d10031178611b82b3174111de41984768b9714ec289855a8b5f1d6c1838331225604b41ad45a18efe193a2cfcd3907e9166e2f68ada8b2f0ce42f04071a112165c3a380708b2f42242cb8a4a82db3f540b645978e7229322c8ce31196606b470e457d8c261d2c855457b8c0a15ca258c2f3181e431a113c05b1e5103ee07d8226890716c42e986eb0f6e1b9c34384b10e6111ee28884091dfe1c34165830d0b261bb47444409881247e2212c31b1eb510762f5873521550fb617789f687970ccc183851b0dad055e1878156876f070410d43b38ff220ac3f98eaf063e1cfc29384fd10fe023a1d7c881045d0eb63478710875713640b442d98a363b1a137c3291d790496137812504e50b0634391ba857f31bc15f8e17035232b215fc1b7035631e2146c30d0d890a2e4178f2484cb17bc132427d888218c405782bf14c5099622084fd10e9097e1768a2c84af0b642748730844f0fb465f40fb8c8e0fb407d41ed98e6383c6f081a9190d07366dd81ab1af9072e0d38e1c834338c470781ab1bc1067e3608ecf1ba606c4702418b8e8e189a097c4fd20de2e22070c53b13023b5a056c33d13e9023e27e8747102101c63a0896e80d3146c38a4061a11637ec395401d863e1fec8414019803236640568db9003a0e441ca839f074636946d88c631e26023c504402184ca05a200ec0210006018400e8c6280c301a46bd80ad1b722da45b581b9036e362c12f8d70803b0084001801d00c20f2a034c0ad00d236e2030c0ad1b7201846bd8069836206ac6318ae31ae101860568db916d22dac034825f1bea35c40db8c62804302b46dc80211af606c40d780e118c5008600e80ad1b7201a40108d71036e0732010c01d00d200646cc80ad1b7215ec5b4806110f236fc2cd8653075a00c46628cbd004101a60568db91b162a6454d4061815a36e45b48b6b001a001c02c805300c233a46318da50372362c1d9807103be01a2038c3b3030e062c12b85670ad21b1c0cf81cb00e1007600c8d99015a36e42bd8b6916d604bc631801d037206c40db8d8b1af635c40d0825f000607b42e588631dfa107401083e3198a00c40f480a3075907b65b58b69015a36e40dc8d8b036235ec0db8d7104be000c32e86531b8a36fc43c820f2116001c113828b051a0ecc0f6425f8b2207ac3c181890012001c12f825710161b1c2b681cb00e206720d0c0ad034236e2097c0ad1b7204bc6bd8dd91ae204d40da8d8a825f02b46dc81af01c304d46c540ad81c235ec0568d71025e069c6c5412f839a03846bd847b015b162c1db8da50b1602b45528db081c302b46d880e11e66084413e8ce881c303846d8820f084e36fa070c80719d100660978db90032318c1608da5111a007c0708ce8825f04bc00c83c518c50b0600c8c630f360ebc0978db88033006416087e71b710b060d88d7b058236942418db1084a33a402c83aa89070ef4097447b835235c21d5c3ab10f236fa1d5c2c11b4a04bc1de847a85830eac097c0190906362c01c8d71036e04bc63140398b2e19ea00cc0191b7200e46c582c1090706e40d78c6319ea35ea160c0391b1600646dc83c5153506862cf81a11b4900e65b48b6b058235ec2418d710072165c1d98a8d075a062c6d2805903be33a4034c06901c1120e09a8c63003206dc6dc42c1803236e40d881cd826a318a0d0c5a10b3635ec0d08dbe803300640e68db119d23fec13ec4251b4907361e18ce90d12162413e876f1b7e10ac6d240e1885636fa00ccd1d0906015c02780591a82318c6bd80c300322a846b880070582090c3c881cd0f06000c1e18fe519f2381c79185af1b86371423883e31b7e15f432a80e1201a21ac3cb4483953a35c401c83c31c0e3c8c24187831aea1e442ec8689043e40f405d4a9d953a201c6bd4aa1911a2a82552c4230f6e36fa446c04f11192a7654e8aa18352318a54ec04f078a40ba54dc1b918c52a666fa83cb9b7e0ee41e58da508f7108c6d844018a0a037423d407980f210047a2448da1e612344934a95862648aa434c2b50dd1101e1bb8379080e0ff423e84f48b5f16bc2c5886895230c7c29391bc951f0bc47b247cf86421f3a226c51508992a360008f1a84c70e7c13147758e7a1dd2437c74b10dd216e19e885a8eef0cb43bb4a898e7e46ca01fc30d007d101628d92448053101401446098c12304a01dc7430075) (ReplayFast.packedGroup 6 0x243e2208916917730943c046078c0e1e6e21e89468c9310f445d461f887a243a303c9190022231425d802f0a9e179e42887a32372255a2ddc53d0f35165627c89a28b0f13f427f8996896313fc27c899288eb0e546d3446d89d6481a0f2ca1703ca29da1b4c68b06d111ae29391f487470de474d439d89fe13ec4ce4397895a3fa2145c9572372231211dc2f113ed07968dc89b082b3214442b877f0bcd043e771896a81db03b4087839508e9043e6cf83a318b103b66c78d93073a315a04ec46d012a004a008c4bb163614f407687ef1ec619d458d80ed0bc2046c19c8f630dc614f43f786f5061e04fc01785430ed2147c30384bf1096116c2c3809d0022043c32481c10c8e15cc5658a950b2a2f346148b23159d043e08d85bb054204cc1a740ed9636121c01780ed0afa087c46f893d12d60a2c48240ed81da43dc25f823a81db2c6c01780ed0afa2bcc25840ed897e2c6c243853d0dea0c3c09f802f0a86116c0ac851f0b0e181c04e921b002203b47d48727165503b609f802f1636121c0ac86070a7a147c37a854308b6161c04e80111096043c187861f09ea11ac1208727017a079439982d700fe0e5c07647278dea070451741e58c0e1bd4187813f0c92446454a8b610e4e079230fc3e1038601f403f409d813a187420b415995e62c34294854b16022142076c30f00262b3c0768158896324b449e8957123212c44b5423b8a863a8c30f802f0ed208ea586c8d3161a2382596c2af055a242a595c93d11be2414530c0af14c12ca621c8950964b0c3c1a74b178a5247ba087c119021e2c5a591c4f5072f43cc29e8d91097e04cc25184a10262360c6ce8c5b072e283c3f791db1f1e0a82303c6071cfe2a522f2c5e500fa0f8211dc23b1b652c8654586751a4928365068a4b0d5228e258dc96d127a3a8c0178b1b163f13ec4a74b1b863e421c4938637120a2c6610f8964962f2b3c4394b138f7a2412588c68b07a12c3646c88d10962233a585c43912952c1e49b893f17122432581c439129d2c0675c896b15ff24645c4895695f7255c4b586a912312bde1c9894688db11b40094af389fa13e44ac4aad955a1642577c001225d180e65082630c0638e24f9c31f065227ca0b6c33b02d911b67ca8d4a802300442368f9e905b087c416429185da0a42567c091159d186630c86c495d308f452749e596c22a54309876689630aa435484b088bb237c0abc171118900be017817102ae231211dc4bf08b9055e11d821d02ad00be01788de8ff705cc49e423b84761cd40ab8223027a114e4b5874312c90b564e7874313990a6e4b6873912d508ee0ab8ea3061e00bc2a1825d0bd21fec76190f701de0adc80a90d109b613640488013097e046409b804f00a6015414d84b523d20b5411d90e51f42088c229890511be253c4f289648ff724140ab87fb20fa25b401788df1d460ae44a747fb82ae09744ab896b12321fec7518551005e237c294812e8ff7088c0ab45db8872254a151c2a317110ae619380af14b9055e017811f927a03ae0b988de812f149421c812e805f050429f812115d20c3c75180eb0676070475d8169016600bc08f809701f205440ab803509be07d4174821f20563c82075cb3b01d507a60f4896f0e8625a20f4c7390e7a259a03fc09100fe13740ab40eba2260b545748297222a04543fd8487061e048429f8aef057203ac87b8ec301de434426d80910026016c25a85db03d209d2577d11305aa445408a8ae9061e2bdc11691150242438c57484870a861fec29f8aef0ec621cc0f48fb10d0e013c6334aef8a862bb45778af312592bde077813704da12fc6e34af392d624f448289571d8a2462577c1410a3e21cc8558b61005218648304aeb82ea24f2574cb3b15cb24f4570c17511892b7661086988b031d5c2c04ad9824e4112278c33b09e12b5e7b591c295a70bbc7b24acf812e004a566c4ff07d91a6e34d9032959718643038572959318c443045e785e6179c8994ac786760704187829700421dbc7ea8d4922be3aea010c10b01ca0082561c2f702992b062279072957b0b2c8124ab78f1e172a14bc30f052d21367de884c956b3b845c443ab81220eaa558c75321f92ab60dc8c7c95530d94554913083bf077c0f382e89553162c7bc4aa58ade15c43248d248bd303b404b9262839307242f446478dee3cb207dc0fb0c8d16a631a871b0b5210b2550cfd5232d2a76119828484cb0bf413240519e0e014254dc2f90b9d2a6619f86f302820c1c3c3874f169e085c8018a8a952708dc8d14a8d846e2a1a0ced0e3033a01744944a63a32e004a240d0571de2144c09f86f50a720fec4028ff300f2120486184f4805f43cc017887294bb18dc21c906294b3147c2b04a558a6618c40578f611d822182516c52708720f547b080af0c6e41b2504c50f089e2a4a4fac31f05de3a9c82f4661887218dc3304927888218b433049138882497a446c327088202bc8b4487f8a6a0cac176834d0fe63abc38f8eb3165e109c0c545bd909e2c9a1d9c3b322e1168e3a585a2871f16f41c744658a7a119428b86f30e1a3bfc35c82cb05a22964892873090eb164c1b9486f8a2e3d7c386438f871e3c2402d840e90d7145c388870d059a185c3028c2110da3e6c612486785e205bc081852f1081218e19c86dd0e65204623586a0901705bc7b04807977e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a425afc8ab105615442a3459d9d6a0bbc2ce49ab935626c22a4c5510a912d661bf8a188b8f10e42e34b4d860e2ac426c8b4c87cb224c1f28898969b18ec3a58add0c163bfa5a5c4390bf12d262a0833f202233ba5a3c2b11bd92d0e4278eb300c12cfe3a585a50c762a2c05385b72235025621c8094967b087449e4b018f462c0259cc5b700a12cde0e38a7a96671b444964927924e24aa0e9c1d30ee12cc6514877511f12cbe57c892c86c3417c48240c7818e0d8251fca3f143d2cae21c847496471fcc8be4b1b85de0bb44734b0d88b23a022b1c8490ac52c0642885f6955b2ab44e849df93e21d044ef49ed93e21cf44f64aef8c9e24f2569c31f22f929ee19a8f8a81c7150c0718a7b0e922a0a132c63104c92256190889483fb0c840fe4acb837a0c9c1ea863121991fc627d882b0fe242d2556c73d139926ae39e89aa8e73232439c88c6954f149c147871a831b3acc0c645ad8a5216b2535c6371b5929a60de905294bb0ca437891dc945f147c52b4a2189fa29aa500c7531ec527de292854a932f259c85488f0932725bc85488f692eb1d0c4b649459ec225d2489d147116523f631689028bef14942fb48ed8e6e4782235c74108d51d0e1948a5c8cc313ec330427d82e609f2132c74304c9219e1918866803b1cfc00e40e1867e03822fbc4fb0bed14fe21c853e91ab099c57748a18a4a244a13cc49304f104160828d4490cb00444af441f8a62107a0e7c6ef039d210618e884090631d145ba463382e218ca406c31323b1062e0b9818a8fdf0c4430987148edb13e4569470f86360c744db46a1802223b226dc74b0c760c34307911b09b61c3c305911d102a1a82371c74714d50d2e27f82f10695183e186911b0e210d8e21c8a3286c30d8c1b0860e811f0c6c0474685944242a44eb4095864e0252047c5f5011d186e18d917c88c7118c41845e790a21e8c8fd455d861a1aec38744b585de3dda247c1bd22ed11d6147905e806b0044115402f831e00d4018855c8023004410e802e876b14f43f786e3076900be0088223005d0c9648480af11c5073605b88de838b0c94342418d901a242205bc0af120901867b08904805f12ec03080110c362cec017876d0bce22040f484bf1345018630d8011060600bc37a853d06661cbc398806121ca1b6c05b84750ad2071489e818d091e1b14387418da1ca3d7422984b5039a002c0c68d728c3700bc0088b3b0e6a264c008874f167600bc25f861a84770d6411d461b8a861764425845b0c362a9c6d445c1865a1702030c53d1ec6018242ec96d0e7a2592406cf6111c51db69278ea324351a1619488f88ce718bc1dd46099f5231aa2f3c5510ce618242f3876d145a2532339c8dd119a1db447146678882259230dc94511fa235444689488c13240c4668b411211179e4b488e314aa254a2e1c969088e254a2bfc6f32156147c2bf436d86da0f422c8ca010c6e2a0a2bfc3ad159514fe292907689730cb432344b5a1ca2db47d54475817e1e2c88144659dfe1c3c28b9118876b086415043a389b23f7a1cbc4fd09fe26ba0e5cfff039606bc88f41cb9ad6069c6bc41a18342072c0d781b51ba50e2e2c88aad190e06c4707431780920c5c0da81a71c250c5e71581ab1c11072e0e58e04847736a46c181af1aed070e759884f10b901fe0e1807e802300bc2a180110e6a0c5c5768f630706184c2d2857d08ca1a8c11d893d12ae24b4462886512310e0e49e874712d509563518254862f004413fc93d04271d244b2418387aa02bc18b4105820a1d243a38a80820b291c3a18a4a81c7293439e8a468023004449e409d88ea36ea04ac0af162d015e29f811502d9007e3338e9e8023015c10f809d00ae00bc0088dc11f463f4a008c02f0022015c04e84b916de2db46ff8105134618ac00f8fb51dce228400c8277246e25b449688c511be4244178827f01c5007e1f181c10612060c30d809b03ea025400f410580ae087c08240258a7a43f200fcd7307222dbc5b684930426083c7dd8d7d0706369c6b2880d1dfa00946cd81cd003e0ed204dc309013504161c5809d80ae087c04e85430ecd027602b84b90a86087c3b48997013a00440178057043e15fa04ec0571fd233bc2568b1c80af00442f3809d00ae00440178121074612fc88a811522fe350c87190271afa319414081ad116e0414498423b8b4a18ec3c1911a813b015c008924f072d015e1168011097200bc2a1823b0bfa015c3b185e7097e3b7435d86b50a36489c30a802f028214fc0909115022a02741d1917f21c61b2c32684b509d6481c34286730c12170c2b94057845a08ec008924f0972015c595423b8022493c25f89f7005e480c11d49f7890e2caa1cbcb2b072e2a2a4d1c54310963eb22f3d24f1655015e30a830919de3fa402b8fa70306179c590499391be2c4c4b6457f8aa2231431988de871700bc2a1838588b215446d9409d897e1854253838b070a0f7c05d809c8747493c2bf896c813b40541848f67013a0b5c04d438b8c2a15cc1c58609000e19cc1d1423ba49e25b411d924f13251c8e1b9859314d1179e39185e6932f3b7435d86b51175181e28d92088bcf182440a44b98c0e12e40178011123223144cb85e70a4a493c0178e9f0bee253c440895723721e844b28eaf043e1d2c482905f12d9265e462810f12ad264e45986611179) (ReplayFast.packedGroup 6 0x29b61938a53815e44da51ac9c30e8e273a4fcc09111bd038e23480e292e30c34266492989fe13e44b84895910e390a32dc5ef05fa196a01ac03512bd208e18e8f5889bf3b0c26f80ef027e0adc180832d046e077c6f647d5936e05cc4fc42e1808a0b840a5479d86661d3c8724633888e18ca34fc30d213919d627e879c8bd3229c3688779054902464828091123101fe2f4807f1a9224a218bc69f048107fe3458687062d06761c78cf11a4902460ce833f090e19d4048901f21ca088c677873512be148c054892d12ca064c220863103fe208c3ea477590a2205a33ac19d01220cfc8728cef01521c9480f854120521cd43a982650cea23cc4b5889512c9099646388b104ca230a33ac92f125609944744449909e214441d8eb9175622fc4aa88ef0ffa256220fc44924bd0246048893c854b13fc09c8461083e012a0cec091054a24f44b684ff033a0cc48728b3b12be148c39a89650eea22ac415849b8882151a0cec33121ca2cec4af82b70cea2a34374819d14a624b220fc41f0935286e36583bf147d0a9650d82a4904720ac4118ead0a8d286e46283311d86136481446858da2110455342a58a860a9403890f713290a964ca8a4d01de2eec26c87b921ee221c51a852706521a140088363147e0a92342c0ef177613643dc90f7110e43442938a3506c626bc88a895f0a8e213c4288eaf1d722be43428a1a93eb1b444c7444d85fa25ea1b5c515089a0dac7ec84eb16ea12424f7c735061a427442e49a18da211ae223846a884b1494178817509fe1092332c5270c5e17c433240e3861a038a4bac441134122ee3188e988d7705d41ee463d8a36187435d455d82ea48ba109c6d10882012a048c0911209038e35e884522e61d9a048c9190686150c048830d0aba1cd457680e30426029c2ef88c5129e2cfc31d863d02ea23cc88d91811765157604890f70aba2b8445d455da1ee25d42ae8ae121ee493c90689650a4a1096220842492eb43dc57089748abb0c3431d84db0e9615724bac8f313ea25b245dc01112be148c87b831b07ba231241fd24f07ba482c7b240e38e6a3d3c84e80e28b2b13fc2ca409186860e0c41f88bb110e43447618297012213646a4918302ce02a44ba894e91770d0c1c1888721a2020445d49afa2fe3eba45dc96b11e62ba44a7483f95c225ac1a1838306360bcc92785251ec91f0e24c8da68edb27bc3b68a748efb1d1c4d746e18da22be441f8baa8dbb20ac40b46c9910e487c86843dd89fe2a3a0e7c2f5064e073a10bc1410dea0cfc0538a8b19de085c7f442498a161bbc17a808907ba42a4449889d020e1df4124436f8dc21b74896836e8d730c9c83f43dd8bea02248c590a885071b2435c4247836233b2122c23303262fa40818282839f06f42f786ef048e09140e78e1e848f1bbc3e18247231e07521b7c4171e560dbc1ee41af835e31c470181b11ba121ee16680d490df002c003812290db083c8ad4217842e474a435c66b0d02029a0d7c1af035606dc63d41af9c3206a465741a790d606bc0da81a71c2d06be70081af1b9d21ae7168ddb03563832414c82910d606bc0dc8c7890d7385c0d68cac905338b464281b11c1920666c38c5f036635b240ac5b70ae5095e27084e91032095a408c32b10511f7e0658ecc8e5b0bd40de87de88d318443a5863b099a21bc165863d0e5a16c434640e9847a03a423447778e9618ec54580a70b6e21ba307c74b0c762d9430745d3865243ba158c2b1046e48442e9914d0b621dda3c0c2fb21c11c9654c8cee8d6b1ad443586050c2e1acc612886c8d770c3443d46b996a2420420d4433887e10ca35acc0710d621bc35c864310d9181e20b841906e20f7c00944e789ce181430b88bb102a1ad440844e78a3648b460386070d76190c3c04403880a146c37986410c86139c61291e31ebe119c7cd872500d2124416f84029153185c30347f7837a186c3fb91b0805f0c4c28f90af005d094682880dd04a112b625681368fc718ec34c90fd09b23d32164c3d515950a1611986f120d20b2438c87e305091f7e31b8a6c883b06f43ef87db0f921fd40ec841d09691e0e91a814e8e030cdc543460f8c761d2c4378f5f0c162ddc88e459d8b3a3d822aec14119de0cfc54580a7203a2ce226dc74b0f06136a29ac63b0e96183c7e086e10ab90b1e30586c4851314d419481030da21c0414488a9058e419a5c0c31f23991c263848fd096fb08cc15490ea83e308dc0f8480b81024342356c16f0d5a202a403c80707f1037e22280de81cf039c079801296f7147c76190a7215639bc5b04b779842379a5bac0d720b906060c0801290fb10dc43e4b7389121c32574c5f515d242a238bc637015e1c5a3c5c1bd0a6a1e2a574cbf911352b2e29591008cb718bc32d48298c5e0f5421d88288f1718dc057826e89471cc43978cb70b6e1e2c37584a3224d20a605788288f9f10ec2998aca868f1f3c3f9831b055a0d1a519c2cf038e3d42433d11d1dfd15de28485f101122e4482685768fcb0aa4433472783820cd45744481900a14e41fd86f5027e144c77884811fe601e488442e181860b82371c13f061e1c9a34ec6e31465188e77591930dd61a5434e900f05d2078c31141fd8fca07f2307c74b0c76183c5b2c56716c92dae2f7803b16d33ef4400455d8dba308488e855c96cb18f443646918882)) (q (ReplayFast.packedGroup 6 0x49c17581c90476131414a91950d0e05dc34c423b80560bac43782950d0e1e4434c881f04e507260a58051024e0bac31f86f5046e0724185823b1f7e44c45bf885b09c61364274849104d21b1a185c543061613220e4c63f232a1a1c33e90fd15ba13940e4430b9f7e44c40848b7f20322c4479c42eb8a7a12b442d42959f7e44c402e81230346002c81f423b891218e207dc0fb129d052e186874b0d321f8c2df85b10715014631f802b22de04dc0a5823b0d0e1a2433e87e721fa3e8c6c68d431b660e8c4af91ed020601441b1423b8dea3efc133825922621754363414b81de03dc4d280d70dea00ac11b87731f66149407382050a96051453d885105d61e8c0a589950d8625ca0c2c237052a1eea028c675145500ae015805100af04ac7f4405180561504028833b0a8633bc84c805721ee0c2c0aa84870f721b24634811c80af00ac80f854300a200ac11d811d19de02d405980e70a820cec84c81e900ae09cc34a81850dd6433c633418599de07a42a1811d0a820cec84c84bf0dbe3f2463340578a860144015823b023a150419d80571dd606141608f78830b01440158cef02123dc411d818520f61a2c340841720b627dc42888570f461dfc8fd897d069a0c64496436d89920da41e841858a860144015823b19de07a42a0833b21321da41c540578056150c028823b023a015c25d86db0dbe06144d28c250ae6378c05387690c0227dc42888570f461dfc8fd8aa3125904762a0811d151508ee028802b01ab1ac4117402b867608ec11b8113077e0acc3b98fb30336444c3dc911709c602cc073813701aa1dbc015878504e503b67df913102123bec0764057a02a015a11dc33b22261ce2028c2b715262cec19d83010442050439e854124a61c946778fe9042a081c106805f1a4a014477591930b6218842a185870016002487282b70a8601b411d8aa9162a116a036c435109601b41b6473d96761ce64af85c1925a09e44b642b9803234f424c8d9c8417262415c89d683632db40dc81b1036e36346be8d7304161702356c6430dbe1ec2350c5670ad222a233cc45b10964852332c20f14dd0666106819914c510ae6d3842b1b8118e6084848b04e517863ee88508183030424840fd86e203f48c391a48b83081452d44db82ca05a47dc9072879741cc01983a2868f017479a42e580ba068a16ac2e50a9613fc4cc42b985f613fc0a54265902e2abc4ba854e843311044aa41e9843242ec7b7405f80be06720c6d1f30f0a1b3204ac3010b8101c63a78844806b257c01a89050122099404a807113f245bc047829b06020adc8b781710022023c15c8183864e04ec46488f701de43440de808109b5023e0b890f7118901c60c18171064e04ec15b83010022063416a90f701de43440f48081011e25a44b388f10de201c216ac9ab118622c433288c8831b231415b8b8708a60044193813b060203bc8688081011e259c47886ef00e306f4038408f8022063404788f2831b00443e788f483070adc008818311ba06345c382d511c222bc2cd889b11961f243c0418d955a23742239237119619e44714183a1a2020487b80110305025601a8265068e241404888df031a0f2c14d890509f6024404a88de80e301c485444db92de264c377807185fa17d403843cb8a7a2aec31585ac831b237c87b84db145a004446489f1172206343d04347806a0994482834707960044229834521ee26ac4f6856390722e421e5c905068e1ffc13243458e6a0d121a3c265120a02441a38011115e232c31c88dc868f099487b886507c618942a184390ac5099601a890513f20d1c132894f22de05c4443924b0e7205c4443916f0bc109960b882650e6a439419986ad110e26aa132c17104ca1a844ce90f707951a8644381710bc30044464878b116109960b882b7170e09941e5c94d12a222f4350880b011d099615b8b8702e2221c0088264868f27e401a89050bc20f2c1a3894f24960a6a1a3c34707951ab64a6873d12a50f2e4a783cb13de07a21e5c53d0796114a2f0c5e1120a27e401a916f147517864fc89050bc21ab43a384bb13351d1e00f894c8d5b00d44fc89050bc21ab425d87bd003e2592356c9050a7a0f2c00882650d3b14a40e180608bc3004444390f70c4a150c2c3c5510ac515e621e8948868f004429e8abb0c5615e447942e1920a0c9c05b913683b7149c21e84748307238446e88cb011f06f4426803a80e3224c44d81070f9208c481b81da806b257c2c38035120a150c047893d0d3a1cd43a382e1112a1ab4038877d0bc20bc4515853d02e602bc21c81830d960d1a356c74109b626c443284db0d5a277a44ad0f707051a76047893d120a225434e483f8a5220fa44ac1730fff13ec04a469d8b0e253a170c69d09b61ffa0a8c2ff0a5244dc0ee854b1dea0b82047c035012222540478741146a136c4e8408f912a161c01a89050122023c0ba89a712e62724008830b01de05440408ae91365023e0488905006a161c44a89a70022272404789b2934f273c87b920109b6272433089d0912b02444e1458792be00d42c387350d3e0e0a2c3c091112a241401a89f90b0e269c5368a9f072e2982536caf314c120be417861a934f136c51d47bd89fe13e43de89a694771ef44b6458793f224142c387bd1499161e4fc8035120a136c51d8a9f0b0e29b251dc4db1476) (ReplayFast.packedGroup 6 0x2be4455882b0a8e10d40bd80e31c6e0ab449e40e3867604b409a8165030619f47fc820d14b6067a01fc24300be00ac72180910a860c3407182b3022600fc07340e380be046401580fd0486390c048833b2226257c07b802b00be03f429182431c86024419d8543026e2be4455882b0a8e10d40bd86110306038c0808162830705a41e584da82f72b841b1416395f2229c3bc8bab12ad04de48f8175116d039e19d911302ca02cc05a80e7026e13248cf82391629057e1598a928233017c11740fd919205d44a040f7943605d44fa40df8882259a036c8f712d21a444b7405f8602090c15b80df008a0cc404891650442017a01dc95f11e600ec4b488c30a4624ac4aa85e913a500ee4af803b113a20ac291849a80bf090c0488a932226050437d85430ebe150467792531fd20854103810100be349478383511dd6120c310806d153e3c14364406d80da1bec4af852311e603dc17e86fb0a8e214475c923f0e0a1a8c07e926481ef1b2c29184490a8d01b6036855081bf0adc121804506620244889895f1526037c5c3896a81bf08844b2892d12da3f4c34240c792ca24b4109896c808b011446f40ab91d223dc74988f0811f040c23086ef0a5204ec22385ed0a8e1fc46af884f10a222741ec83d71d6620ec40e8be51eea058c5d5849d01be0fdc15e86a5081a1b4c02380c6808b00ac0b9893d008a02ac54f8956808b0adc05581f10156221c077926301460204047916f008a2124312813f08e20ccc15b86f501ee23cc17e870511361f240eb817b03b209cc8f9830103760ba47e381a3232a069a07bc04512d5023e04787fb0055023e02280ab0486150c0478035120a221c15b830101ee0464442892c82330adc0f840f7805605c40c189528157055c015408f856e0c041108119049901c608186e0808b023c015c045048600ac4fc4045830a2a7c0228397037101160228185153e01c48d485eb0d7a0c340158905064e04ec07b84cf09fe26544bd81bd0c360bbc3fb87f3020e05ec86a40458486061454f8071007e00ac482832708e200d429191370a960774055884f10a2215c0818eb30f461dfc0af861b1312082c91e80870089057e0c28a9f007e057c4bb407184860614038855f04ba00fc0158905006a493c193849303ba1e7c081867312610616121802b0122061446f41b38c3623ca0c2c185037241544d24185848600ac04881b3030a43dc4b941b3830a00ac48281b321ee06e427c84b1105e25e20dcc02b05c106ce015818521ee1e742ca8243006a241419381b3065a08dc15b85230122152c4278eb31ffa25120d9c59503ba040c4c7415f848600ac01a8905064e13fc0af4185848600ac048818511bd06c6081892c830b00ac34e415f83ba040c474404582c2057c02280c310bd05de5f4892e829713144d141299d7204a449787fd125504a64c8803b1451046e262884a80a3168442b402b823643dc028811b0de60c34094802b249e052c11088df0a52152c42788511d661e8c0bb895f118a23cc4b28b91129e139c5a0896c82ef2fa4496414ba49e052c294854b10ae1dfc57788f2825308dc15981288237046c479893d12d622841108964825303b48cf411b82362a7c0a5831d0a5219d43b6411b92fa493c361814a80a3014415b893d0296046c87b831d107d046e08d84bb0296014415b82a70251052e01588de82370144015811b21ee0adc4af82b3054e052c42284c12351052e2918177029612c42a5884f1d662fa450f414b8a460c740a582bb06961fe436e898c82ef24a42a588570efe0aec469411b80a20adc15982a70056257c46f811b1279052e5f48eb30bf504a6579893d0a521fa208dc523125a479c0818840823346743b140ed846e1dcc0a280e680a3014407681190a861ce425f85d90cf1046608c8051170e08ba08cc0ed00a200ac08c80f70976131409b85d9052904662a1805102960c04197835b0ebe04a4076802b023614f435684bf1552068c2ec820502323efc09b85d511a9046e2a184c902ee03cc08d87e707921e441b2820f229a401c77588191e7e0e8c424411b9f7e44c47e68259041e3bac08d4177826e0a5443792048297014411740ed80a20cd411b877301da1bcc186814501ce463411782b106b61c24898830d0de608dc0cd820f0d8e081427991aa81db08dc3b9833500a2150c117830105620d6c094875f028a039c09b827122f203b435b8c2522622dfc08dc6c709d23cfa076c237060245e419a91e920163c9c10185710972083c2748dc880a300ac0288221023606c487b8177020203b4422869f1b1a266c8f681dd06560c8c49840ed80560144110811b036243dc39c84bf09761a1c076814b246e0b520bbc13701e605dc63281851b1905de09b80f700560144110811b03620c3439c84bf0d0e3efc076826b029645cc0bb41b18a861d8c6328d8d036204dc0d681b91afa0d1c6dd41b181e606160dc81b31b761e446b9411b8a8608842fe8335046e1dcc0c2830d007e051407381371bda046c08484c903622db46328d8d0d8e06b46be41b18d0e1a2c1e88f0920323c9a0a2c145166d061602885430ec6363463285fd030a06b40d88d7d1b7608341078fc5085633aa0c2cd8d18ca2db409b818504ce06cc6b94177a43627da0a5c8570efe052c5518a30829726f44ec864f14310146015814b00a2))) (q (q (ReplayFast.packedGroup 6 0x1a2c5b94023808600ec7fb808104ba150c85387650046212404380ff129a265c08cc89b10422e7207fc03b214e2124312825d0a8603fc2238b0c81ff24d418f8b04810f00ec853884904ba150c3b286250b862c32021c023014a23144b288f3004615444a7854308b202242f88cd500863c5c7e98cd6804700ec011825d019208aa011c1210076009c2a1811904520ad48d18023059a0932011c7b909c6044c07491170a2a1dbc04380f506e203fc01184908233046449641218076150c572876702950466462803b098a13fc291884b0a8e213c7578af912d901ee1ef86f302823aec812807b1fae42fa07fc371238e0e8a055c175052101b61558720807f0bb4055403b807600fc243895f0a461c7403691eb01fe04845328119113a20ac585854682431c7453a4119a15227aa07fc03b007e01b438e80fe80db3fa4085833f0a82454c04c81270ed500fe4ab803f00da25b429384f9120a2cac4a7406d807e01b407fc0ff022b25ac04b894e81ff009c4738911079a246a036c03b21e6448c093806c807f00fc01d80c9012203de4b680f3920a0a8c4b540e78c6e23f201fc03b12da00fc064893d2496199c29384f901c711d4482403f8a4e03240488873010243cc06b890511e600fc31b81bd125a473c13740c982a601b40858aa11a9101b619d876f02d2039401084e310f5012e5ce8952807f06f417682a9083a12d450587f50d461f148628a948077255c025806d118a00ec01f809123721e8c3fa81b3120900fe462804b007e33bc01d80c881bf009c4ea40c9822a031c8dc87a30fea0a4415d82a7076a24b2025c03b12be205c42887a3004e23148dc8918807f255c01d804b019200fc8dc87a310a2205c4af806d967624f201fc06d0122038c06f803f0226445c04386cb0a4e257c40b8ef70549038e0138b3b121900fe013803f12bd037e013890c80db01b459d894080db009c03687a310a2205c4af40c9809625b418f85270d75031e013891880db46e448e404b809600ec27c88c9116618dc1dd404b84ee257c27c803b004e1704036899509f214942a58113222e1184427883b1d5e031c04386cb0e364794211804a810f0ad404340c789f214942a588510f460792043c20d054101b64bd803b0a4a152c42b877f15a625b201dc03b010e407c03688ef01920244063813902ea252c4928901126e06f4190872504922562064c06d11de021c01d80a50a86031c0ba894b161624dc044872518ee1164312884919a9031e45f806d810e3fa40808cef0152121c01d899b00da0244462817501ba257c2918461074e031c39280c912a101b60438fe9020233bc05484870076266c462817512be031c3928c7700d9031e29180c91269021e4ab803b1336231406380df12da2cec4af8091129e148c21c8086818f231401d899b01be038c01d899b118a037c11080c681c708842a880e281bf05d401380fd11d6243449a852720a21e8c42883630a8d032621c83d50a8e213c413883b0862426c5d540ab85522e02043c6f101ba118409c8547109e21443f587a3106a413c23c83e908ea27f202fc9f5136100ee2ca8957118a00ec243895f0a463fa40858101203e33bc2a081750272009c230808700be02ac5588753012245fc54580dd01fe1b2c1d38b35093e23d44978907107a08cc19087708157243449f80dd074d021e243895f127a1c94036c4610a4602ac01380f3121e41ba01dc95700762314013806d010e2cec4af8461123202ae06e83a712d500fe291891d007e242a043c1750272009c07e8b0711d624344f0893f0de2224c06e83a708c2257c0908277123e27cc53488fa80db05d4925893c8077255c1f188c50192009c0ba80e700da10d459d895f08c20cc406f803b0226060c2f58adb113220dc48786a9080101b659d895f004e148c2a388511d7203cc230883508021aac353812f11ea1e8c827808712ce037423c884f104e3abc036912115f202ac88b80a9009618b421983db06ce1b3c75440f39236245c3fe88e68157213c7578851025202aa073c0fd121a24ec49f8527088204ba064c8c50282009c379851b15d60cc418380e7222e044c07184350306181430b8ff905d208a411e884b02260ad418380b3041a42c458a82a10192319a071cb3b12be148c2a3884f1d5e038c08982b5222e083415086cb12ca3b7c4b640e7918a031c57540e392ca25b45d78904818f2cec063895e80bf0cfc7f485410dea050428d86b112ba3c5481a404594ba44fa01fc5e915f1009e01384f71d86493a013c2430a8604640138a9f01de3b0c868888709b2028c01f804501220cec88987b9033a4264071403f804e3b0c26c8243008a024419d9099004e43dc54f8243008a024444390d11d86136419d8ebb1f5e00c47e5805f0f72150c3b180a30d9247cc0d181ec804f046402f803f048600ac72180910676150484c82431c860244677901f0676444c929863f1a4a07a47758fe91e1203cc005854102d6150c07180e70a2a0da443582c10c0e2fb40138c6681cf090c721809119de407c83d863f1a4a07a47f48f0906d20b040739217098a47fa073c1ff02123cdc1e8860323fd038e31f8d251dd61ac4782827302123cdc160836c807f00ac121805f1c8602440af805f0056390c12180910676444c4af80fd01ee1ba42a1803f0ec6148c08c8583026e) (ReplayFast.packedGroup 6 0x231427c88830f46214474f40ff82fa17246b54051928e00c4013805111be246429480ff12d50146002814b006243cc43980d7010201440af924b129d057e46f884b02be14a427c8547109e3abc4b68fd321ad057e2a18a2f0991052e0188027118a0bec46f891901d313e406e80e8826f35a44a6411b91c205c446340f5919e05c445a40e98a5205c42f0854a81bf1184030d0a911261bbc6ea8060818303741f74005800a24f2043c1bd010d00ee17a817d01e9001600280c102e600ec2fb82ed063a05cc7ac403b8076037a002c03b000a27a2060c0c1007704640b9803b01d20c740b9917c81d31fe441585f680c31974854405189f6110c1af805110a2151c26984d107e9014640e883509a900ee4a78005927a23cc01d8005023214a407480510e56153c21a806108d2046a030c4c50af100ee0028119063a03a401d802700a204dc0a58af312d626e448c895712ca2bfc35488930f6e3acc49685bb00c1052e18984cd12ae259427c8e9e826f257c294854b102e153c5798313099a086206ac313099900160748119063a0bbc411896d000a03542a7410d85ce205a07fc43d025d03d6155825281d324f401880ea807700ec49e408784660aac3ca403b823223140ba8529007602a418e89bb02c1010e08680e8807700c4721804300760d8c29288b909fe179c2a6403b808600ec0188e43010e17dc4a7408789fe21443d19167244500ee01d8027249e2c6c5a588bc808724f407f80f50062390c4628119018e010c29484ff026e25ac0ac80870a9904de3a584bb0c1e04dc675895f015e1f9447c4043863a010c4ab41378c7e0cf4266895d0e96183c16786b30cca086a07fc93d11e6231408c831d0062390c4b68acd01aa2c8a07ac93d0062390c07f80f5023300c446f40ff8062390c01d88b111860bbc18e85290882493c7ad40f593c6259206aceb31d5e1b5a060c031136502ce19380af087a2c5a03dc4410bf1010e06e8a06807725cc018c023004e00c459d901f19de01ec673917f00761d4c54582171dd6063c1aa87530582068201dc0230062010c01d825d0e4a150c22c85510c4a029442480aba2ce335203dc02300623fa4085901f004e33bc19f86f5028246841ab8215040e3eac69240318086008c01d8cef006226bc7fb80431606010c01d84c5004601ec01884bb12be015c67780ab0166009c0a540b3a0b6148c2a3884f104e150c22a80a90a821bd40a08a8b1a4a18ac33687ed0bca02cc7978602816714fc528403180f6008c01d84bb0a820cfc84c8cef00ae010c37a81410a86047405980c11fee14643dc925306a200c477583e11d6e433c2df8c66818301ec01383150a86008c08e8cef067e1bd40a08fe9019e404a055c5430ed20a1c053407b804633bc02185410dea00ec0a0851700f618ec3a58777014e2a2c30585b70bca3ada03dc22b01aa008a021c02300863fa401d8515067e150437a81410a861314093807b1e2a409427a848508ce11f48258b4f211a19fc22d407b8046010c7f481270a820cfc01d84c5167633bc80f87250a2a009c2a18ab124a6116c1b88b1d06a23bac7db86210181010e01d80230a820cfc03d84bb008501ee7fb80c92049010e011833f0dea00ec0a0802700860c5408c843500f6046c0558137081e46fc8bf815f1f720dba055c023004e00ec021811900f6257c67784c5016602d47858fe90c92187c291811301ea03fc421877f015610f4499413780460cfc37a8141004e04da08cc119004601ec013804302970c540a58fe882bf464c7d48c7482970cfc37a8141026f033c80b412986e205b208cc0270046257c021807b249e148c01d8cef0a8e02cc05a884f1e1620ec7f480f58d96145408081131a92127c775837108be3edc248407b808601ea06dc113236901ee0118a8b0a862c843b44043804600ec022811b0046010c7f440458c221dda021c02300860e3c01d80270a86044c06791931dd6011428a833f0a821bd40a08f151dae3adc2db80a70e9601ea022c113008a1ac49298371067e15042a18057098a426422d8d831dd2180c50740458d62494c1b8854300ae13148ff845b1dd2180a021c0230076009c2a18a8b0e96349419f85411fd2407c08580431dae32dc120807a80872a2c3a58d250a2a494c321864101ea0dc47af8403098a1244385845b08d9008e01d80230976257a011c8f3004600ec8538043008a09742a187631fee028c0aa82cd0fc20b2c24984c508aa0e2406d8113222e45443b78fcb0066480c291894f0cbe211c4a440db8a861d8c24986e9125a1b449018e84809705a411982a901b50116021802300763fdc04090a711ee254c4c9896f113617d4410804a808700ec011825d01920892011c02300862c0a011c8f300860294011803b118a04a44b680c7008a253c044896b0daa17d408c40458272145c1108759060e439c7ae8683008a022466d41298a46231427f8043129e2bac32240459246011447f404391e6010c01d8087898a1e6a021c023008625b4043905f024308844824087a49e148c1474043927a009c4b6804315ca021c378924f0a46150c18f88c5027225ac3b18279125a24645488b231e86044c21082e3092e350a07fc43d1241021e49e924f07d9010e01d8023249e14543088ae5118a2abc42887a3247a02042e08113066e1ee40c184e50836)) (q (ReplayFast.packedGroup 6 0x21c08d802511c2493c00f40878076259a041c025000900ee012803584460012012c03b006a009404388de804b009401dc03b04fd0096012803580762b9a012c735006a00944af86990d9603640418971108a14d44968323020602bc2a28aab161502be496832302ad00d606c8905064e020c4b88535006a055c2a280ae82af1cd40418845243643dc0ad803b1c8606c40cb40d9870600ee06c803b10b903661a280828077036401d822113f10366041822102c243dc0ad924b02ae23140b880d882c30a6c0abd16f010502be2928183129d021e01d873520f60242041c9190077020c01d885c8107055c04183050e6a3d7401d829b215643cc4398a590bd6035c04080c711e5020e01d8ae7010e02bc04183070e6a3d7417a82210076241446281bd027205c446f9165054e25b40e28285125905663ec9058815f02bc0abc03b15cd02be11080ae826f017c4d440af8076150c04180af15da00ec1838735167645947ae895f10d2006406fcb3312d902be057803b01b325b448288df145a253a057c03b0106150c9258aec810700ec14d4077815e241a010c141061e454c14b80210c1100ee041827f0076036403b80df10ca1c9206fc735007603641bd83071516029c2db81410666020c37a84930c4501de80f803b8e6a036401d8077027a117203bc03b043a237c01d873501b2220403b894f14aa241203bc08312c900ee199873501b2050c18386f5048600ec06f845d0a3e2d84855834f10e6163406582e90bc601dc10486af0d2a097436240df860e1cd47ae403b81b21cd446f80df118a2d8451786a312be04dc49688f317d21ebc3ed803a826f1cd415a91d681bf237c06c808301be257c52b851b12ca23cc2bb894e81bf020c33380df09fe14a409b892d0646040c0cb413789fe495c27f81470e6a46e456189570d6a459a06fc905010625948a288f281b3114c041c0df0106021e11188f281071cd4041907b120a029c3158a8b0d96021c49681fd0365021e80f808391be020c0b880df04460ccc39a88f3118a475c11082b5120a02f405b90d9125a064c57880868107036404188df0e6a090c06f8157026e04820abc63b060e147c5b090ab04ba44643358f4d0d5d04de06f924b0486055c0ac813682af037c925873521a618ac2d6894e826f23149278f610f5e1e8c8b38ac281b3037c29280830e6a2d3492582b523ae088c48288df01b2060c45e40d9929e158c479408381be088446f813b026e149448280b7064e05843d987d30f5e037c39a82b523ae037c11188f3118a0bdc3d1924f029a020c0de92430f8a05f410081fb03aa169c0ca85dd01b225ac37785f30ee208d42b2413781be088446f813b125a08cc2928905064202dc0b087af026e23cc3b886ef12d504de46f818510c9037e49e83830e6a037c83d8a8b014e177c2db862b120a23140ba8137125a3d8c3078cef12be255c05491b90aea1e84351882712ba14fc4a741378c7608cc15481370d463d7c7778956826f0c6c4ae85a5129e2c2447940df870618ec39a88df02e606e44968f63026e183c4af895701be241487e8add02ae136430583130e1a2314351857481bf14a439a8f6103061ebc4a787a30b9a037a0dcc2a911be05cc39a81b912be219401288f30b3a24120dcc8df02e6097a0d9c2ab1539069e37886ef150906862f284f4831f0bd40be818e833f0d043ef408785ea021a0cec2cd247506161558184833305f44da418f84660aac1284185864e09120b1c1631499059e6a48166830713ec2e3415986661d6418385610c26169426c84650cb1054618e817109fe2abc0ac815082f70bdc4288c0b10ad05be18886130e9611940ab416b8c5e01b6119806c82b305bc0ac41658e6e196a076c2b301d9058e2498a3e820f0c3c083415f8e9210920abc74b0fc5000600081de82971d2413e414385a2095a09bc56d16c904660a18726806b090c01a40d381a60c5a087c74110fd041e09f857e81ff0ef437340f78a6216a2074c48d0bfd02ce3a6847a80c31bdc1d6402f877a101a002c8f3000a13140174051856a2842002c947023201440b884ff0a52001403080e901660482074c41f12c901864b580e900a20014017825d004e0c1c3ac924b0a2e42c405289191d420182074c96b005e145c0028307004e42c448c85d9023201440b880ff12c901860be8cca80a30014017825d118900be01788f280630bdc074402f92ae0014030802f004e01440188919026e0bd446f813b1712224c3778221120a06f41938107046624b450080f681bf220c4624061800a0184017895f0a46009c27c803112d624641f7812f01ae261c28e88df0276037c4a74061805e257c0188027123201841f780dd1189018608d810f118d014609b8051004e00140a58119027614a425f895f123201841f780d724c602045b54137805e25aa030c4f908c20fbc09780d700c204da035c953112e23fa017c005004e00bc035891910e61d6418390f31eba42ac2f5808101ae031e3e3892c8133233c3e388d080d7046401780c7000a492c4a788c520a205c4580402f92ca08a4002814b005e43cc0998b86805f00140a5802700a200c446f8919005e01ac25f895e80d721cc04090f301ca448c4b68071125a0ad4035894f0aa217c43f887cb100101ae04c806b0332476c3cb8c668297259408c80c702ae) (ReplayFast.packedGroup 6 0x8740228023004a001456388df005624f4087896a808b011404186f3027e008c00f80250a860014018882d005601ec42780f90f4e246207cc025102e486c56f893680f7008c75780f91bfe2462022c083008a01ec067c025019e008a03dc01f0a861d9c015807b006103e60128b2e81070094002821d004501ee5b08243223200944ab8817109e3abc0028023004a07040838335165d00c6012815a8047241401580230652009492787a48047008c018808301222cec4af8025021a09744ab4031808600940118083012200ac08a810d0df6011401886611295008e021808300f6007c01280f9004629644b5407b810601ec08ac865023d01ee0418115023e010c015807b0239047e00f80250045047649f866112a101ee28f87ef0d46011403d90f2822b010c07cc01f017e00ac2a184590aa229aa06dc01f1361020e04188de808b0094022409b803e2932041c025162600aa03dc0d700f6255a015c01f12d9008601284cb0009007e012802b0106026c013821f0106008400f8091023d020e0158021004a020c01380f9004a020c013802b043e237c0418143005625c406d896b004a19d207cc21f0121033e10f8004805700ac04d8025004e1bd4067833f00420244764801f19de3f5407c8ae4819f00ac00f811e8137008400f8025019e026c0028021158e0242067c8b502ea243204dc021003e24340b988ce8057259437a802b01060094013833d1d9203d400f801103820c242a1809b019e05047838114819f026c06d86f50056020c0128027067a3b2407a801f10ca033c751811d004a493c74f40cf8a4600942a88129164e28840674129804a213c42b8eb30efe0aec8f6818b02ed04764278eb3125a2fa446f409b81b61bd40158083004a009c19e8ec901ea2194291811d158e04a40e08309067a050478385410dea3b2430e86a1180e026c84f886d02d904a62a88025249e24b418c855d118904760128083004e036c37a802b067a3b2407a801f10ca04bc094811d0cf60992094c025004e007c37a833d1d9203d4094412f804a009c4328ea302522c7c0674129804a009c432884f10ae3acc3bf892d17d2486208ec39d019d04563b4811d014e3bac42a40f586120acc0a280ed046e37b43b981808107008448c402b804227e404180f501b60084482811509fe00ac0a58ea3130900ae015924e822b241406d831b004a294a07acb1f010621945a180ce80570094751802a81ab148c012812e80f713e4012881708c22022022cf0f0009010e01280f48063009449f810d126d00860108043006100860188021003e1c7408f4031804a001406d803101aa008408a804500f61504188861d1dba10143598025118a493c4b2815f1d3e241442b8c07184a1dfc6e48160822b01ec06a8025000a007c49e839d004a04544af80210a2e168c06788570efe1f0206ac02500f60014432802512ae0a2c3d1877480f704a4018c0250062035406d80050042145c2d1896505da009446f924f00f5035601280d501eb3a8c00240d58042036c041857d0aa204544af852305da009446f894f063a13ec7ad4031804a03d406a80210062257c4628025000a3b74351857512ad03560188021004a03540ad8965088200940028edd1f221a8c06b910712ad00c60108243003e009408a921b12be148c0a6803105da020c0a8896502de1c3c7b24151a436194406788510f460a2a018c025132a270c0188a38829b00840a680830afa25920a6c11512be486c32880cf109e215c3bf80db05da486c012834d0d860b0c16289c90592272a094c71d0041045601280f580220012010c083004a0084021830f02aa3a8c08a89568087007c5724021810625ac012801112be0434010804301ea132c4ab40438042010c041896b0022257c07ac523129e2a6c58c404381b60084012896b010600444af810d05f213f4462895701ea237c2a0815110a205ec3d18eb90632490c0a687050e0624b406b80810bd61a8c0898043025246920a8c52309fa00942a540f5804a04340a840218106090c37a80f50a820cfc010815682c30a44496415781b625ac041801112be009429184fd118a241418d817b0a9503d6012896b010600444af810d01ea3c3c4ab40f581b625ac041801101ea257a0a1c02511be253c3ff890481eb009408688df02a2231206dc01f127900863dc830f00422c8406d40cf8a46152200fc01f010f009410e8004803f007c04880870e9e00ec067879d01ea04f411440cf810e1d3c01d854302ae00941c2401f810e1d3c1998143060e090c0678087004a055c00f907d0009007e00f80870e9e00ec01285430aa2116405e8d0922c625fa00fc243010e1d3c1998143060e007c067c787151616dc5c38fe919de085c14980cf00223c7c5278ff9201d056e4328004803f02bc0ab815b09fe241446f8025003d056e01d8025120625343ff88dc82af021c3a7802511020012043c0870122090c041830300760ccc80f80db9fd2042c2a0915319de050437a8b4922fe0ba43048aa501b5021e0418087007625ac4b288df004a004412e8ea323d6257c291894f0aa2255c097891909be4344496808f8102023a08dca2901b3137c48b4087920a117404340af82e2237a043c087010600ec05788af111a230a057c01112be148c01d80af111a237a057c02511ba070c7b04087920a)))) (q (q (q (ReplayFast.packedGroup 6 0x8200fc305017a090c249813f0de621cc879912301ca007c3ac8a5916c242ac7ae8187014637bc065812305d20ccc1928cfd19ca008c0818198804705f44ed401f84ba008c00f875b16e2005c09e8e6e804741f40114027949600968538027004a03a44a04027817a14ac0128027138a27ec51e8a3714920c9405f813b0c62118428083d515922c3c3bd40278f1e43d2012c0051271008e3a78b7a8043001453e401f800a29fa008c00512de12044b140058042008c0ba88c5004a00140088ac7004d0046010802302ea23140158031012200940028f0f1d460044480809711fd004601280051d463c3c00f802b09fa00444af8523006a2cac4a540358062009400f802b0546024200fc02b006202440108023004a0014008895f02ea007c4648f0f1d46256c2ed80d4805700840118175118a00ac0128361004a0014008802306863c3c751921b12be148c00f8543114a22ac41a882b0a8e2ca458590f322f62792018c02100460094002801112be148c0b98343003e150c46087d511c63c3c751921b1656235a013c02101d6008e01280050062087c0188025000a088c018802100460094002801112be009c17f84ff028e007c2a180fd118223ec04880c1126e417c01a88a50c2a1e8c75c88590d460dac0ed91fe806b00940108023003e051c07e80050022257c29184ff06c611d2018c025000a2cf40188025000a24f418180910022257c01386fb003e150c3af8f5d12ca00ec4b64031806a008a013c023004a00140138b3d004205c44fc4027804a001459e8023004a001449e8223006a00ac4b58025000a241401388a50f4600c427f8edd0c3a010c4b28025000a004401d895e80870c0c17b82430226445c15a870122fe0b748238fa703ea013c040878280630094002801112be148c27f8030807724140b5892c806b02bc0104027804a0ca431b89428047231401a802500460014008895f1e1e0a5c7518027008601fc04880a9008a035c1f7803a808b0eac931403b803e00944ad89010e86252a013c035010e009400280350046009c1118025000a3a8c787801112be148c00f85c30076253446b806b129601c445289231d72137c5c48910807700940028ea3003e170c787801112be148c27e844712aa2374230813b00e2011408d4027806a00ec01280051d46008c008895f0a4613f400f8027129a0a3c0354027804a001478780230022257c291801f120a009c4aa895b0bda2eda013c023004a0014787804d120a00d4008895f0a4613f42a3884f1d5e017c44b80d9004d017e0128023000a00444af803509fa007c4b488e3123a137c868808f019d013601280050022257c291801f05f203544aa895b11da240201ac023132a00940028f0f009a2b1c49b8ea30022257c00f894111a604ec038891f06c600d2026c025000a3a8c008895f0a4613f400f8941126a2cac47d40458dde2e2435483e4806b0094002801112be3c3c49b84611d4624d4187852309fa1bbc06a8547121a213c42880ef21a21fac75c827101021a8c8ba83e70dfd008e0118025006a008c4ca896b004a24f452c8004808700945638004804700ac462896b127a149c01280050086097490d8023158e00c62a880e280470094002804304ba008c10e8025000a00444af921b0a4e2d7c013c02515f22cc2011c025000a0974008887321e603945678043009a486c87b86f3027e149c00f8543065a087415a811722d6078488c823f0b0a1b94150821100a613241e884350a8e213c75788df004a039c86b4021804a008c0418027043e008404d802b0062260c0418025004e008c0e08011008a0cec02f892c8043026c01082f100560c7c012803101b63a9c57c40db8056026c041802109fe0094013802303820044022833b00be249a010c09b0056020c01280270046070400880450676017c018821d0042007c2a1924f118e230c45b863d0da211ac45e40cf803e24c204dc0250106009c011821d003e070400880450676017c04d803080bf0c245fe811305660efc9419154808b020c01280270046087c0158031019e011402f80250106009c011821d019e00ac0188c5314520ecc50f405f804a020c0138023043e017c0128083004e008c10e8543003e036c07a863d11c103d627f80cf01ea00ac01888d111ae268446e40f5810600940138023043a234a06dc0250106009c011821d0a86033c0158031003e314c06d863d125d036e012802b0062314c0678a2900be036c018802518a618cc49140db810600c4015802518a6009c011821d143e033e01180250106009c0e0821d0612007c2a180db0eca2db45b78a7a80bf033c01088af0056009404180270046087401085430062007c629805f0c7a1d9483c899080bf0084012802b0062314c00f80f5131628a427d844700be2bf207ac0830062148c01280270042008c19a82370566036c7fe89ad0b7a267a06dc6f3023203d2041c0831231026e0b186548107008c0418025000a026c10e80250a4e24f418f83dc8137008446240838046020c0128005043a00940188aaf10ae1dfc04d80250f81020e01080da80f73abc544404584f226fa010c045004600940028083043a00c42918023004a001409f802b00f6008449e894f12d60bcc2e78b1880f7150c00f87630062148c012800515e6152c4278b6f00f5020e0118025000a) (ReplayFast.packedGroup 6 0x4c87c802a802724640158011003a1cd40098305065e415c099835a8027007401080270056007439a8021002600a4263801109e2429c879887316c242ac2e680d701021a8c2f5893d12da00c44df89cb138e056450540318de2255c4a7894708c2140443e4029927a25b439f89648027008400e87350022004c013c96b127a1cec4b64025804a009c3a2873b1505009e5238737149900965408a8500471cfc5254021803a1cd40158513002214e44c0855b098e115c751822e80270cd409f8313214e43cc8918b61215603942c686c5047e191c0e3801302661dca00ec01d04ba004401580231de202042408221102608744b58025139a272c01089b2804b02040128957065600a2012ca8314ee00844f84023a0ae0cbc3ad8133216500760158011003a2604011893d004a24b44b688df0a760cec0254025802226040134023802200ac00e906b066a008c49e896b004a00c45c484c3139500c64c089d1063e0bb444f877f0691009601584c3002200ac19a802312d6009418e852f027626040d3851312ae2bfc230850311263abc3f5871f07a6087c47983d5129e113c0a991d5084205f40244025930225b2011c513027e0c4c8539085004a1d5c519806116c20b1c855401d8056004400e802300621bec3b0893d006a032455b403180460074015893d006200442788035804e274401f89be804f24b45be896c804700ac261802b0a72008c00e8513002225ac49e803512ae1aa449688df06322b1c013403592ae0c74297813b0dde1bd409f84610d52140c5c488930fd60f4c27a80d30dc6009e496896511e60aa4418401d805641ac01384c3003a24f401a89cd13a2272c5c4807b112500d64ab896d063a00a62978b8911263abc7e9871e803b24f41768027005641ac01489cd003a2742014c965127a009c015822f00220cd4289830f069e035c01482ed003b0abc00e402983820c7409f8a85149e0abc3d682310fea1f6c12a916a804f00ac83588df005624f401384c3063a255c1578428804f00ac011896a80432e242f78b68802300ac87c8919008a00840158011006a03c44ff4021808a00a42498011004200ac013906b008600d4078803a8087130c021402989260044010802b004e41ac40980290df6090c3748163008a00d40788629141a28f450e89dd186e1cb2022c011005600840148461006a035c28988130a7608ac09383a7208a05a439a82cb0b96113c78640358a2614ec4478abd069d00a62498011004200ac0138513102641ac29d86fb04860c3c5688f0f052e0d3c006811102ce016402d8029006a00ec021c73b14ed00ee512803f14ed00d637d896d0e7603ca014c4930dd218a450681631c46358473a84c702662d6413d8e34804f009c7f4802919dd00c6542803f145500a6070812700ea223a013cfe902160cfc67786f50a2614ec09f90251dae3fdc03e84f521822a942374021920a00440158513004225ac18990f3004a42147868ad8804300ac008802700421cd42e590f112d5009e015801100421cd455b4021804200ac008906b0926009c37480df017e00a401f892c805325bc4b480311175009e38e896a8043004401588131279004646f8027004200444b689050e7600a4787878b11e500a60088021004e25b439d86fb01e6255a013c8df0056144c00886fb0486124c013903108a2130c05e86270c52255c05b89470d520dfc68240278056130c010802b0a26004418e813b12ca255c482874508c210a41d381cf01ae2c94479402191be004449e825d0056120401083050eba3d7424986e904861bec31480df004e256c48088851249009e05e86a9016e3452010c02b0022008446988cd11ba097424088d911c614b444b873715690086482802b002224f4240825d0a5e0084751896512da255c479850302c9008617c896512da23b44a74011920a25ac015851300420044121813f01d200943ab9085214e21cc5b090ab010200a42c685eb0d8a3dac290896d129e255c47986f108c244143e688df0276135a010c96b00422412011c74d004d0086008802b11be0c4c7c28343004200d4378852f02760c4c7c2808106360bb439a8965175e2294456877f1eee008c4798ea31022253a01ad1c92155008687983131f0a1bcc1a18243027e00840188b612156009c0cf40318e9a25b2010c3130b2e25b2008c011127a00c401a8a03002224f40188035060a00843ae8f5d0076270431b806c80770c143ae8f5d110a28aa01ac90521e60c143ac8f5d10e642ac52c85eb01ae020412180350132232a01ac3050eb23d748798873215617ac06b808114b2031c44288e8806300ac49e8243002200c44b581530a3a261c0728ef30126004c12e84930eb62dc400b90e921e2185c20880bd098e049c0989119070e1744031819111be00d44a38603087e240a01ac0e7051224b2018c93d005625ac3ad813d16f500ae0028960804b1d5c2e640238f8a074a00fc1bd14bd0046008801f00462a14751802480473a8c0118025a49608a200fca4b000a0044189801f148a3e1475180930b0208aa00fc0050d1e290a008c0250022007c39a8025060a3d7409f86f316c242ac43990f3019637bc174833312d9009652582430049009e43990a716c242ac2c6851f027e14e487a91191cfe1b144068f6b00f21e6200fc243004e007c00840238902)) (q (ReplayFast.packedGroup 6 0x46201dcc9f098600ec732813f1c0e040c73685890285055608989648077130c64f803b089e05540bb8e4082ab30cc2ec8e6c8077130c0aa803b1cc9055664f810302e204fa01dc02b02ee390401581791cda30cc64f81311b4e0554697803b1e2233420bcc5d90d1219f47328e7107d6253a0bbc177101e39b20bbc0290812381c6f98cd11ce207444798da70f5205dc01b8f111a5d05de1ba844f023d05d6842916682e71444433407988c201e20b8cf3d1cd905be3aa910e82c3131c2618f46801b00342b7838682af055c0b0416d8ab200aa0b5c50f1bf9059e6ca8db5020a36820afc15f1b21051e0a38ca482cb1bf44b5416182c239120a3c1471c8d058e690845a82c339745ad8ca282bf316c5ad8d9c82b71d34690415998ae01946c7415782ae2bdc0328c8e82af38f44018c9882a7315c0868c5c829f31340838c48829b200c6c9414796b6200c72f413f827e2bdc0328c92827f327c4018e40827b0cd45a990dd1f65048673b8803195904760868c331945043e64e8c331c7d04267358e5116b632c2080c6f918b503e608e872e8103020462d40bb817603e46c98af71b3d03e608681071b1d03166c08d7f020a361205dcd9d1b2204146d440b581d6257a055c075017602d405c40138026257a051cc9115ee3272044ce491cc62d6c65440819b5230cc6c8405f80be315c62e810518b1018e6cb8da3020a36da02fc05f1b262d6c6cf405f8df230cc6c74051800e0de2026cdb31b36043457b813f1b75007e6578e7900ca39a2008c02b04460884071801f00a20044472890909020fec335867700be013447f405f8056007c1108051002242dc484405180560144389896a80a3007c4b64011803e038c0158223002219c41fd88f700a2254c015850f0cfa1a24071875d0ab60e8c83985890066130c1bc4011803e038c015875d0446088402f88f700a2254c504844f017a0c940088081011201fc084806312be03ac6218d03036e33ca044c02b089e143c3ae8223013e156c03d8ac109863c0c3068f7e810300ac8ab82110056028c03d8152802300440154051837a0bf40158507021e0f542fa805111923bc4040880680bf00ac24090b70299013611180a5021e17d4055401f809a007c07182230242253c08783d501f223ca026c01f01c6088c110804d00be237c194802b16f216bc054895111ea14c431b810f091d017e015805f120d0136378802b011223fc47288cd0a62141c2fa810f07aa0bf40268b79122622cc054870707f204e4028881b104a357c0df88270f561f343498431085e053c0eb863501d611cc062817f08c5022604481010277043c4a7410180562de405488f30c6e14c419481bd0fae0f544a740898056235c46585070bea043c1ea82fd037a01444578ef101022f0a028c5f50a0e051c5df8088803f00ac3ae82230442492c2878a09089e156c015853712be055446f896b065604ec378813d11e624140e681bd02ae221431b801f0fa2040449686cb046201420abc1bd0d721ed42e941538212338c0f98f02802300440a941558026054e25e895e82a3253c47985f512d5053611180a522ce131c26184bd02a2253c4ab895f029a035c15b916f1e8e1ba406f8ccc82a31d74261822321d2025448c896b129e23144ab90cb11e5053648c894f125a23144ab818f11e5052e32885d9022603ac08a8e5a828f0bec86f41458b7237e20a1c0651ff6175c6f985b50352384209fd2471b4d04f617f844c811302242fa83f882671a5440a412f86063d72094cfe9014e2a2c67780fd0341047e08a8964823b2ce4398411b8042034a08cc391070104562e4894680cf019c4a34113887e251a087c437128d04361cf8946820f0e644a34105872a251a081c3a5128d03e629980f8812f0ec404b4069861a01a2041c3c3010500460fb801081fb12bc34d404b8b12012a07cc3290e2d01de03b88e081eb3bfc146870c8107130c79e40718b2201c404140f3888a251a078c511005502764a3809d1b3503be2c78f7e81d70dfc4a340e9a1b636d2073c0df12bd039629d802a816b02d44a380e3898e00aa06dc44f005502d606c820d043e02d41c8833b005614ec889850f089e0e240b4855b213204ac343807f0212319a06cc33b112200aa03fc3d100fe251a06bc35f128d02662f58653013100361c4800d001e279a06ad1a10945034e46d88de819f01748c28b7f249242e2043c50b010d032e1808b468193284c54086a914e1031e5418a79145103064e88737139d02de2b5926a81371bcc04d40618e223bfc0308618815f185c2bd40a38146311467f81a919ed028e0518c41035630fa051c1b7048d026e37a8025003502666d486571b69025e2ac8fc30f31024e1dc8cc880ff01fc30182630cdd02461e78cf8811f129c1c640878bda16ac2cd40838c5a2812034ce07235a01a203fc60300fe0e841c98c9680ff32341cd8e3a80fb3f0c7fa879880d3425c1ba864d00d101ee26e891480f32b2c23b40718c5e2222036ca3f02c62902011c737004501ae1fd902d1009018e29b875d0a1e1bb202fc5af136d01662f584e105a21c545598abf002a2b12026c8130055012e1e38f7c800b00140bc40458e6a041405680248087236c471403b8142408201ac33d1d1100c630882d9074619a48394029881638ca010c01312be007625e802a8027) (ReplayFast.packedGroup 6 0x25e37c80651c55021e00e806880e7053c0668d2900ca34c2034c069032a01cc043812b025a045c703887918cd01a681d806912be025c0c880b8816b02d487d83748173052c4b24097810e04b40ca80732076049c060812b1c0e3efc63382990146021400880cb012d02d687d8f970172425c0b54069810e04b40ca80732076049c060812b001a01a48fc887500061a340ec8025025e2122034c00d1c0e01a413980b5212e1a340ec8096816b003401980d9002e02d206cc02702f201ec06c841880d305e403d8669083201a431481c101b32204308822e80d3381c065823700d2009a066c14f0402040c69340c3845e0edc11640c1810e062c19c80c1095612cc0a28732818300740438339031601cc09581951c0e004c0d3812d024e045c0df80c10b261afc14e887910c503060df82731f7e077457d801e8147028c73d8cb100ca39aa043c01d010d02d600880978c522bec04b408780e604ac0ca8e07025a02d41bc8567010d02d60ca80731c0e04b4095886f18ce42e4054c20d01b1025e08f801e810f0b946334073825640ec03f4067834e039a024d24720ca05da023c8c5008e25aa020c0810206053201ccc5d020e316201bcc6518c2005462e402f831603e2006c02f03fe00340328cb2805f39f473286f91955003608381fe8017320463f8107190500260ac8af710063162001c00b000600240ab81951e7a05e4907803320e605fc004800b000600343438154801b003472e400b8012000c0058c991946041c656400b8016040c0328e66801739dc37c8e5c8013000c36c8039101e07ec00486d9005e0104005840b0ed600744af80eb1e22333a017c17102f6065c72b803709160ff401781f10ad6033400e846e8017368437c8db4801305ec0cb801d032a0dcc1ba856b0ad2002400583e1008711bc0f840419a6a1be4695403980063264006c01d0169000e02080390092000c0b686d9157205ec0cb81c3003a06542b685b900fa003465a80db1fa5000e81d8c33182205ec0b681970086000c74581c3003a06542b78567075201f407a80e90181000e7e1800302da3a2c06d8677129e3a1c04b80d7032a1c644ad4049808200e408e8120808333e44079247010e066478985b3007205fc07881790082200c70a81a90bae162c024404198be32e401c8fc5189e010462382270fda12a43c481430bb10106054815d0342272c06b894e807307f41098f13042e081470b804100ce0afc4148e0700723b540438d3519ba0e1c6fb83a91fea41942cc8d5b1a16077c0018281018601cc3df4205840a085e0fe8e4d042b0074923421383fa323c65682058b12491c78c8007010e0de20fec205191e07f40438e070b8a3c4c15f41fd8db20ddc0fe8ca30752311c7fa842719690816102820b803a0654028c1c30712159c02841fd82f6065c1fe81fd03e21284103c389070e003c8fb4205a076354c0818e451b2a05b472c817b032e2f6400e83a91f86010c7fa807d1a02000c72a815d0e32238a0fdc1fb1c9a323c37c8e3c83f707ec61981051931080e1e2837c829f053c62541739a5a041c699410f821e041437c8c90814705cc64e81031cc5022604480a31006019471f42018df2041c62541ff9cda040c64f4193832605e471941fd8326065c23e81f083f7399c5ad8cac83f3007437241f79a3634640828d1683e736ec6328c331b3507b627784ed03e5074e0e98035196d00ee01d81ed020a1be464941f388fe40d20f8c4f502e30b4c0b841ed99662d6c72941e99b6a36ac0838da0810b004c04280e683cb041c6a8405b9cc639ec0828e48808705040d0816900b60ea419d8d23094d008e0f2804312ca03ac0118e7283cb010c316896483c3092c48c41df9c2e342c0fc8e8683bb034c008811e810b069c069402b810a00aa01dc03b005505d60ba802a82d705ac015415b82b600aa0b7c16f0055076e780802a83b33484015416182c200aa041c0830055075e847802a83ab16bc0154097812e00aa03ec07d005501ee03d802a80d701ac0154035806a00aa0e9c799005502ce059802a81c3038401540ad815a00aa0e7c80500550726895802a802f005c01541c796f200aa0e2caf50055070e5b1802a838343a401541bfa1ea00aa0ded0ed005506ee5b8802a83733fcc01541b7a06200aa0d9d085005506c685b802a835729cc01541a7a0d600aa0d0d0450055067e389802a833314dc01541978aa600aa0cac4c30055064e286802a83231d5c015418f8ea200aa0c5c5390055061e3a6802a830b1d7401541838eb600aa0c0c755005505fe2ad802a82fb155c015417b8aaa00aa0bcc50f005505de0bb81791952043465841799866200c73d41779ca232440818e4882e7041c37c8ca882e300ac0b980e30ab21bdc37986f5097a130c31481710136192c7ae8afb01ce30e20b8c0e302e105ce01584c70de61bd400d81430056156416d90e5013505c600d86f30dea050e0088026827f00ac00d87350f1904666a88e51093238ea07bcd4f1aaa04146ac40f381e6253a060c0c1139903ce0798964816304540644087896e00aa042ceff010a02bc22b40858eae05ca023c04700222592023c94f05fe1cdc5f2889b10ee208444988271d5e17b4377850902720f541ae843b0c5a14c40438edf01ee417c43083f30fd6198c2168085020a125402380b10f26))) (q (q (ReplayFast.packedGroup 6 0x1c0198039008e00fc09785d9023e05b403486cd054218a457d82111aba1264734403f800a001c1144039806600f40028195003a001c42980b71e0a015c05e8071007e05b404a8afb1a2200e474b403f817a00fa023c03d000a001c02b80bf017a01c40234033803a039c024801d000a001c0194049800a02f2023cd131d0600e40b68e98807b001400e80070382075405e819f01ce00ce37480bf00e200ca018c005032a001c15b835906a60d54114803101e206ec0f1803d00c100c615b8195000e001415a801d008e073c31480bf0061011e00382b5000a00740358868802f0124051401380e2051a002c01d0026015419780e3032a0074003800501e2060c0cf81c1002e06ec183821d21ca1ba488c835b035602bc09a8697038600f400a80e7014500560cb83ff03e1001602a832f01c6065400e8007002a0f8c023816d043a4394314805b034e0ad4026813d0ee6016481081310009016e023816d032a0cbc8728629043a00541f1805501c6016c0e48065026204d404f80059ed23b6457d80051b1236dc0da8d6e800b038c1a18007023e337c69b80051a1901960ca862901c600740038059038640642b3818915f606ba02cc62902f20164275828300ca102c204800315f6047c7018cdf03a223ca01bcdb71b461be401b40658c522bec0324059832e05b40b8817900b2000c1ff803d09e901663148afb02e205e403283fd09ea016460b86f917e1019608f806480b70cbc023816d21ca087402a801d025604b402d81cf019e3bac0c48c6680cb39a47278b5b195d016e023816d01c640ec0958195065e4394314801d00aa001c374805b00ca039c00c81dd15f63a32032c12d0256015400e80a900ce01947178e1b035a32c2032c0e30229016e3748629018e03247468cbb0df239d2023c04700af001c0718154808f011c00a8179037201540718195003a01a402b818d0c51015e02381a701c604fc02a8195000e015c18080ed07e1015e02b80b103ba36ba02bcafb1cf1015607180070bb1011e00a817903720074374895f01c6001c2ec80690392011c15c809300c9011e37481dd01ce39ea00ac00701c603cc0ca8047030206f42ec821d0c52115c31280a522ce33646698cd5002a336a026c2cd22c100fe0e68d0680730c9403b873712c900ce0e68d128063039c04b4027800e115a008c2df05a22d9c13a8afa800f038c00e8007086a036c009819502da05ec4af894f118a255c09c85090a560f5423080d7002206cc07f8175014a2b542cf4011929e255c06b846107aa14ac4628509027225ac3778acb00f2167c40d883315f6459c1f984790e461bf40a48d9a8013034c0604007800e00740098031032a00240088027008604d40958f7f040600b42b585670362222c0fc82a10e71009e343804b00663cf2008c0bb0cfa105c07d400780220074009803101a60394003803f02fe03c401c80270582015c03f4039807e06544ab8009003a004c00880d301ca001c01c894f01ae04ec725403f832a255c004801d0026004406980e5000e00e44a780d7034e257c018818f0d0e1ba406f805b1c7d00e60bc84170d0205fa003c01d0026004406981a7125a0394462893d05e206544ab850512be00c4703800702f206c40bf896d0dd2037c39a8687007e2e040518919054e3f3c0924033802201ec0bc841902fe19f407280d3008500c600e92470062007402a820b01720102018c01d0711007e00f80310df2041c65340319936040c7304009832a00cc9128039003a01d40d880310012004400980d3010a069c3748088806301d400e80130256004401880d301560682018c011032a00cc0258075003a02440d88179009a05fc018802680eb007400980a1204200cc00e8013014a088c0418039001203840698075034e33bc04040e1803a004c06981a701c2020637480e701d500e610a80338066082c04080390066007405cc0110026034c0d386c10dd2039c0bb40818066007404940398066007410580808067065405c80bb1c0e00cc6ce8d9f1ace00e409a81b51b0100ce05c80bb032606dc00e819500660de405b801912be1264065812d0256002c01c92128173065400e80e900b6064c0198379036e02dc05c80a30022021205cc033003a004c095801101a6409c0d0405b803a004c03f812b002202e44af80d30932069c7f486e900b503a600e8013020201fc095801101a6069c7f486e901ce016e074805a820300740098195032600cc32683791c0e06dc05b8101002205fc07280d2820300740c28085014639ac6f88131026a05cc13981e11c51001e791837d1e7a21d41ba837323f2000c0038567020207640a8872315f6068c0d74101a3f20df40018735032206140c7815112d624f4391821f24822cb457d844a81f3050409440f7821e0422075c0e30d120222021c03900850026004815e8157013c05540e992be02ec04280e9020e2bdc08c40e99c7e0434735404981c60074105804880cb038c00e820b248e010201cc03900ca040c6cf408181260106040804102a5010e6ce81011b51003e007800706f20dd42b583fd008503065ae8b55020a30cc5ab8093152d02e607b80c10172353206cc7c31a8503368d08ce6819734ec69f81071a7903060868af71aad02e60f280f6812f01c457d8e94808f011c4b6400b8016025c71281031c4d) (ReplayFast.packedGroup 5 0x740028007001e05ec0b68017000600640108457070e081c03e856f0ace005407a802503e5008654b8b5d18662d5200cc0e30415000e00b800f02da00040718195000e017c204800300120064059801b02ca00da00dc16d0b261afc78281d280130024632401981c60654204819702da05ec0028007004a115c5a2816303b60ff42778ad6802f001400e800f032e00040718013034e3fa40d0826102d2021437483a905960b5c07b80e3032a00140038e07081200a40fa822a801f038c0008195003a003c02180510081003e00e800f0026069c7f5400f800a00740718001001e021400b400f9fd2004a000c12b000100266dd86f91b4d0006071801d199200040b680090042003c048803c801f00740718cc9000a257c010800102da04d40ca8009000e012c7bf802d01de381c06980cb0036013c029806f001e006477580b710e20ce4061401b9992012c003800512be008406981e91c0e02d4045800f003221c44b28099022636b2007c4991b0206d46cf400981ca098401940018066000407282608003038c01c8033003a009c0bc8009032a04d40cb8013003600047bf8eeb1fba014c7c3800e8003007400388a30e5200cc2ec81350262065466480c103ee02740628005000e083c104822f1102072c00081eb03ce096c0b3802f00c61bf41278a148037001c2ec8195199200144af80ad016e3dfc1d78021000a001c01180250139002601c808d006600d400e8039199200144af8021000e06540048f7f1f9e0f047728163004a008c06c8018801304d40988195006600d400e8039004e33240bc80050042001c01f8025005600241868031003207dc063806d026e255c39f80dd142d00260198035000a001c00e8039004e332401f8025032a05e401081d7008a4464004801a808b001c00e8039004e05e40ca8033006a00140128eff07fe011409a813115c609b2022c1d7032e0b7c5339119003500ae19a82a1033a0a7c0cd823f0055009e0138038807f008400280d3013900e600e8007032a038c01c8203012617640718021007900e60ca8005003a257c0108033000e05e40bf8093031600e47bf8fcf01de034c77280b703b2006402280d8807b001406980ba807305e403d84150826038c01081ef013d00ce0028007045900c600280d280373bfc388845700561a5c00a40138236001600280e3032a00740038033034e07240e383310222042c095806b00621cd40b6817d003600e407980bf22fe0ea41ba8012807303940a08f1509ea1294047856b0bb245fc1bc807e8063001c002803300624972019c031000a001c019925b02dd00ce00e803d12be00c400280e3032a)) (q (ReplayFast.packedGroup 4 0x1c0b681870016021400681a70dd240ec051400d800a002400380e30002000c02a816d0016049c87980d2801740ec021400780aa002407880030002038c003817f01ca40ec0098042800f0154004800301c600040ca801d000e003c005800d0025003e0cb80f108122d141fe81ed03b1003600e819501c6000c0048007034e003c81d805500020034005400f828203c407e86e91dd6464c00a815b0266029a006c055000a007400080e31516021407b4007832e0154001800901e2038c0038005013600040ca801d01fe002c00981a701f240ec07386e901ed002e81d805e8013038c00385d9000600240b680e3010d0026003800b01c6115c005819702f6003c001800101c60654002800700aa00341fe801700ba00440128009002605040d380a903e2289c0d24011802e000c0088299038900460038195001a002c00d800301c6381c00b805d07fa065c0bd8127003a03340098123002203440f84017832a038c0068e0700aa000c096800118cd003602a800b032e05ec007800101c60014003805f0076004c0128141034e0cfc06a400b801e00040718005000e002c0bc817f031600942ec800c8017038c00385d9001e000c09681270002038c0ca807f00e60584005400f8006038c81d400b801618a4511801e8007015400080e3032a) (ReplayFast.packedGroup 0 0x480030002038c00e800500aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28049 : (runProg 6 (evenMask 217) (s28049,get4 s28049 0) p28049).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h60 h72 h76 h80 h84 h88 h103 h108 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have u20 := (R (R (R (R (R Z4796 u8 8) u60 60) u72 72) u84 84) u124 124)
  have u39 := (R (R (R (R (R Z4880 u8 8) u60 60) u72 72) u103 103) u124 124)
  have good : Claims4 f s28049 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1172 u24 24),(R (R Z5581 u60 60) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1954,Z6614,Z1954,Z1954⟩,⟨Z2763,Z7552,Z2763,Z2763⟩⟩,⟨⟨Z247,Z3848,Z247,Z247⟩,⟨Z1380,(R (R Z5869 u60 60) u124 124),Z1380,Z1380⟩,⟨(R u108 Z2166 108),Z6831,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u88 Z2881 88),Z7811,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z512,(R (R Z4819 u8 8) u72 72),Z512,Z512⟩,⟨(R u93 Z1527 93),Z6138,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2334 45),Z7132,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3180⟩,⟨⟨Z926,Z5115,Z926,Z926⟩,⟨(R Z1789 u33 33),Z6372,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2530 49),(R Z7435 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1236 88),Z5661,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u39 Z1980 39),Z6674,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z2782,Z7628,Z2782,Z2782⟩⟩,⟨⟨(R Z295 u72 72),Z3880,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1410,Z5980,Z1410,Z1410⟩,⟨(R u108 Z2217 108),Z6857,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z2942⟩,⟨⟨Z557,(R (R Z4839 u8 8) u72 72),Z557,Z557⟩,⟨(R u29 Z1564 29),Z6200,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2382,Z7206,Z2382,Z2382⟩,Z3237⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z5174,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1831,Z6430,Z1831,Z1831⟩,⟨(R u49 Z2579 49),(R Z7456 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3722,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1304 u81 81),Z5742,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u39 Z2038 39),Z6735,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2828,Z7740,Z2828,Z2828⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4763 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1474 29),Z6020,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 Z2279 108),(R Z6938 u80 80),(R u108 Z2279 108),(R u108 Z2279 108)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4858 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1604,Z6270,Z1604,Z1604⟩,⟨(R u109 Z2424 109),(R Z7305 u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3274⟩,⟨⟨(R u93 Z1070 93),Z5256,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1857,Z6516,Z1857,Z1857⟩,⟨(R u113 Z2617 113),(R Z7485 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1346,(R (R Z5786 u60 60) u124 124),Z1346,Z1346⟩,⟨(R u45 Z2084 45),(R Z6790 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2857,Z7773,Z2857,Z2857⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4782 u8 8) u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1495 93),Z6080,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2317 109),Z7029,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3043⟩,⟨⟨Z748,(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124),Z748,Z748⟩,⟨Z1729,(R Z6330 u80 80),Z1729,Z1729⟩,⟨(R u49 Z2496 49),Z7395,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3312 u124 124)⟩,⟨⟨(R u88 Z1124 88),Z5462,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6568,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u113 Z2713 113),Z7521,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1178 88),Z5596,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1962,Z6624,Z1962,Z1962⟩,⟨Z2770,Z7580,Z2770,Z2770⟩⟩,⟨⟨Z267,Z3856,Z267,Z267⟩,⟨Z1386,Z5956,Z1386,Z1386⟩,⟨(R u108 Z2176 108),Z6839,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u88 Z2885 88),Z7835,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4825 u8 8) u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1531 93),Z6150,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2338 45),Z7151,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3195⟩,⟨⟨(R (R Z931 u81 81) u84 84),Z5127,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6386,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2551 113),(R Z7441 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3684,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),(R (R Z5702 u60 60) u124 124),(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨(R u39 Z1989 39),Z6682,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2786,Z7703,Z2786,Z2786⟩⟩,⟨⟨Z300,Z3884,Z300,Z300⟩,⟨Z1414,Z5992,Z1414,Z1414⟩,⟨(R u108 Z2223 108),Z6861,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z2965⟩,⟨⟨(R u76 Z599 76),(R (R Z4844 u8 8) u72 72),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1568 29),Z6212,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2386 45),Z7259,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3255⟩,⟨⟨(R u20 Z992 20),(R (R Z5180 u60 60) u124 124),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1845,Z6444,Z1845,Z1845⟩,⟨(R u49 Z2589 49),(R Z7462 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3738,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1315,Z5749,Z1315,Z1315⟩,⟨Z2047,Z6755,Z2047,Z2047⟩,⟨(R Z2836 u103 103),Z7746,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4767 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1483 29),Z6030,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R u108 Z2289 108) u124 124),Z6953,(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,(R Z2998 u124 124)⟩,⟨⟨Z682,(R (R Z4866 u8 8) u72 72),Z682,Z682⟩,⟨(R Z1628 u24 24),Z6280,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2457 u44 44),Z7312,(R Z2457 u44 44),(R Z2457 u44 44)⟩,Z3284⟩,⟨⟨(R u93 Z1083 93),(R (R Z5282 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 Z1861 108),Z6528,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u20 Z2647 20),Z7492,(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z3531⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3811,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1351,(R (R Z5811 u60 60) u124 124),Z1351,Z1351⟩,⟨(R u109 Z2116 109),Z6795,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2869,Z7784,Z2869,Z2869⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4801 u8 8) u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1499 93),Z6088,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2321 109),(R Z7080 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3048 u124 124)⟩,⟨⟨(R Z773 u80 80),(R (R Z4900 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1736 u33 33),(R Z6342 u80 80),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2507 113),(R Z7403 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3316 u124 124)⟩,⟨⟨(R u88 Z1133 88),(R (R Z5478 u60 60) u124 124),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1931,Z6582,Z1931,Z1931⟩,⟨Z2731,Z7531,Z2731,Z2731⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3647,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1182 88),(R (R Z5635 u60 60) u124 124),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1969,Z6656,Z1969,Z1969⟩,⟨Z2774,Z7604,Z2774,Z2774⟩⟩,⟨⟨Z281,Z3868,Z281,Z281⟩,⟨Z1395,Z5964,Z1395,Z1395⟩,⟨Z2187,Z6846,Z2187,Z2187⟩,⟨(R u49 Z2895 49),Z7846,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4829 u8 8) u72 72),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1535 93),Z6156,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2358 109),Z7167,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3207⟩,⟨⟨Z936,Z5136,Z936,Z936⟩,⟨Z1818,Z6406,Z1818,Z1818⟩,⟨(R u113 Z2555 113),(R Z7445 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3704,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1254,(R (R Z5714 u60 60) u124 124),Z1254,Z1254⟩,⟨(R u39 Z2001 39),Z6696,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u39 Z2797 39),Z7722,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4753 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1440,Z6000,Z1440,Z1440⟩,⟨Z2234,Z6872,Z2234,Z2234⟩,(R Z2972 u60 60)⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R Z4848 u8 8) u72 72),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u93 Z1582 93),Z6220,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7266,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3261⟩,⟨⟨(R u20 Z999 20),(R (R Z5191 u60 60) u124 124),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u108 Z1849 108),Z6496,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2603 113),(R Z7466 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1328,(R (R Z5758 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2073,(R Z6779 u80 80),Z2073,Z2073⟩,⟨Z2840,Z7757,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4772 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1487 93),Z6058,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2302 45),Z7008,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3018⟩,⟨⟨(R Z718 u80 80),(R (R Z4874 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1632 u24 24),(R Z6298 u80 80),(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨(R Z2461 u44 44),Z7356,(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3298⟩,⟨⟨Z1114,(R (R Z5311 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1867,Z6540,Z1867,Z1867⟩,⟨(R Z2675 u124 124),Z7498,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3538⟩⟩,⟨⟨⟨Z194,Z3823,Z194,Z194⟩,⟨Z1356,(R (R Z5847 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2136,Z6803,Z2136,Z2136⟩,⟨(R u88 Z2873 88),Z7790,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4809 u8 8) u72 72),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u29 Z1503 29),Z6119,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2325 109),Z7085,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z781,Z5066,Z781,Z781⟩,⟨Z1756,Z6350,Z1756,Z1756⟩,⟨(R u113 Z2515 113),(R Z7409 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3323⟩,⟨⟨Z1138,(R (R Z5507 u60 60) u124 124),Z1138,Z1138⟩,⟨Z1943,Z6590,Z1943,Z1943⟩,⟨Z2750,Z7537,Z2750,Z2750⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3653,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1193,Z5653,Z1193,Z1193⟩,⟨Z1974,Z6664,Z1974,Z1974⟩,⟨Z2778,Z7620,Z2778,Z2778⟩⟩,⟨⟨Z291,Z3876,Z291,Z291⟩,⟨Z1406,(R Z5972 u80 80),Z1406,Z1406⟩,⟨Z2209,Z6851,Z2209,Z2209⟩,⟨(R u113 Z2928 113),Z7851,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z547 76),(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1554 29),Z6172,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2362 109),(R Z7193 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3216⟩,⟨⟨Z979,Z5150,Z979,Z979⟩,⟨Z1824,Z6418,Z1824,Z1824⟩,⟨Z2575,(R Z7451 u80 80),Z2575,Z2575⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1286 93),(R (R Z5735 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2032 39),Z6704,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2809,Z7733,Z2809,Z2809⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4757 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R Z1461 u84 84) u124 124),Z6012,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u108 Z2270 108),Z6877,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z2989⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4854 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1592 93),Z6244,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2411 109),Z7285,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3267⟩,⟨⟨(R u20 Z1009 20),Z5235,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u108 Z1853 108),Z6504,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2613 113),(R Z7477 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1341,(R (R Z5780 u60 60) u124 124),Z1341,Z1341⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z6784 u80 80),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2845,Z7762,Z2845,Z2845⟩⟩,⟨⟨Z465,(R (R Z4777 u8 8) u72 72),Z465,Z465⟩,⟨(R u93 Z1491 93),Z6068,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2313 109),Z7013,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3025⟩,⟨⟨Z722,(R (R Z4887 u8 8) u72 72),Z722,Z722⟩,⟨(R u88 Z1650 88),(R Z6316 u80 80),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u108 Z2478 108),Z7371,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3305⟩,⟨⟨(R Z1119 u24 24),Z5444,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u45 Z1880 45),Z6552,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2679 u84 84) u124 124),Z7516,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3830,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1360,(R (R Z5857 u60 60) u124 124),Z1360,Z1360⟩,⟨(R Z2158 u44 44),Z6813,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2877,Z7805,Z2877,Z2877⟩⟩,⟨⟨Z502,(R (R Z4814 u8 8) u72 72),Z502,Z502⟩,⟨(R u29 Z1507 29),Z6130,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2330 45),Z7091,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R Z803 u8 8) u12 12),Z5095,(R (R Z803 u8 8) u12 12),(R (R Z803 u8 8) u12 12)⟩,⟨(R Z1762 u97 97),Z6362,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2524 49),(R Z7417 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3333⟩,⟨⟨Z1167,(R (R Z5539 u60 60) u124 124),Z1167,Z1167⟩,⟨Z1948,Z6606,Z1948,Z1948⟩,⟨Z2757,Z7542,Z2757,Z2757⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1173 u24 24),(R (R Z5584 u60 60) u124 124),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1956,Z6616,Z1956,Z1956⟩,⟨Z2764,Z7554,Z2764,Z2764⟩⟩,⟨⟨Z255,Z3850,Z255,Z255⟩,⟨Z1381,(R (R Z5870 u60 60) u124 124),Z1381,Z1381⟩,⟨(R u108 Z2173 108),Z6833,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u88 Z2882 88),Z7813,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z531,(R (R Z4822 u8 8) u72 72),Z531,Z531⟩,⟨(R u93 Z1528 93),Z6140,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2335 45),Z7139,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3181⟩,⟨⟨Z927,Z5118,Z927,Z927⟩,⟨Z1800,Z6378,Z1800,Z1800⟩,⟨(R u49 Z2532 49),(R Z7436 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3677,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1242 88),(R (R Z5669 u60 60) u124 124),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u39 Z1983 39),Z6676,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2783,Z7630,Z2783,Z2783⟩⟩,⟨⟨(R Z296 u72 72),Z3881,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1411,Z5986,Z1411,Z1411⟩,⟨(R u108 Z2218 108),Z6858,(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z2946⟩,⟨⟨Z564,(R (R Z4840 u8 8) u72 72),Z564,Z564⟩,⟨(R u29 Z1565 29),Z6202,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2383 45),Z7207,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3242⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (R Z5175 u60 60) u124 124),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1834,Z6432,Z1834,Z1834⟩,⟨(R u49 Z2586 49),(R Z7458 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3724,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1307,(R (R Z5744 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2041,Z6739,Z2041,Z2041⟩,⟨Z2831,Z7742,Z2831,Z2831⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4764 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1475 29),Z6024,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6941 u80 80),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4859 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,Z6272,Z1606,Z1606⟩,⟨Z2435,(R Z7306 u80 80),Z2435,Z2435⟩,Z3278⟩,⟨⟨(R u93 Z1076 93),(R (R Z5265 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u108 Z1858 108),Z6518,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2626,(R Z7486 u80 80),Z2626,Z2626⟩,Z3527⟩⟩,⟨⟨⟨Z139,Z3794,Z139,Z139⟩,⟨Z1347,(R (R Z5787 u60 60) u124 124),Z1347,Z1347⟩,⟨(R Z2107 u33 33),(R Z6791 u80 80),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2861,Z7774,Z2861,Z2861⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4783 u8 8) u72 72),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u93 Z1496 93),Z6082,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2318 109),Z7039,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3044⟩,⟨⟨Z750,(R (R Z4896 u8 8) u72 72),Z750,Z750⟩,⟨Z1730,(R Z6334 u80 80),Z1730,Z1730⟩,⟨(R u49 Z2499 49),(R Z7398 u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R Z3313 u124 124)⟩,⟨⟨(R u88 Z1125 88),Z5464,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1924,Z6572,Z1924,Z1924⟩,⟨(R u113 Z2714 113),Z7522,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1179 88),Z5597,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1963,Z6626,Z1963,Z1963⟩,⟨Z2771,Z7582,Z2771,Z2771⟩⟩,⟨⟨(R Z269 u8 8),Z3857,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1388,Z5958,Z1388,Z1388⟩,⟨(R u108 Z2177 108),Z6840,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u88 Z2886 88),Z7836,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4826 u8 8) u72 72),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1532 93),Z6152,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2339 45),Z7158,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3199⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z5129,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6388,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2552 113),(R Z7442 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3686,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R (R Z5705 u60 60) u124 124),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R u39 Z1996 39),Z6684,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2787,Z7706,Z2787,Z2787⟩⟩,⟨⟨Z314,Z3885,Z314,Z314⟩,⟨(R u20 Z1415 20),Z5994,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u108 Z2224 108),Z6862,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z2966⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z4845 u8 8) u72 72),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u29 Z1569 29),Z6214,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7260,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3258⟩,⟨⟨(R u20 Z993 20),(R (R Z5187 u60 60) u124 124),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u108 Z1846 108),Z6446,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2590 49),(R Z7463 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3741,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1321,(R (R Z5750 u60 60) u124 124),Z1321,Z1321⟩,⟨(R Z2056 u8 8),Z6756,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R Z2837 u103 103),Z7747,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4769 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1484 93),Z6032,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2297 45),Z6958,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z2999⟩,⟨⟨Z694,(R (R Z4869 u8 8) u72 72),Z694,Z694⟩,⟨Z1629,Z6284,Z1629,Z1629⟩,⟨(R Z2458 u44 44),Z7314,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3292⟩,⟨⟨(R Z1091 u81 81),(R (R Z5295 u60 60) u124 124),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u108 Z1862 108),Z6532,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2649 u60 60),Z7493,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3533⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3813,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1353,(R (R Z5814 u60 60) u124 124),Z1353,Z1353⟩,⟨(R u109 Z2121 109),Z6798,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u88 Z2870 88),Z7785,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z491,(R (R Z4802 u8 8) u72 72),Z491,Z491⟩,⟨Z1500,Z6100,Z1500,Z1500⟩,⟨(R u109 Z2322 109),(R Z7081 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z774 u80 80),(R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1749,(R Z6344 u80 80),Z1749,Z1749⟩,⟨(R u113 Z2508 113),(R Z7405 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3317⟩,⟨⟨(R u88 Z1134 88),(R (R Z5491 u60 60) u124 124),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1936,Z6584,Z1936,Z1936⟩,⟨Z2734,Z7533,Z2734,Z2734⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3649,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u88 Z1183 88),(R (R Z5647 u60 60) u124 124),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1971,Z6658,Z1971,Z1971⟩,⟨Z2775,Z7606,Z2775,Z2775⟩⟩,⟨⟨Z282,Z3873,Z282,Z282⟩,⟨Z1396,Z5966,Z1396,Z1396⟩,⟨Z2189,Z6847,Z2189,Z2189⟩,⟨(R u49 Z2901 49),Z7848,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4831 u8 8) u72 72),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1536 93),Z6160,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2359 109),Z7168,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3208⟩,⟨⟨(R u20 Z941 20),Z5141,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1819,Z6408,Z1819,Z1819⟩,⟨(R u113 Z2556 113),(R Z7447 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3707,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1255 29),(R (R Z5722 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2002 39),Z6698,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u39 Z2801 39),Z7725,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z340,(R (R Z4754 u8 8) u72 72),Z340,Z340⟩,⟨(R u76 Z1442 76),Z6006,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2235,Z6873,Z2235,Z2235⟩,Z2978⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R Z4849 u8 8) u72 72),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u93 Z1583 93),Z6228,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7270,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3263⟩,⟨⟨(R u20 Z1003 20),(R (R Z5219 u60 60) u124 124),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1850,Z6498,Z1850,Z1850⟩,⟨(R u113 Z2604 113),(R Z7467 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1329,Z5759,Z1329,Z1329⟩,⟨(R Z2077 u103 103),(R Z6780 u80 80),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2841,Z7758,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4773 u8 8) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1488 93),Z6060,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2303 45),Z7010,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3019⟩,⟨⟨(R Z719 u80 80),(R (R Z4875 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u88 Z1637 88),(R Z6306 u80 80),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u108 Z2466 108),Z7357,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3299⟩,⟨⟨(R Z1116 u24 24),Z5434,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1871,Z6546,Z1871,Z1871⟩,⟨(R (R Z2676 u84 84) u124 124),Z7500,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3826,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1357,Z5849,Z1357,Z1357⟩,⟨Z2146,Z6805,Z2146,Z2146⟩,⟨Z2874,Z7793,Z2874,Z2874⟩⟩,⟨⟨(R u76 Z499 76),(R (R (R (R Z4810 u8 8) u60 60) u72 72) u124 124),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1504 29),Z6120,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2326 109),Z7086,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z787,(R (R Z5070 u60 60) u124 124),Z787,Z787⟩,⟨(R Z1759 u97 97),Z6352,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7410 u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3325⟩,⟨⟨Z1140,Z5521,Z1140,Z1140⟩,⟨Z1945,Z6592,Z1945,Z1945⟩,⟨Z2752,Z7538,Z2752,Z2752⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3671,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1200,Z5654,Z1200,Z1200⟩,⟨Z1975,Z6668,Z1975,Z1975⟩,⟨Z2779,Z7621,Z2779,Z2779⟩⟩,⟨⟨Z292,Z3877,Z292,Z292⟩,⟨Z1407,Z5974,Z1407,Z1407⟩,⟨(R Z2210 u44 44),Z6853,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u76 Z548 76),(R (R Z4836 u8 8) u72 72),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1555 29),Z6184,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2363 109),(R Z7196 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3232⟩,⟨⟨Z980,Z5158,Z980,Z980⟩,⟨Z1825,Z6420,Z1825,Z1825⟩,⟨(R u49 Z2576 49),(R Z7452 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3422⟩⟩,⟨⟨⟨Z88,Z3716,Z88,Z88⟩,⟨(R u93 Z1287 93),Z5736,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2033 39),Z6708,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2815,Z7735,Z2815,Z2815⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4758 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1468 29),Z6014,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6881,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z2990⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4855 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1593 93),Z6250,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2412 109),(R Z7298 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3268⟩,⟨⟨Z1042,(R (R Z5244 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1854,Z6510,Z1854,Z1854⟩,⟨(R u113 Z2614 113),(R Z7478 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3767,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1342,(R (R Z5783 u60 60) u124 124),Z1342,Z1342⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z6785 u80 80),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2846,Z7770,Z2846,Z2846⟩⟩,⟨⟨Z476,(R (R Z4779 u8 8) u72 72),Z476,Z476⟩,⟨(R u93 Z1492 93),Z6070,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2314 109),Z7015,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3037⟩,⟨⟨Z724,(R (R Z4888 u8 8) u72 72),Z724,Z724⟩,⟨(R Z1655 u80 80),(R Z6318 u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2485 u80 80),Z7383,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3306⟩,⟨⟨Z1120,Z5453,Z1120,Z1120⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6556,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R (R Z2680 u84 84) u124 124),Z7517,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3842,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1368,(R (R Z5863 u60 60) u124 124),Z1368,Z1368⟩,⟨(R Z2159 u44 44),Z6815,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2878,Z7806,Z2878,Z2878⟩⟩,⟨⟨Z504,(R (R Z4815 u8 8) u72 72),Z504,Z504⟩,⟨(R u29 Z1508 29),Z6132,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2331 45),Z7092,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3158⟩,⟨⟨Z883,(R (R Z5099 u60 60) u124 124),Z883,Z883⟩,⟨(R Z1763 u97 97),Z6366,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u49 Z2525 49),(R Z7421 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3335⟩,⟨⟨(R Z1169 u24 24),Z5541,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1950,Z6608,Z1950,Z1950⟩,⟨Z2758,Z7543,Z2758,Z2758⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3637,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u88 Z1175 88),(R (R Z5585 u60 60) u124 124),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1960,Z6620,Z1960,Z1960⟩,⟨Z2768,Z7556,Z2768,Z2768⟩⟩,⟨⟨Z256,Z3852,Z256,Z256⟩,⟨Z1382,(R (R Z5872 u60 60) u124 124),Z1382,Z1382⟩,⟨(R u108 Z2174 108),Z6834,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2883,Z7817,Z2883,Z2883⟩⟩,⟨⟨(R Z533 u12 12),(R (R (R (R Z4823 u8 8) u60 60) u72 72) u124 124),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1529 93),Z6146,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2336 45),Z7142,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3182⟩,⟨⟨Z929,Z5123,Z929,Z929⟩,⟨Z1811,Z6380,Z1811,Z1811⟩,⟨(R u113 Z2549 113),(R Z7438 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3679,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R (R Z5690 u60 60) u124 124),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨(R u39 Z1984 39),Z6678,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2784,Z7697,Z2784,Z2784⟩⟩,⟨⟨(R Z297 u72 72),Z3882,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1412,Z5988,Z1412,Z1412⟩,⟨(R u108 Z2219 108),Z6859,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z2952⟩,⟨⟨(R u76 Z593 76),(R (R Z4842 u8 8) u72 72),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1566 29),Z6204,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7209,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3245⟩,⟨⟨(R Z988 u81 81),Z5176,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1837,Z6436,Z1837,Z1837⟩,⟨(R u49 Z2587 49),(R Z7459 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3733,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1309,Z5746,Z1309,Z1309⟩,⟨Z2042,Z6742,Z2042,Z2042⟩,⟨(R Z2834 u103 103),Z7743,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R (R Z4765 u8 8) u60 60) u72 72) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1476 29),Z6026,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z6944 u80 80),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4864 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1625,Z6274,Z1625,Z1625⟩,⟨Z2455,Z7310,Z2455,Z2455⟩,Z3279⟩,⟨⟨(R u93 Z1077 93),Z5267,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u108 Z1859 108),Z6520,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2628,(R Z7488 u80 80),Z2628,Z2628⟩,Z3528⟩⟩,⟨⟨⟨Z141,Z3795,Z141,Z141⟩,⟨Z1348,(R (R Z5799 u60 60) u124 124),Z1348,Z1348⟩,⟨(R u109 Z2110 109),(R Z6792 u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2864 u24 24),Z7775,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4799 u8 8) u72 72),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1497 93),Z6084,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2319 109),Z7067,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3046 u124 124)⟩,⟨⟨(R Z771 u80 80),(R (R (R (R Z4898 u8 8) u60 60) u72 72) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1733 u33 33),(R Z6336 u80 80),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7400 u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3314⟩,⟨⟨Z1131,Z5472,Z1131,Z1131⟩,⟨Z1925,Z6578,Z1925,Z1925⟩,⟨(R u113 Z2719 113),Z7523,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1180 88),(R (R Z5605 u60 60) u124 124),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1966,Z6628,Z1966,Z1966⟩,⟨Z2772,Z7583,Z2772,Z2772⟩⟩,⟨⟨(R Z270 u8 8),Z3861,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1391,Z5960,Z1391,Z1391⟩,⟨(R u108 Z2178 108),Z6842,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2887,Z7840,Z2887,Z2887⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4827 u8 8) u72 72),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1533 93),Z6154,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2356 109),Z7160,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3205⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z5131,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R Z1815 u97 97),Z6398,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2553 113),(R Z7443 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3688,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),(R (R Z5706 u60 60) u124 124),(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨(R u39 Z1998 39),Z6688,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u39 Z2795 39),Z7718,(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨(R u39 Z315 39),Z3886,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u20 Z1418 20),Z5996,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u108 Z2225 108),Z6869,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R Z2969 u60 60)⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R (R (R Z4846 u8 8) u60 60) u72 72) u124 124),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u93 Z1580 93),Z6216,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2394 45),Z7263,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3259⟩,⟨⟨(R u20 Z997 20),Z5188,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1847,Z6448,Z1847,Z1847⟩,⟨(R u49 Z2591 49),(R Z7464 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1322,(R (R Z5751 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2068,Z6758,Z2068,Z2068⟩,⟨(R Z2838 u103 103),Z7754,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4770 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1485 93),Z6036,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2299 45),Z6999,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3011⟩,⟨⟨Z695,(R (R Z4872 u8 8) u72 72),Z695,Z695⟩,⟨(R Z1630 u24 24),Z6292,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2459,Z7353,Z2459,Z2459⟩,Z3293⟩,⟨⟨Z1095,(R (R Z5307 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1863,Z6534,Z1863,Z1863⟩,⟨Z2660,Z7495,Z2660,Z2660⟩,Z3534⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3814,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1354,(R (R Z5815 u60 60) u124 124),Z1354,Z1354⟩,⟨(R u109 Z2122 109),Z6800,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2871,Z7786,Z2871,Z2871⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4804 u8 8) u72 72),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u29 Z1501 29),(R Z6110 u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2323 109),Z7082,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3050 u124 124)⟩,⟨⟨Z776,(R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124),Z776,Z776⟩,⟨Z1751,(R Z6346 u80 80),Z1751,Z1751⟩,⟨(R u113 Z2511 113),(R Z7406 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3318⟩,⟨⟨(R u88 Z1135 88),(R (R Z5503 u60 60) u124 124),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1937,Z6586,Z1937,Z1937⟩,⟨Z2748,Z7535,Z2748,Z2748⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨Z35,Z3651,Z35,Z35⟩,⟨(R u88 Z1184 88),(R (R Z5650 u60 60) u124 124),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1972,Z6660,Z1972,Z1972⟩,⟨Z2776,Z7607,Z2776,Z2776⟩⟩,⟨⟨Z283,Z3874,Z283,Z283⟩,⟨Z1401,Z5968,Z1401,Z1401⟩,⟨Z2203,Z6848,Z2203,Z2203⟩,⟨(R u113 Z2921 113),Z7849,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4833 u8 8) u72 72),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1552,Z6166,Z1552,Z1552⟩,⟨(R u109 Z2360 109),Z7170,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3209⟩,⟨⟨(R u20 Z942 20),(R (R Z5145 u60 60) u124 124),(R u20 Z942 20),(R u20 Z942 20)⟩,⟨Z1821,Z6412,Z1821,Z1821⟩,⟨(R u113 Z2557 113),(R Z7448 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1261 29),Z5723,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2030,Z6700,Z2030,Z2030⟩,⟨(R u39 Z2804 39),Z7730,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z343,(R (R Z4755 u8 8) u72 72),Z343,Z343⟩,⟨(R u76 Z1445 76),Z6008,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2241,Z6874,Z2241,Z2241⟩,Z2979⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z4850 u8 8) u72 72),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u93 Z1590 93),Z6231,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2398 45),Z7278,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3264⟩,⟨⟨(R u20 Z1004 20),Z5221,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1851,Z6500,Z1851,Z1851⟩,⟨(R u113 Z2605 113),(R Z7474 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1330,Z5760,Z1330,Z1330⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6782 u80 80),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2842,Z7759,Z2842,Z2842⟩⟩,⟨⟨Z455,(R (R Z4774 u8 8) u72 72),Z455,Z455⟩,⟨(R u93 Z1489 93),Z6063,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2306 45),Z7011,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3020 u60 60)⟩,⟨⟨(R Z720 u80 80),(R (R Z4885 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u88 Z1643 88),(R Z6310 u80 80),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u108 Z2472 108),Z7362,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3300⟩,⟨⟨(R Z1117 u24 24),(R (R Z5440 u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6548,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2677 u84 84),Z7513,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3827,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1358,(R (R Z5850 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2156,Z6807,Z2156,Z2156⟩,⟨(R u88 Z2875 88),Z7794,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4811 u8 8) u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1505 29),Z6126,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2328 109),Z7087,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z793,Z5072,Z793,Z793⟩,⟨(R Z1760 u97 97),Z6358,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2522,(R Z7412 u80 80),Z2522,Z2522⟩,Z3326⟩,⟨⟨Z1146,Z5526,Z1146,Z1146⟩,⟨Z1946,Z6596,Z1946,Z1946⟩,⟨Z2754,Z7540,Z2754,Z2754⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3672,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1229 88),Z5656,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1976,Z6670,Z1976,Z1976⟩,⟨Z2780,Z7622,Z2780,Z2780⟩⟩,⟨⟨Z293,Z3878,Z293,Z293⟩,⟨Z1408,Z5976,Z1408,Z1408⟩,⟨(R Z2211 u44 44),Z6854,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u113 Z2934 113)⟩,⟨⟨Z551,(R (R Z4837 u8 8) u72 72),Z551,Z551⟩,⟨(R u29 Z1556 29),Z6190,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2364 109),(R Z7200 u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3234⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R Z5162 u60 60) u124 124),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1828,Z6426,Z1828,Z1828⟩,⟨(R u49 Z2577 49),(R Z7453 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3718,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1292 93),Z5737,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z2035 39),Z6712,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2818,Z7736,Z2818,Z2818⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4759 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1469 29),Z6016,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6887,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z2991⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1594 93),Z6252,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2420 109),(R Z7299 u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3272⟩,⟨⟨(R u29 Z1044 29),Z5248,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u108 Z1855 108),Z6512,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2615 113),(R Z7481 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1343,Z5784,Z1343,Z1343⟩,⟨(R Z2082 u72 72),(R Z6787 u80 80),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2851,Z7771,Z2851,Z2851⟩⟩,⟨⟨Z478,(R (R Z4780 u8 8) u72 72),Z478,Z478⟩,⟨(R u93 Z1493 93),Z6072,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),Z7022,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3038⟩,⟨⟨Z729,(R (R Z4890 u8 8) u72 72),Z729,Z729⟩,⟨Z1712,(R Z6326 u80 80),Z1712,Z1712⟩,⟨(R u49 Z2491 49),Z7385,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3310⟩,⟨⟨(R Z1121 u24 24),Z5457,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z1905 109),Z6560,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),Z7519,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3843,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1369,(R (R Z5866 u60 60) u124 124),Z1369,Z1369⟩,⟨(R u108 Z2164 108),Z6817,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u88 Z2879 88),Z7807,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z505,(R (R Z4816 u8 8) u72 72),Z505,Z505⟩,⟨(R u29 Z1509 29),Z6134,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2332 45),Z7094,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3169⟩,⟨⟨(R u20 Z894 20),Z5100,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1765,Z6368,Z1765,Z1765⟩,⟨(R u49 Z2527 49),(R Z7422 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3337⟩,⟨⟨(R Z1170 u24 24),(R (R Z5556 u60 60) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1951,Z6610,Z1951,Z1951⟩,⟨Z2760,Z7544,Z2760,Z2760⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1177 88),Z5594,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1961,Z6622,Z1961,Z1961⟩,⟨Z2769,Z7559,Z2769,Z2769⟩⟩,⟨⟨Z264,Z3854,Z264,Z264⟩,⟨Z1383,Z5954,Z1383,Z1383⟩,⟨(R u108 Z2175 108),Z6838,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u88 Z2884 88),Z7833,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4824 u8 8) u72 72),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1530 93),Z6148,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2337 45),Z7148,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3183⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R Z5124 u60 60) u124 124),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6382,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2550 113),(R Z7439 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3680,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R Z1249 u84 84) 88),(R (R Z5695 u60 60) u124 124),(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨(R u39 Z1987 39),Z6680,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2785,Z7699,Z2785,Z2785⟩⟩,⟨⟨(R Z299 u72 72),Z3883,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1413,Z5990,Z1413,Z1413⟩,⟨(R u108 Z2220 108),Z6860,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z2956⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R (R Z4843 u8 8) u72 72),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u29 Z1567 29),Z6210,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2385 45),Z7257,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3246⟩,⟨⟨(R u20 Z991 20),Z5177,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1842 u44 44),Z6440,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u49 Z2588 49),(R Z7460 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3735,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1311,(R (R Z5747 u60 60) u124 124),Z1311,Z1311⟩,⟨Z2044,Z6743,Z2044,Z2044⟩,⟨Z2835,Z7744,Z2835,Z2835⟩⟩,⟨⟨Z429,(R (R Z4766 u8 8) u72 72),Z429,Z429⟩,⟨(R u29 Z1477 29),Z6028,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6950,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,Z2997⟩,⟨⟨Z671,(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124),Z671,Z671⟩,⟨(R Z1627 u24 24),Z6276,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2456 u44 44),Z7311,(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3280⟩,⟨⟨(R u93 Z1082 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1860,Z6524,Z1860,Z1860⟩,⟨(R u20 Z2644 20),Z7490,(R u20 Z2644 20),(R u20 Z2644 20)⟩,Z3530⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3799,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1350,Z5800,Z1350,Z1350⟩,⟨(R u109 Z2115 109),Z6793,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2867,Z7782,Z2867,Z2867⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4800 u8 8) u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1498 93),Z6086,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2320 109),(R Z7068 u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3047 u124 124)⟩,⟨⟨(R Z772 u80 80),(R (R Z4899 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1735 u33 33),(R Z6338 u80 80),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2506 113),(R Z7402 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3315 u124 124)⟩,⟨⟨(R u88 Z1132 88),Z5474,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1930,Z6580,Z1930,Z1930⟩,⟨(R u113 Z2720 113),Z7525,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1181 88),(R (R Z5614 u60 60) u124 124),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1967,Z6654,Z1967,Z1967⟩,⟨Z2773,Z7587,Z2773,Z2773⟩⟩,⟨⟨(R Z273 u8 8),Z3866,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1394,Z5962,Z1394,Z1394⟩,⟨Z2182,Z6843,Z2182,Z2182⟩,⟨Z2893,Z7844,Z2893,Z2893⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4828 u8 8) u72 72),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1534 93),Z6155,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2357 109),Z7165,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3206⟩,⟨⟨(R Z934 u81 81),(R (R Z5135 u60 60) u124 124),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6400,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2554 113),(R Z7444 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3691,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),Z5713,(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨(R u39 Z1999 39),Z6692,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2796,Z7721,Z2796,Z2796⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4751 u8 8) u72 72),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u20 Z1424 20),Z5998,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2231,Z6871,Z2231,Z2231⟩,(R Z2970 u60 60)⟩,⟨⟨(R u76 Z605 76),(R (R Z4847 u8 8) u72 72),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1581 93),Z6218,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2395 45),Z7264,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3260⟩,⟨⟨(R u20 Z998 20),(R (R Z5190 u60 60) u124 124),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1848,Z6494,Z1848,Z1848⟩,⟨(R u113 Z2602 113),(R Z7465 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1323,Z5757,Z1323,Z1323⟩,⟨Z2070,Z6774,Z2070,Z2070⟩,⟨(R Z2839 u103 103),Z7756,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4771 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1486 93),Z6052,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2300 45),Z7004,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3016⟩,⟨⟨Z696,(R (R (R (R Z4873 u8 8) u60 60) u72 72) u124 124),Z696,Z696⟩,⟨(R Z1631 u24 24),(R Z6294 u80 80),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2460 u44 44),Z7354,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3294⟩,⟨⟨Z1101,(R (R Z5310 u60 60) u124 124),Z1101,Z1101⟩,⟨(R u108 Z1864 108),Z6536,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2666,Z7496,Z2666,Z2666⟩,Z3536⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3818,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1355,Z5816,Z1355,Z1355⟩,⟨(R Z2133 u97 97),Z6801,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2872,Z7789,Z2872,Z2872⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4806 u8 8) u72 72),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u29 Z1502 29),Z6114,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2324 109),Z7084,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z780,(R (R Z4903 u8 8) u72 72),Z780,Z780⟩,⟨Z1755,(R Z6348 u80 80),Z1755,Z1755⟩,⟨(R u113 Z2512 113),(R Z7408 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3319⟩,⟨⟨(R u88 Z1137 88),(R (R Z5506 u60 60) u124 124),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1940,Z6588,Z1940,Z1940⟩,⟨Z2749,Z7536,Z2749,Z2749⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3652,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1190,(R (R Z5651 u60 60) u124 124),Z1190,Z1190⟩,⟨Z1973,Z6662,Z1973,Z1973⟩,⟨Z2777,Z7618,Z2777,Z2777⟩⟩,⟨⟨Z290,Z3875,Z290,Z290⟩,⟨Z1402,(R Z5970 u80 80),Z1402,Z1402⟩,⟨Z2205,Z6850,Z2205,Z2205⟩,⟨(R u113 Z2927 113),Z7850,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4834 u8 8) u72 72),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1553,Z6168,Z1553,Z1553⟩,⟨(R u109 Z2361 109),(R Z7192 u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3211⟩,⟨⟨(R Z962 u17 17),Z5146,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1822,Z6416,Z1822,Z1822⟩,⟨(R u113 Z2558 113),(R Z7450 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1281 93),Z5724,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2031 39),Z6701,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u39 Z2807 39),Z7732,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4756 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u76 Z1451 76),Z6010,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u108 Z2269 108),Z6876,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z2982⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z4852 u8 8) u72 72),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1591 93),Z6232,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2409 109),Z7280,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3266⟩,⟨⟨(R u20 Z1005 20),(R (R Z5232 u60 60) u124 124),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u108 Z1852 108),Z6502,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2612 113),(R Z7476 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1335,Z5775,Z1335,Z1335⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z6783 u80 80),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2843,Z7761,Z2843,Z2843⟩⟩,⟨⟨Z459,(R (R Z4775 u8 8) u72 72),Z459,Z459⟩,⟨(R u93 Z1490 93),Z6064,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2312 45),Z7012,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3023 u60 60)⟩,⟨⟨(R Z721 u80 80),(R (R (R (R Z4886 u8 8) u60 60) u72 72) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u88 Z1647 88),(R Z6314 u80 80),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u108 Z2473 108),Z7364,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3304⟩,⟨⟨(R Z1118 u24 24),Z5443,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u45 Z1879 45),Z6550,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7514,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3829,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1359,(R (R Z5851 u60 60) u124 124),Z1359,Z1359⟩,⟨(R Z2157 u44 44),Z6812,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u88 Z2876 88),Z7803,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4812 u8 8) u72 72),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1506 29),Z6128,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2329,Z7089,Z2329,Z2329⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R Z799 u8 8) u12 12),Z5090,(R (R Z799 u8 8) u12 12),(R (R Z799 u8 8) u12 12)⟩,⟨(R Z1761 u97 97),Z6360,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2523 49),(R Z7415 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3327⟩,⟨⟨Z1148,Z5531,Z1148,Z1148⟩,⟨Z1947,Z6600,Z1947,Z1947⟩,⟨Z2755,Z7541,Z2755,Z2755⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3674,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1231 88),(R (R Z5660 u60 60) u124 124),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u39 Z1978 39),Z6672,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2781,Z7625,Z2781,Z2781⟩⟩,⟨⟨(R Z294 u72 72),Z3879,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1409,Z5978,Z1409,Z1409⟩,⟨(R Z2212 u44 44),Z6855,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u113 Z2939 113)⟩,⟨⟨Z556,(R (R Z4838 u8 8) u72 72),Z556,Z556⟩,⟨(R u29 Z1557 29),Z6192,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2365 109),Z7204,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3235⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z5163,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1830,Z6428,Z1830,Z1830⟩,⟨(R u49 Z2578 49),(R Z7455 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3719,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1293 93),(R (R Z5740 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2036 39),Z6734,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2822,Z7739,Z2822,Z2822⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4761 u8 8) u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1470 29),Z6018,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z6936 u80 80),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,(R Z2993 u124 124)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4857 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1595 93),Z6256,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2421 109),(R Z7301 u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3273⟩,⟨⟨(R u29 Z1051 29),(R (R Z5255 u60 60) u124 124),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1856,Z6514,Z1856,Z1856⟩,⟨(R u113 Z2616 113),(R Z7484 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1344,Z5785,Z1344,Z1344⟩,⟨Z2083,(R Z6788 u80 80),Z2083,Z2083⟩,⟨Z2852,Z7772,Z2852,Z2852⟩⟩,⟨⟨(R Z482 u12 12),(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u93 Z1494 93),Z6078,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2316 109),Z7024,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3042⟩,⟨⟨Z747,(R (R (R (R Z4891 u8 8) u60 60) u72 72) u124 124),Z747,Z747⟩,⟨Z1723,(R Z6328 u80 80),Z1723,Z1723⟩,⟨(R u49 Z2492 49),Z7390,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z3311 u124 124)⟩,⟨⟨(R u88 Z1122 88),(R (R Z5461 u60 60) u124 124),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z1906 109),Z6564,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2708 113),Z7520,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3568⟩⟩,⟨⟨⟨Z244,Z3847,Z244,Z244⟩,⟨Z1370,(R (R Z5867 u60 60) u124 124),Z1370,Z1370⟩,⟨(R u108 Z2165 108),Z6830,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2880,Z7810,Z2880,Z2880⟩⟩,⟨⟨Z510,(R (R Z4817 u8 8) u72 72),Z510,Z510⟩,⟨(R u29 Z1510 29),Z6136,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2333 45),Z7101,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3179⟩,⟨⟨(R u20 Z896 20),(R (R Z5112 u60 60) u124 124),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u39 Z1770 39),Z6370,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2528 49),(R Z7434 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3339⟩,⟨⟨(R Z1171 u24 24),(R (R Z5569 u60 60) u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1953,Z6612,Z1953,Z1953⟩,⟨Z2762,Z7545,Z2762,Z2762⟩,Z3632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28049 ok28049)
