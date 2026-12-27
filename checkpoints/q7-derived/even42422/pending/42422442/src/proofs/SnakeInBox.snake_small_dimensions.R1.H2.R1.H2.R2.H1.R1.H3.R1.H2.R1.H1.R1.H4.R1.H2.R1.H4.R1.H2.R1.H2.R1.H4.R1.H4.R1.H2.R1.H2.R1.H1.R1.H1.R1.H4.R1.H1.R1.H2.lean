import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s23891 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100066027552796) (lf 90117) (lf 90117)) (node (lf 126456052375686) (lf 1130504672680280102) (lf 126456052375686) (lf 126456052375686)) (node (lf 14430134419) (lf 891820483057057824) (lf 14430134419) (lf 14430134419)) (lf 139104664576181)) (node (node (lf 13490135177) (lf 138550545711156) (lf 13490135177) (lf 13490135177)) (node (lf 31339772698647) (lf 1062963871671484496) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008925627905638600) (lf 9076770951952484466724) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 17249067233)) (node (node (lf 117110136316053) (lf 698134917183275016) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564735) (lf 8781397851398063046664) (lf 1564735) (lf 1564735)) (lf 53332287299617) (lf 3391803)) (node (node (lf 84628054252200188107210772) (lf 738675560972320788) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 57729796874249) (lf 6125057704176870785044) (lf 57729796874249) (lf 57729796874249)) (lf 16577781927) (lf 3375485))) (node (node (node (lf 1409392645) (lf 9298113862040845713436) (lf 1409392645) (lf 1409392645)) (node (lf 164933992415244) (lf 1130537658029604902) (lf 164933992415244) (lf 164933992415244)) (node (lf 134705007206597) (lf 1153040260453302304) (lf 134705007206597) (lf 134705007206597)) (lf 13798732086115580952630)) (node (node (lf 10537246853) (lf 139650191573046) (lf 10537246853) (lf 10537246853)) (node (lf 100617327796375) (lf 1071984265065775208) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056413) (lf 8707908129171172032550) (lf 2056413) (lf 2056413)) (lf 3178761)) (node (node (lf 30238650327059) (lf 891797947497889800) (lf 30238650327059) (lf 30238650327059)) (node (lf 2105529) (lf 8781695088973470040072) (lf 2105529) (lf 2105529)) (lf 843877) (lf 3293511)) (node (node (lf 972878684850651272) (lf 1130537656821645332) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 119310502109321) (lf 8560181044298291658772) (lf 119310502109321) (lf 119310502109321)) (lf 16040943787) (lf 7379400274593406222360))) (node (node (node (lf 1105927) (lf 8265060166213724373022) (lf 1105927) (lf 1105927)) (node (lf 16308953267) (lf 1130537659237564472) (lf 16308953267) (lf 16308953267)) (node (lf 122610110881943) (lf 7231952429390097743908) (lf 122610110881943) (lf 122610110881943)) (lf 2056435)) (node (node (lf 1155209) (lf 139651667968076) (lf 1155209) (lf 1155209)) (node (lf 12416622745) (lf 1130537662861443182) (lf 12416622745) (lf 12416622745)) (node (lf 6510321693) (lf 8560226106682844512324) (lf 6510321693) (lf 6510321693)) (lf 3277077)) (node (node (lf 118209782161559) (lf 1153006725885853704) (lf 118209782161559) (lf 118209782161559)) (node (lf 1026932878649892996) (lf 8560027917512914272268) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7852564549) (lf 3342681)) (node (node (lf 8117414155484147122316) (lf 1098963531296833558) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 42336231399437) (lf 8560027923010472411158) (lf 42336231399437) (lf 42336231399437)) (lf 1957999) (lf 100065759117336))) (node (node (node (lf 11208351879) (lf 9372080983420424912926) (lf 11208351879) (lf 11208351879)) (node (lf 134702591025331) (lf 1107993270875504708) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332287332425) (lf 7674737337554715590692) (lf 53332287332425) (lf 53332287332425)) (lf 115457138711704186634747966)) (node (node (lf 46732801155093) (lf 123159664394326) (lf 46732801155093) (lf 46732801155093)) (node (lf 2056371) (lf 891787497707929608) (lf 2056371) (lf 2056371)) (node (lf 16980353181) (lf 9076897092324469669996) (lf 16980353181) (lf 16980353181)) (lf 3490079)) (node (node (lf 18143619768329) (lf 698139315632504846) (lf 18143619768329) (lf 18143619768329)) (node (lf 57729259987013) (lf 6125057700878335901710) (lf 57729259987013) (lf 57729259987013)) (lf 7047274567) (lf 3408241)) (node (node (lf 1297089471455674392) (lf 747687708499165220) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 8707854107422429315212) (lf 1044925280483049504) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8657903697) (lf 116558433779736)))) (node (node (node (node (lf 1106053) (lf 109961632350236) (lf 1106053) (lf 1106053)) (node (lf 7046750245) (lf 1130512369261789222) (lf 7046750245) (lf 7046750245)) (node (lf 64327403610133) (lf 1107993268392067104) (lf 64327403610133) (lf 64327403610133)) (lf 1135041812513980628)) (node (node (lf 9597722763) (lf 7822338321638029361206) (lf 9597722763) (lf 9597722763)) (node (lf 93694038668630720082395158) (lf 1130538760359821392) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1008925627905540248) (lf 9076843009546522525732) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3187075)) (node (node (lf 117110136283269) (lf 698139315229851656) (lf 117110136283269) (lf 117110136283269)) (node (lf 516127) (lf 8781478916191355863048) (lf 516127) (lf 516127)) (lf 106389051217826615441096736) (lf 3350935)) (node (node (lf 101715094462601) (lf 882790749048438804) (lf 101715094462601) (lf 101715094462601)) (node (lf 128106595147973) (lf 7969732111551181389844) (lf 128106595147973) (lf 128106595147973)) (lf 128108541542600) (lf 3473789))) (node (node (node (lf 4630814725) (lf 139648446742556) (lf 4630814725) (lf 4630814725)) (node (lf 166030416855054) (lf 882806692436803640) (lf 166030416855054) (lf 166030416855054)) (node (lf 9003002018649834406036) (lf 1108016358136594464) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140204310323415)) (node (node (lf 918820095354028164) (lf 116561655005256) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 7010591510958326464662) (lf 1108013062084804712) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056415) (lf 9445795906519405789222) (lf 2056415) (lf 2056415)) (lf 3326217)) (node (node (lf 84023517438318590189256710) (lf 972862740790706184) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 46734143692805) (lf 6051207673089068548108) (lf 46734143692805) (lf 46734143692805)) (lf 1892581) (lf 3490125)) (node (node (lf 1302683) (lf 738675561106538518) (lf 1302683) (lf 1302683)) (node (lf 128107132035209) (lf 738672804677025814) (lf 128107132035209) (lf 128107132035209)) (lf 893029) (lf 85772107743256))) (node (node (node (lf 4764803079) (lf 117658348077086) (lf 4764803079) (lf 4764803079)) (node (lf 64325255864371) (lf 1130512371275055172) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116066455) (lf 8560118002699601379364) (lf 135804116066455) (lf 135804116066455)) (lf 114852675792889672658419772)) (node (node (lf 114358739894408) (lf 9298113888429124780108) (lf 114358739894408) (lf 114358739894408)) (node (lf 11585104751533025017882) (lf 1153059509691744372) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 8389369933) (lf 9076861041537218084932) (lf 8389369933) (lf 8389369933)) (lf 3326231)) (node (node (lf 118208171532423) (lf 738675560435449868) (lf 118208171532423) (lf 118208171532423)) (node (lf 1468220762355195910) (lf 9445471633052583362572) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 16443580645) (lf 3375457)) (node (node (lf 86441664369572614550798350) (lf 90168208162848) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 59928551661581) (lf 8781478923887937257494) (lf 59928551661581) (lf 59928551661581)) (lf 16040935654) (lf 8265042148516679974936))) (node (node (node (lf 13356032135) (lf 109963242962996) (lf 13356032135) (lf 13356032135)) (node (lf 103916265447573) (lf 972886381565771846) (lf 103916265447573) (lf 103916265447573)) (node (lf 103971162662587912732344344) (lf 8781541981979301953572) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 141304358953199)) (node (node (lf 83418980840616371656237060) (lf 1835104) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 499765) (lf 1107960283042938888) (lf 499765) (lf 499765)) (lf 8523604055) (lf 3375405)) (node (node (lf 48929945346057) (lf 882790748645785614) (lf 48929945346057) (lf 48929945346057)) (node (lf 44535120453641) (lf 7674584203072756809742) (lf 44535120453641) (lf 44535120453641)) (lf 7449927719) (lf 3195253)) (node (node (lf 125906229436549) (lf 891802896575283236) (lf 125906229436549) (lf 125906229436549)) (node (lf 6510223437) (lf 1153011673150554144) (lf 6510223437) (lf 6510223437)) (lf 7986913395) (lf 139648178307096)))) (node (node (node (node (lf 1204359) (lf 112160655638556) (lf 1204359) (lf 1204359)) (node (lf 3825508361) (lf 1130522264866586662) (lf 3825508361) (lf 3825508361)) (node (lf 102762974708232082422267924) (lf 1044949469739221024) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 9298262528114529304756)) (node (node (lf 1155085) (lf 116560447045686) (lf 1155085) (lf 1155085)) (node (lf 101717107957911) (lf 1130533263338471512) (lf 101717107957911) (lf 101717107957911)) (node (lf 778323) (lf 9445795905419894161444) (lf 778323) (lf 778323)) (lf 3260675)) (node (node (lf 7822230218758660702340) (lf 85221278220296) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564831) (lf 7969876220142187741192) (lf 1564831) (lf 1564831)) (lf 106390194929469984315408416) (lf 3227973)) (node (node (lf 119307280490633) (lf 1130517865612050452) (lf 119307280490633) (lf 119307280490633)) (node (lf 114912455614601) (lf 9076536755975767752724) (lf 114912455614601) (lf 114912455614601)) (lf 15638249672) (lf 3383707))) (node (node (node (lf 13221568645) (lf 98966650126366) (lf 13221568645) (lf 13221568645)) (node (lf 3691421747) (lf 972878684984377400) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 7231871364596804927524) (lf 1761367) (lf 1761367)) (lf 1144050111280365750)) (node (node (lf 1215988393071165446) (lf 116561655005256) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1515577) (lf 1071986464089030764) (lf 1515577) (lf 1515577)) (node (lf 1728667) (lf 8781695115361749106744) (lf 1728667) (lf 1728667)) (lf 3260685)) (node (node (lf 87421443301523) (lf 1062934733338279944) (lf 87421443301523) (lf 87421443301523)) (node (lf 117111747322053) (lf 1062926485121400844) (lf 117111747322053) (lf 117111747322053)) (lf 1990887) (lf 3391829)) (node (node (lf 18143888187405) (lf 891797948437413910) (lf 18143888187405) (lf 18143888187405)) (node (lf 8560226109437932765320) (lf 1071939182068498454) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8389501005) (lf 7895918115857467949080))) (node (node (node (lf 2617434119) (lf 7896161313535881281566) (lf 2617434119) (lf 2617434119)) (node (lf 64325255864341) (lf 1130522266879852612) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076770979996205891734) (lf 9445561718239270469668) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 141304224719085)) (node (node (lf 12013707411) (lf 123158993305676) (lf 12013707411) (lf 12013707411)) (node (lf 1548443) (lf 6124985639985762959368) (lf 1548443) (lf 1548443)) (node (lf 15101305037) (lf 9076861042636729712710) (lf 15101305037) (lf 15101305037)) (lf 3391773)) (node (node (lf 7896026205551489900690) (lf 1130517865075179532) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 126458200129735) (lf 7969930265536739541004) (lf 126458200129735) (lf 126458200129735)) (lf 15906676933) (lf 3514795)) (node (node (lf 999903581552459918) (lf 127553751547936) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 130306155323589) (lf 9445777883324803252246) (lf 130306155323589) (lf 130306155323589)) (lf 8657952877) (lf 9298077831044803428376))) (node (node (node (lf 4899151881) (lf 9371864822732938641460) (lf 4899151881) (lf 4899151881)) (node (lf 134702322458773) (lf 1062958374113345606) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709622509781) (lf 8707800041680603316260) (lf 123709622509781) (lf 123709622509781)) (lf 9445881521099197104318)) (node (node (lf 99516339626131) (lf 117661971955796) (lf 99516339626131) (lf 99516339626131)) (node (lf 1024061) (lf 7969732104954111623176) (lf 1024061) (lf 1024061)) (lf 17114603743) (lf 3359023)) (node (node (lf 48930482233365) (lf 1130517865209397262) (lf 48930482233365) (lf 48930482233365)) (node (lf 48933703852101) (lf 8781388847497343172622) (lf 48933703852101) (lf 48933703852101)) (lf 16040927463) (lf 3211639)) (node (node (lf 125356406513796) (lf 1130517866685792292) (lf 125356406513796) (lf 125356406513796)) (node (lf 15101206733) (lf 1044926379994693664) (lf 15101206733) (lf 15101206733)) (lf 16577880243) (lf 7822131141761518780444)))) (node (node (node (node (lf 872488965) (lf 1277980) (lf 872488965) (lf 872488965)) (node (lf 15704875146) (lf 1130533259983028262) (lf 15704875146) (lf 15704875146)) (node (lf 134705007239381) (lf 1153035862406725664) (lf 134705007239381) (lf 134705007239381)) (lf 69826975031351)) (node (node (lf 9887797112474035109892) (lf 139650191573046) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 135802505339063) (lf 1130538760896692312) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584825608356753915930) (lf 8707691956389057855526) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3416479)) (node (node (lf 47830433718291) (lf 828747552714588168) (lf 47830433718291) (lf 47830433718291)) (node (lf 17114325151) (lf 8560181037701221892104) (lf 17114325151) (lf 17114325151)) (lf 1153045214564942040) (lf 3162439)) (node (node (lf 972861642219094152) (lf 1130531059751780372) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 119311039013061) (lf 7305793440084505690132) (lf 119311039013061) (lf 119311039013061)) (lf 16040960235) (lf 3506559))) (node (node (node (lf 11074183301) (lf 109961766567966) (lf 11074183301) (lf 11074183301)) (node (lf 12282405043) (lf 1062950677531951160) (lf 12282405043) (lf 12282405043)) (node (lf 65427317907527) (lf 8560036937906308562980) (lf 65427317907527) (lf 65427317907527)) (lf 1024123)) (node (node (lf 1171597) (lf 139651399532616) (lf 1171597) (lf 1171597)) (node (lf 3825639449) (lf 1108015261108060268) (lf 3825639449) (lf 3825639449)) (node (lf 1810525) (lf 7674737355146901635140) (lf 1810525) (lf 1810525)) (lf 3244303)) (node (node (lf 100615985504407) (lf 1098963530357309448) (lf 100615985504407) (lf 100615985504407)) (node (lf 125908377247941) (lf 7231862344203410636812) (lf 125908377247941) (lf 125908377247941)) (lf 7852597349) (lf 3178841)) (node (node (lf 846763051944411276) (lf 1130531059885998102) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1663051) (lf 7231862349700968775702) (lf 1663051) (lf 1663051)) (lf 138554371817700) (lf 98966247473176))) (node (node (node (lf 10134560903) (lf 117658348077086) (lf 10134560903) (lf 10134560903)) (node (lf 93091568025198314593337364) (lf 1130533261996294212) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348821) (lf 8560172045895129923620) (lf 53332287348821) (lf 53332287348821)) (lf 9445872513899808129212)) (node (node (lf 46730922074131) (lf 117661971955796) (lf 46730922074131) (lf 46730922074131)) (node (lf 1564827) (lf 738665108095631368) (lf 1564827) (lf 1564827)) (node (lf 16980353237) (lf 8781695132953935151192) (lf 16980353237) (lf 16980353237)) (lf 3522845)) (node (node (lf 1253401) (lf 1130533258238197772) (lf 1253401) (lf 1253401)) (node (lf 126458200121478) (lf 6051207674188580175886) (lf 126458200121478) (lf 126458200121478)) (lf 15369543845) (lf 3309923)) (node (node (lf 53328528793625) (lf 134150821412896) (lf 53328528793625) (lf 53328528793625)) (node (lf 8707854109071898132676) (lf 882795691481792544) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8657952849) (lf 1245208))) (node (node (node (lf 110511187370119) (lf 139650057355316) (lf 110511187370119) (lf 110511187370119)) (node (lf 9002839869819446395028) (lf 1130538759688732742) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441666201) (lf 9445669804630327558180) (lf 119311441666201) (lf 119311441666201)) (lf 70927023841377)) (node (node (lf 99516339658901) (lf 138552827412566) (lf 99516339658901) (lf 99516339658901)) (node (lf 2072765) (lf 6789149491433807593480) (lf 2072765) (lf 2072765)) (lf 17114587295) (lf 3326259)) (node (node (lf 31338296188937) (lf 1062934733740933134) (lf 31338296188937) (lf 31338296188937)) (node (lf 48933166948361) (lf 9076861011850404134926) (lf 48933166948361) (lf 48933166948361)) (lf 16577847527) (lf 3342711)) (node (node (lf 843815) (lf 1071946881670430756) (lf 843815) (lf 843815)) (node (lf 5839167571) (lf 936849882931986464) (lf 5839167571) (lf 5839167571)) (lf 13724936101522781798452) (lf 7527082315773431414812))))) (node (node (node (node (node (lf 155653) (lf 7896026204447548293148) (lf 155653) (lf 155653)) (node (lf 126456052375686) (lf 882796796832153638) (lf 126456052375686) (lf 126456052375686)) (node (lf 1744981) (lf 936856480001851424) (lf 1744981) (lf 1744981)) (lf 139104664461525)) (node (node (lf 900803497552822404) (lf 139650057355316) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 65424767508503) (lf 1130533262801600592) (lf 65424767508503) (lf 65424767508503)) (node (lf 8265118743802991411352) (lf 8707908128071660404772) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 17249050849)) (node (node (lf 99516339626117) (lf 1130480481410842632) (lf 99516339626117) (lf 99516339626117)) (node (lf 516151) (lf 9445480638052814864392) (lf 516151) (lf 516151)) (lf 70925010280481) (lf 3440955)) (node (node (lf 84628054252196339615170568) (lf 747682760227078164) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 57730333745161) (lf 7231862348601457147924) (lf 57730333745161) (lf 57730333745161)) (lf 15503777959) (lf 3391869))) (node (node (node (lf 2483134469) (lf 117658213859356) (lf 2483134469) (lf 2483134469)) (node (lf 1351139265865875468) (lf 1107976778201088038) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 134704470204565) (lf 1071984262045827104) (lf 134704470204565) (lf 134704470204565)) (lf 113039213249465437307715638)) (node (node (lf 13758472325) (lf 112163608428616) (lf 13758472325) (lf 13758472325)) (node (lf 135801968418967) (lf 1130534363923857512) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810587) (lf 8781695105466144456742) (lf 1810587) (lf 1810587)) (lf 3211529)) (node (node (lf 47830836371475) (lf 1130512367248523272) (lf 47830836371475) (lf 47830836371475)) (node (lf 140750240579768) (lf 9076861008551869251592) (lf 140750240579768) (lf 140750240579768)) (lf 942181) (lf 3342663)) (node (node (lf 237595) (lf 1107970730417373204) (lf 237595) (lf 237595)) (node (lf 128106595131529) (lf 8560226080294565445652) (lf 128106595131529) (lf 128106595131529)) (lf 15772246187) (lf 7526974227183351070744))) (node (node (node (lf 1006706695) (lf 112160789856286) (lf 1006706695) (lf 1006706695)) (node (lf 1089971177462849682) (lf 1153022670079524920) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 135804250415303) (lf 7305739405685070168100) (lf 135804250415303) (lf 135804250415303)) (lf 2056427)) (node (node (lf 14026907785) (lf 7896161338824648720460) (lf 14026907785) (lf 14026907785)) (node (lf 101717040857240) (lf 1130538762373087342) (lf 101717040857240) (lf 101717040857240)) (node (lf 6241820749) (lf 8560262135479863541828) (lf 6241820749) (lf 6241820749)) (lf 3162391)) (node (node (lf 100615985488019) (lf 1153059502443986952) (lf 100615985488019) (lf 100615985488019)) (node (lf 1026937276696404100) (lf 8781388846397831544844) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7852564517) (lf 3359067)) (node (node (lf 1302559) (lf 1107970730551590934) (lf 1302559) (lf 1302559)) (node (lf 59928820162629) (lf 8707601875600417259542) (lf 59928820162629) (lf 59928820162629)) (lf 1040495) (lf 9371765728147973521432))) (node (node (node (lf 13355835527) (lf 7527091336166825705524) (lf 13355835527) (lf 13355835527)) (node (lf 134702322573477) (lf 1130538759554515012) (lf 134702322573477) (lf 134702322573477)) (node (lf 53332287332377) (lf 7969885242734605287460) (lf 53332287332377) (lf 53332287332377)) (lf 115457138711704186634616894)) (node (node (lf 46732801187861) (lf 1753174) (lf 46732801187861) (lf 46732801187861)) (node (lf 2056363) (lf 936823494652723208) (lf 2056363) (lf 2056363)) (node (lf 6510338135) (lf 9445831973799331790956) (lf 6510338135) (lf 6510338135)) (lf 3178785)) (node (node (lf 31338296188951) (lf 698140415144149006) (lf 31338296188951) (lf 31338296188951)) (node (lf 40136939708425) (lf 6789140487533087719438) (lf 40136939708425) (lf 40136939708425)) (lf 7047274535) (lf 3457393)) (node (node (lf 1297089471455658008) (lf 747687706351681572) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 8707854109071898083468) (lf 1062939679260966944) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1657395038999380072) (lf 8265105198911463276568)))) (node (node (node (node (lf 1138821) (lf 112160655638556) (lf 1138821) (lf 1138821)) (node (lf 3825524745) (lf 936839992360697894) (lf 3825524745) (lf 3825524745)) (node (lf 64327135043605) (lf 1044943972181000224) (lf 64327135043605) (lf 64327135043605)) (lf 1135041812513980596)) (node (node (lf 11476770955) (lf 7896125297933001785398) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730989123407855654) (lf 1044953871208480856) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1008925627771322520) (lf 9445777891021384646692) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3195139)) (node (node (lf 6641530511650192507012) (lf 1130484879457419272) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1040447) (lf 9445561702846107680776) (lf 1040447) (lf 1040447)) (lf 106390194929471084095537184) (lf 3547567)) (node (node (lf 119307280507017) (lf 891797948303196180) (lf 119307280507017) (lf 119307280507017)) (node (lf 110514274869385) (lf 8560027921910960783380) (lf 110514274869385) (lf 110514274869385)) (lf 15638249700) (lf 3506557))) (node (node (node (lf 9463472261) (lf 7527082316872943042590) (lf 9463472261) (lf 9463472261)) (node (lf 166033638277158) (lf 891813891691561016) (lf 166033638277158) (lf 166033638277158)) (node (lf 9002984002601856041108) (lf 1108019656671526944) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 140204310323383)) (node (node (lf 1171471) (lf 117661166649416) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925158) (lf 1130538761970434152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826971) (lf 9076870032243798425638) (lf 1826971) (lf 1826971)) (lf 3178765)) (node (node (lf 84023517546404981246148614) (lf 1130522262853320712) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11953868503918762827780) (lf 738667307118886924) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 1925349) (lf 3178833)) (node (node (lf 1269907) (lf 747682760361295894) (lf 1269907) (lf 1269907)) (node (lf 128107668906121) (lf 747680004065984534) (lf 128107668906121) (lf 128107668906121)) (lf 8389501005) (lf 7379409281792660979736))) (node (node (node (lf 1543626759) (lf 123155906297886) (lf 1543626759) (lf 1543626759)) (node (lf 29140480991253) (lf 936856485035114564) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571270) (lf 8707691955289546227748) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 114852675792889672658288700)) (node (node (lf 1204243) (lf 8265105227498765598796) (lf 1204243) (lf 1204243)) (node (lf 1564861) (lf 1153059509825962102) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 8560226107782356140102) (lf 6241755165) (lf 6241755165)) (lf 3375385)) (node (node (lf 118209782210711) (lf 747682759690207244) (lf 118209782210711) (lf 118209782210711)) (node (lf 1468229558448218118) (lf 8560036924712169029644) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 15638241477) (lf 3408225)) (node (node (lf 855771350710796430) (lf 91269867290656) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 100344237589254090412032012) (lf 8560226081394077073430) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 17047609578) (lf 109961363914776))) (node (node (node (lf 7305658333200028598407) (lf 7822338320538517733428) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716973625493) (lf 1130522267014070342) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691760790363645214744) (lf 9002902910864219226148) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 9445881521099734106334)) (node (node (lf 86321931657363) (lf 2064508) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094074909) (lf 6125057697579801018376) (lf 4094074909) (lf 4094074909)) (lf 6376054815) (lf 3391789)) (node (node (lf 48932092846103) (lf 1130511268139532302) (lf 48932092846103) (lf 48932092846103)) (node (lf 57730333745223) (lf 7969732108252646506510) (lf 57730333745223) (lf 57730333745223)) (lf 7986798663) (lf 3277173)) (node (node (lf 12080947332) (lf 1130512369127571492) (lf 12080947332) (lf 12080947332)) (node (lf 6510223433) (lf 828753594659684384) (lf 6510223433) (lf 6510223433)) (lf 16577896691) (lf 6641539521041959993372)))) (node (node (node (node (lf 1204363) (lf 9298077833243826683932) (lf 1204363) (lf 1204363)) (node (lf 7046897701) (lf 1044926383417786406) (lf 7046897701) (lf 7046897701)) (node (lf 102762974726248130400518164) (lf 1062963868517138464) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1135041811574325428)) (node (node (lf 1946263563) (lf 117659958689846) (lf 1946263563) (lf 1946263563)) (node (lf 135802102669491) (lf 1130534362850115672) (lf 135802102669491) (lf 135802102669491)) (node (lf 778315) (lf 9076870031144286797860) (lf 778315) (lf 778315)) (lf 3293443)) (node (node (lf 7822230220957885309060) (lf 738675560167014408) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2089151) (lf 8560172030501967134728) (lf 2089151) (lf 2089151)) (lf 123710025179345) (lf 3260741)) (node (node (lf 119309428007061) (lf 972862741596012564) (lf 119309428007061) (lf 119309428007061)) (node (lf 128107668906183) (lf 9445471637450629873684) (lf 128107668906183) (lf 128107668906183)) (lf 15638233288) (lf 3408255))) (node (node (node (lf 10000375941) (lf 9297969747952281223198) (lf 10000375941) (lf 10000375941)) (node (lf 3557187603) (lf 1130522266074546232) (lf 3557187603) (lf 3557187603)) (node (lf 65426915254343) (lf 7305658340891777351716) (lf 65426915254343) (lf 65426915254343)) (lf 1144050111280234678)) (node (node (lf 10671480971) (lf 9298113886230101524552) (lf 10671480971) (lf 10671480971)) (node (lf 3825655861) (lf 1130534364192292972) (lf 3825655861) (lf 3825655861)) (node (lf 2056395) (lf 9445777902016500924472) (lf 2056395) (lf 2056395)) (lf 3326221)) (node (node (lf 100615582834835) (lf 1130533257969762312) (lf 100615582834835) (lf 100615582834835)) (node (lf 125907840344261) (lf 1107962482066194444) (lf 125907840344261) (lf 125907840344261)) (lf 1990891) (lf 3424597)) (node (node (lf 85837127663781805736280084) (lf 972862741730230294) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8560262138234951729288) (lf 1107967979624333334) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139104127639757) (lf 8264852997332330070040))) (node (node (node (lf 4764917767) (lf 116558836432926) (lf 4764917767) (lf 4764917767)) (node (lf 64324987297813) (lf 1044942876092203076) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798002144061472918) (lf 7305793448880598712356) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 139104664527037)) (node (node (lf 12013723795) (lf 9298167931624653324364) (lf 12013723795) (lf 12013723795)) (node (lf 2056381) (lf 8559955857719852957704) (lf 2056381) (lf 2056381)) (node (lf 16980386013) (lf 8707836094666878156880) (lf 16980386013) (lf 16980386013)) (lf 3440925)) (node (node (lf 7896026202252887867526) (lf 1044920335097200652) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 117661167575174) (lf 8707836057283482812428) (lf 117661167575174) (lf 117661167575174)) (lf 15906676901) (lf 3539297)) (node (node (lf 8191210140077751713934) (lf 138004279394336) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 114912724033677) (lf 9076861016248450646038) (lf 114912724033677) (lf 114912724033677)) (lf 7449976913) (lf 116558433779736))) (node (node (node (lf 9740205143286557491204) (lf 116560312827956) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 6936804533563976614036) (lf 1130533262130511942) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441764553) (lf 8781587017975575740452) (lf 119311441764553) (lf 119311441764553)) (lf 9408965512754617893054)) (node (node (lf 117108525670547) (lf 9371909876321398472788) (lf 117108525670547) (lf 117108525670547)) (node (lf 8389107741) (lf 8560027915313891016712) (lf 8389107741) (lf 8389107741)) (lf 15101321375) (lf 3440943)) (node (node (lf 31337759285257) (lf 972862741193359374) (lf 31337759285257) (lf 31337759285257)) (node (lf 57729796874309) (lf 9076536752677232869390) (lf 57729796874309) (lf 57729796874309)) (lf 16577798375) (lf 3252619)) (node (node (lf 125356406513796) (lf 972867689868099620) (lf 125356406513796) (lf 125356406513796)) (node (lf 15101206729) (lf 1062940778772611104) (lf 15101206729) (lf 15101206729)) (lf 2007157) (lf 7895918118056491204636)))) (node (node (node (node (lf 1409359877) (lf 138548935098396) (lf 1409359877) (lf 1409359877)) (node (lf 164930770993164) (lf 1071947981182058534) (lf 164930770993164) (lf 164930770993164)) (node (lf 134704738771141) (lf 1062968266563715104) (lf 134704738771141) (lf 134704738771141)) (lf 13798732086116386390070)) (node (node (lf 10537246859) (lf 116560447045686) (lf 10537246859) (lf 10537246859)) (node (lf 101717107859607) (lf 1153059507812696152) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827037) (lf 9445561719338782097446) (lf 1827037) (lf 1827037)) (lf 3449251)) (node (node (lf 30238650343447) (lf 1130504670667014152) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564857) (lf 8560226073697495678984) (lf 1564857) (lf 1564857)) (lf 1153045214564942032) (lf 3211591)) (node (node (lf 972878684850667668) (lf 1062934734143586324) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 128107132035269) (lf 7674728321559367811092) (lf 128107132035269) (lf 128107132035269)) (lf 15906726091) (lf 3539327))) (node (node (node (lf 13221666949) (lf 109961766567966) (lf 13221666949) (lf 13221666949)) (node (lf 12148170899) (lf 1130533261190987832) (lf 12148170899) (lf 12148170899)) (node (lf 65426780905495) (lf 8707610890496253411364) (lf 65426780905495) (lf 65426780905495)) (lf 1040507)) (node (node (lf 1171593) (lf 116561923440716) (lf 1171593) (lf 1171593)) (node (lf 12416639157) (lf 1130538762238869612) (lf 12416639157) (lf 12416639157)) (node (lf 6510321749) (lf 7969885260326791331908) (lf 6510321749) (lf 6510321749)) (lf 3260687)) (node (node (lf 118208171548823) (lf 1130537656016338952) (lf 118208171548823) (lf 118208171548823)) (node (lf 117111747289221) (lf 7305649320498383061004) (lf 117111747289221) (lf 117111747289221)) (lf 7047258181) (lf 3211609)) (node (node (lf 990878240020267148) (lf 1062934734277804054) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15772262603) (lf 7305649325995941199894) (lf 15772262603) (lf 15772262603)) (lf 130307833233612) (lf 98966247473176))) (node (node (node (lf 11208302727) (lf 9371909846634584522782) (lf 11208302727) (lf 11208302727)) (node (lf 93091568025198314593222676) (lf 1130534361507938372) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106603545) (lf 8781532974780047196196) (lf 48934106603545) (lf 48934106603545)) (lf 9335178535360133824700)) (node (node (lf 46731190509587) (lf 1736788) (lf 46731190509587) (lf 46731190509587)) (node (lf 2056383) (lf 747672307484590088) (lf 2056383) (lf 2056383)) (node (lf 14832803997) (lf 9076861052532334362712) (lf 14832803997) (lf 14832803997)) (lf 3359007)) (node (node (lf 18143619768341) (lf 1098963530625744908) (lf 18143619768341) (lf 18143619768341)) (node (lf 1646665) (lf 738668406630514702) (lf 1646665) (lf 1646665)) (lf 1892455) (lf 3342691)) (node (node (lf 53328528777241) (lf 135250333057056) (lf 53328528777241) (lf 53328528777241)) (node (lf 8117504253868195217548) (lf 891802890870751264) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8657936489) (lf 138548666662936))) (node (node (node (lf 10268778629) (lf 7896161325630509187124) (lf 10268778629) (lf 10268778629)) (node (lf 9002857884217955877012) (lf 1130522267685158992) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622493385) (lf 8560262117887677497380) (lf 123709622493385) (lf 123709622493385)) (lf 8658083937)) (node (node (lf 117108525703317) (lf 139652339056726) (lf 117108525703317) (lf 117108525703317)) (node (lf 12685058205) (lf 7969741112153366380552) (lf 12685058205) (lf 12685058205)) (lf 1843297) (lf 3424565)) (node (node (lf 48930482233353) (lf 1098963530759962638) (lf 48930482233353) (lf 48930482233353)) (node (lf 57729259970569) (lf 6051207677487115059220) (lf 57729259970569) (lf 57729259970569)) (lf 16040911047) (lf 3449251)) (node (node (lf 12215181446) (lf 1107975678689460260) (lf 12215181446) (lf 12215181446)) (node (lf 7718215763) (lf 1044936275599491104) (lf 7718215763) (lf 7718215763)) (lf 13724936101522781667380) (lf 98966515908636))))) (node (node (node (node (node (lf 155659) (lf 100066027552796) (lf 155659) (lf 155659)) (node (lf 3825524773) (lf 1130511269750145062) (lf 3825524773) (lf 3825524773)) (node (lf 64327403610181) (lf 1044942872669356064) (lf 64327403610181) (lf 64327403610181)) (lf 139104664461493)) (node (node (lf 1138699) (lf 109963377180726) (lf 1138699) (lf 1138699)) (node (lf 65424633258023) (lf 1130534362313244752) (lf 65424633258023) (lf 65424633258023)) (node (lf 1008925627905638552) (lf 8781695104366632828964) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 141304291885280)) (node (node (lf 117108525670533) (lf 698136016694919176) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228309023) (lf 8560117987306438590472) (lf 4228309023) (lf 4228309023)) (lf 70925010214945) (lf 3473723)) (node (node (lf 84122774184073) (lf 1130494775867523092) (lf 84122774184073) (lf 84122774184073)) (node (lf 114912455614661) (lf 7305649324896429572116) (lf 114912455614661) (lf 114912455614661)) (lf 1908841) (lf 3416479))) (node (node (node (lf 4630618117) (lf 9298122869240100470812) (lf 4630618117) (lf 4630618117)) (node (lf 4228177935) (lf 1153012774474874918) (lf 4228177935) (lf 4228177935)) (node (lf 9003002018649834406084) (lf 1108013059601661984) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140204310421719)) (node (node (lf 13758603405) (lf 7822338331533634011208) (lf 13758603405) (lf 13758603405)) (node (lf 105015642742935) (lf 1099005862830047336) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827027) (lf 9445777892120896274470) (lf 1827027) (lf 1827027)) (lf 3227913)) (node (node (lf 47832447049751) (lf 936833943771676680) (lf 47832447049751) (lf 47832447049751)) (node (lf 1613893) (lf 6051171644292049518604) (lf 1613893) (lf 1613893)) (lf 942183) (lf 3391821)) (node (node (lf 253979) (lf 1153059503249293332) (lf 253979) (lf 253979)) (node (lf 128107668971721) (lf 9445705824631253565460) (lf 128107668971721) (lf 128107668971721)) (lf 1941613) (lf 85772107743256))) (node (node (node (lf 1543577607) (lf 9298077834343338311710) (lf 1543577607) (lf 1543577607)) (node (lf 1482805) (lf 1153059505665212472) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 7674674287159932289060) (lf 119311441649815) (lf 119311441649815)) (lf 2072701)) (node (node (lf 1712269) (lf 8265096220299510841420) (lf 1712269) (lf 1712269)) (node (lf 516157) (lf 1153059509289091182) (lf 516157) (lf 516157)) (node (lf 8389369941) (lf 8707836088069808390212) (lf 8389369941) (lf 8389369941)) (lf 3211543)) (node (node (lf 118208171532435) (lf 698139315498287116) (lf 118208171532435) (lf 118208171532435)) (node (lf 1026937276964839556) (lf 9002749775282748817420) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 6778560549) (lf 3391835)) (node (node (lf 18144022421519) (lf 1153059503383511062) (lf 18144022421519) (lf 18144022421519)) (node (lf 44535388872717) (lf 8781388851895389683734) (lf 44535388872717) (lf 44535388872717)) (lf 139654017663206) (lf 109961363914776))) (node (node (node (lf 11208417415) (lf 100067638165556) (lf 11208417415) (lf 11208417415)) (node (lf 134702322573461) (lf 1153059506470518852) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332287234073) (lf 8560181053094384680996) (lf 53332287234073) (lf 53332287234073)) (lf 115457138711704186097745982)) (node (node (lf 83418980732527781374738436) (lf 138552827412566) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 2056347) (lf 1044909887320227848) (lf 2056347) (lf 2056347)) (lf 8523620447) (lf 3244321)) (node (node (lf 48930482233367) (lf 738675560569667598) (lf 48930482233367) (lf 48930482233367)) (node (lf 48933703852103) (lf 7231862345302922264590) (lf 48933703852103) (lf 48933703852103)) (lf 7986864231) (lf 3482023)) (node (node (lf 1351717) (lf 828752501791981604) (lf 1351717) (lf 1351717)) (node (lf 1712209) (lf 1071946878649925664) (lf 1712209) (lf 1712209)) (lf 1657395038999380048) (lf 117657945423896)))) (node (node (node (node (lf 1204357) (lf 7822338307344378200092) (lf 1204357) (lf 1204357)) (node (lf 7046897703) (lf 1130517866820010022) (lf 7046897703) (lf 7046897703)) (node (lf 102762089264516544363790356) (lf 1107994367903711264) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1135041812513849524)) (node (node (lf 11476787339) (lf 112162400469046) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 1130531064315183192) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778333) (lf 9003074047650059616292) (lf 778333) (lf 778333)) (lf 3219847)) (node (node (lf 7822122132367603810436) (lf 698140414741495816) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8523341855) (lf 7305793433487435923464) (lf 8523341855) (lf 8523341855)) (lf 106390194929471084095471648) (lf 3178821)) (node (node (lf 119309428007063) (lf 1130512368053829652) (lf 119309428007063) (lf 119309428007063)) (node (lf 119311039013063) (lf 8707601874500905631764) (lf 119311039013063) (lf 119311039013063)) (lf 128108541542600) (lf 3539325))) (node (node (node (lf 10000343173) (lf 98966650126366) (lf 10000343173) (lf 10000343173)) (node (lf 166033638277134) (lf 1130512370469748792) (lf 166033638277134) (lf 166033638277134)) (node (lf 9003002017000365523092) (lf 1153056753127964704) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140204310192311)) (node (node (lf 2080497675) (lf 123158724870216) (lf 2080497675) (lf 2080497675)) (node (lf 9076653869361651925142) (lf 1153049058358591592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728715) (lf 8560226100085774745656) (lf 1728715) (lf 1728715)) (lf 3195149)) (node (node (lf 84023517546408279848181766) (lf 1044920334828765192) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11953940561512800755716) (lf 882782497342226444) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1990885) (lf 3244369)) (node (node (lf 1269899) (lf 1130494776001740822) (lf 1269899) (lf 1269899)) (node (lf 8560262142083443769540) (lf 891795194289324054) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1024109) (lf 7526983234382605828120))) (node (node (node (lf 2617368583) (lf 1294366) (lf 2617368583) (lf 2617368583)) (node (lf 64324987412501) (lf 1130517868833275972) (lf 64324987412501) (lf 64324987412501)) (node (lf 8191327264458147414166) (lf 8781478931584518651940) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 114852675792889672121417788)) (node (node (lf 1543675923) (lf 117661435084876) (lf 1543675923) (lf 1543675923)) (node (lf 1548467) (lf 8559928836122088685576) (lf 1548467) (lf 1548467)) (node (lf 8389369885) (lf 8560262136579375169606) (lf 8389369885) (lf 8389369885)) (lf 3424537)) (node (node (lf 6715326495144419672198) (lf 882790748511567884) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12027736550504451858438) (lf 8560117989505461846028) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 15638241445) (lf 3473761)) (node (node (lf 999886538786652302) (lf 107762541953056) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 100344827939109294114947084) (lf 9445705825730765193238) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 17047609574) (lf 8265060162915189489688))) (node (node (node (lf 1122313) (lf 112162266251316) (lf 1122313) (lf 1122313)) (node (lf 134702591025317) (lf 1044943975603830854) (lf 134702591025317) (lf 134702591025317)) (node (lf 12691792317210438467608) (lf 7969930278730879074340) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 9445881521099734106302)) (node (node (lf 99516071190675) (lf 2080894) (lf 99516071190675) (lf 99516071190675)) (node (lf 8389107765) (lf 6789140484234552836104) (lf 8389107765) (lf 8389107765)) (lf 8523603999) (lf 3457325)) (node (node (lf 18143619751945) (lf 891797947900542990) (lf 18143619751945) (lf 18143619751945)) (node (lf 48933166964745) (lf 8560027918612425900046) (lf 48933166964745) (lf 48933166964745)) (lf 7986798631) (lf 3309941)) (node (node (lf 15302295717) (lf 936838892849070116) (lf 15302295717) (lf 15302295717)) (node (lf 1513262256791060552) (lf 936839987327189024) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 16443662515) (lf 6715326497336932417564)))) (node (node (node (node (lf 80273610948740) (lf 116558702215196) (lf 80273610948740) (lf 80273610948740)) (node (lf 7046733833) (lf 1130531060959739942) (lf 7046733833) (lf 7046733833)) (node (lf 134704738771155) (lf 1071971067906097184) (lf 134704738771155) (lf 134704738771155)) (lf 2023543)) (node (node (lf 1946263557) (lf 1490998) (lf 1946263557) (lf 1946263557)) (node (lf 105015777091751) (lf 1098997066737025112) (lf 105015777091751) (lf 105015777091751)) (node (lf 680011) (lf 7674674288259443916838) (lf 680011) (lf 680011)) (lf 3318163)) (node (node (lf 1237015) (lf 747682759421771784) (lf 1237015) (lf 1237015)) (node (lf 12819292319) (lf 7674737322161552801800) (lf 12819292319) (lf 12819292319)) (lf 141302345441489) (lf 3293509)) (node (node (lf 119309428007049) (lf 1130522263658627092) (lf 119309428007049) (lf 119309428007049)) (node (lf 119310502125705) (lf 8560036929110215540756) (lf 119310502125705) (lf 119310502125705)) (lf 1925227) (lf 3441023))) (node (node (node (lf 11074117765) (lf 7527091324072197799966) (lf 11074117765) (lf 11074117765)) (node (lf 7717953587) (lf 1044936279022436408) (lf 7717953587) (lf 7717953587)) (node (lf 48934106488855) (lf 7674593222366639472676) (lf 48934106488855) (lf 48934106488855)) (lf 1112522164304265398)) (node (node (lf 10671480967) (lf 117661166649416) (lf 10671480967) (lf 10671480967)) (node (lf 31339772813337) (lf 1099008061853302892) (lf 31339772813337) (lf 31339772813337)) (node (lf 1663131) (lf 9003074058645175894072) (lf 1663131) (lf 1663131)) (lf 3162383)) (node (node (lf 118207768879251) (lf 1071941932593037320) (lf 118207768879251) (lf 118207768879251)) (node (lf 112713432342661) (lf 6125057699778824273932) (lf 112713432342661) (lf 112713432342661)) (lf 133056612319460) (lf 3424599)) (node (node (lf 85837127663781805736280076) (lf 972859991139221526) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8560262142083443769480) (lf 6125057705276382412822) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 139104127590605) (lf 86871619387416))) (node (node (node (lf 4765048839) (lf 9298113863140357341214) (lf 4765048839) (lf 4765048839)) (node (lf 93089501971846011145191444) (lf 1130531062973005892) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798001593970114710) (lf 7674728330355460833316) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445872513900345131196)) (node (node (lf 7748434236364146507923) (lf 138552156323916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564851) (lf 8559964864919107715080) (lf 1564851) (lf 1564851)) (node (lf 15101304989) (lf 8781695128555888640080) (lf 15101304989) (lf 15101304989)) (lf 3473693)) (node (node (lf 7896026205551489900678) (lf 1130531059214909452) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 126457260597382) (lf 9076861010750892507148) (lf 126457260597382) (lf 126457260597382)) (lf 16443547845) (lf 3162467)) (node (node (lf 18144022470681) (lf 129752774836256) (lf 18144022470681) (lf 18144022470681)) (node (lf 130306960629957) (lf 747687700647411744) (lf 130306960629957) (lf 130306960629957)) (lf 8657952873) (lf 117657945423896))) (node (node (node (lf 10268778631) (lf 117659824472116) (lf 10268778631) (lf 10268778631)) (node (lf 9002857885867424759972) (lf 1130534361642156102) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441764505) (lf 9002947946860493013028) (lf 119311441764505) (lf 119311441764505)) (lf 2105473)) (node (node (lf 117110136283283) (lf 138552693194836) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548469) (lf 8707601867903835865096) (lf 1548469) (lf 1548469)) (lf 17114587351) (lf 3457327)) (node (node (lf 48929945329673) (lf 1044920335231418382) (lf 48929945329673) (lf 48929945329673)) (node (lf 44535120437257) (lf 9445471634152094990350) (lf 44535120437257) (lf 44535120437257)) (lf 15638257863) (lf 3277175)) (node (node (lf 1368103) (lf 1044925283906158628) (lf 1368103) (lf 1368103)) (node (lf 123159329734856) (lf 1071947978161569824) (lf 123159329734856) (lf 123159329734856)) (lf 68727329169461) (lf 86871887822876)))) (node (node (node (node (lf 2483101701) (lf 139648446742556) (lf 2483101701) (lf 2483101701)) (node (lf 164933992415268) (lf 1130534359494672422) (lf 164933992415268) (lf 164933992415268)) (node (lf 119311307415701) (lf 1071975465952673824) (lf 119311307415701) (lf 119311307415701)) (lf 13798732086116386258998)) (node (node (lf 13758472331) (lf 117659958689846) (lf 13758472331) (lf 13758472331)) (node (lf 135802102669479) (lf 1062977065811017832) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810643) (lf 8560226090190170095654) (lf 1810643) (lf 1810643)) (lf 3482023)) (node (node (lf 47830836387863) (lf 882790748243132424) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548473) (lf 8560262102494514708488) (lf 1548473) (lf 1548473)) (lf 1153045214564909264) (lf 3227975)) (node (node (lf 7969822186296669536392) (lf 1130534358286712852) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 114912455598217) (lf 8560172037099036901396) (lf 114912455598217) (lf 114912455598217)) (lf 15906726059) (lf 5829873772398985314328))) (node (node (node (lf 13221798021) (lf 7822338308443889827870) (lf 13221798021) (lf 13221798021)) (node (lf 16308936883) (lf 1071957876786708536) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215151126) (lf 9076545771971115532324) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2072827)) (node (node (lf 14026924169) (lf 1671244) (lf 14026924169) (lf 14026924169)) (node (lf 101717107974297) (lf 1153051257381847148) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321741) (lf 8560181070686570725444) (lf 6510321741) (lf 6510321741)) (lf 3326223)) (node (node (lf 100615582834823) (lf 1107970729612066824) (lf 100615582834823) (lf 100615582834823)) (node (lf 1026937276964864197) (lf 7674584201973245181964) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 7852630117) (lf 3277145)) (node (node (lf 990895282651873428) (lf 1130533258909286422) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 13758980235) (lf 7674584207470803320854) (lf 13758980235) (lf 13758980235)) (lf 138554371817676) (lf 7379517368183718068248))) (node (node (node (lf 13355786375) (lf 138549069316126) (lf 13355786375) (lf 13355786375)) (node (lf 101716973740197) (lf 1098986071620747332) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348809) (lf 9002893903664964468772) (lf 53332287348809) (lf 53332287348809)) (lf 2089087)) (node (node (lf 29139004497941) (lf 138552693194836) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466539) (lf 828737101985218568) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 9076861061328427384936) (lf 16980353229) (lf 16980353229)) (lf 3408159)) (node (node (lf 13745439023113) (lf 1107970729880502284) (lf 13745439023113) (lf 13745439023113)) (node (lf 44535120453701) (lf 972855590743441422) (lf 44535120453701) (lf 44535120453701)) (lf 7449944167) (lf 3285391)) (node (node (lf 1297054836638056472) (lf 138005219033120) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 8707800064226900869260) (lf 936838887815544864) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7315726417) (lf 139648178307096))) (node (node (node (lf 13490004101) (lf 116560312827956) (lf 13490004101) (lf 13490004101)) (node (lf 9002857885867424645268) (lf 1044949473161969744) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307448473) (lf 8707836070477622345764) (lf 119311307448473) (lf 119311307448473)) (lf 8658067553)) (node (node (lf 99516071190661) (lf 139653010145376) (lf 99516071190661) (lf 99516071190661)) (node (lf 16980091061) (lf 8560036922513145774088) (lf 16980091061) (lf 16980091061)) (lf 70925010313305) (lf 3424567)) (node (node (lf 48932092911641) (lf 698140415546802196) (lf 48932092911641) (lf 48932092911641)) (node (lf 57730333810761) (lf 738671705165398036) (lf 57730333810761) (lf 57730333810761)) (lf 16040911015) (lf 3187075)) (node (node (lf 15436529831) (lf 1153011674963247140) (lf 15436529831) (lf 15436529831)) (node (lf 14430150867) (lf 1071957873766367264) (lf 14430150867) (lf 14430150867)) (lf 13724904574675183108148) (lf 98966515908636))))) (node (node (node (node (node (lf 1161938600137375748) (lf 109961632350236) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 2617548809) (lf 891803996086911014) (lf 2617548809) (lf 2617548809)) (node (lf 48933972254741) (lf 1062957271447273504) (lf 48933972254741) (lf 48933972254741)) (lf 139104664330421)) (node (node (lf 1006739467) (lf 112162400469046) (lf 1006739467) (lf 1006739467)) (node (lf 65424633159703) (lf 1130537660848177232) (lf 65424633159703) (lf 65424633159703)) (node (lf 977398781112287384) (lf 9003056033251550101540) (lf 977398781112287384) (lf 977398781112287384)) (lf 3162371)) (node (node (lf 117110136348821) (lf 1130481580922486792) (lf 117110136348821) (lf 117110136348821)) (node (lf 8523341879) (lf 8707691939896383438856) (lf 8523341879) (lf 8523341879)) (lf 106390194929471084095537232) (lf 3522875)) (node (node (lf 101715094462613) (lf 828747553519894548) (lf 101715094462613) (lf 101715094462613)) (node (lf 119310502125765) (lf 7674584206371291693076) (lf 119310502125765) (lf 119310502125765)) (lf 860233) (lf 3441021))) (node (node (node (lf 4630683653) (lf 138548935098396) (lf 4630683653) (lf 4630683653)) (node (lf 7449403407) (lf 1153059504457252902) (lf 7449403407) (lf 7449403407)) (node (lf 8117540287063797563540) (lf 1108015258624950304) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 140204310421687)) (node (node (lf 112710479093893) (lf 112163608428616) (lf 112710479093893) (lf 112710479093893)) (node (lf 135801968320663) (lf 1130537662458789992) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827019) (lf 9076861025044543668262) (lf 1827019) (lf 1827019)) (lf 3260681)) (node (node (lf 84022336846697872777953286) (lf 1130517864806744072) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 46734412161093) (lf 6051198665889813790732) (lf 46734412161093) (lf 46734412161093)) (lf 1594336947366314084) (lf 3440973)) (node (node (lf 1286299) (lf 85222217744406) (lf 1286299) (lf 1286299)) (node (lf 119311039013001) (lf 9076861015148939018260) (lf 119311039013001) (lf 119311039013001)) (lf 893035) (lf 7895909108658213191704))) (node (node (node (lf 2617319431) (lf 9371864810638310735902) (lf 2617319431) (lf 2617319431)) (node (lf 31339638579237) (lf 891820488761327684) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804250415255) (lf 7969822192339821985828) (lf 135804250415255) (lf 135804250415255)) (lf 70926889558125)) (node (node (lf 1712265) (lf 116561923440716) (lf 1712265) (lf 1712265)) (node (lf 516147) (lf 1130538762775740532) (lf 516147) (lf 516147)) (node (lf 6241820701) (lf 8781695121958818873412) (lf 6241820701) (lf 6241820701)) (lf 3277079)) (node (node (lf 100615985488007) (lf 85221546655756) (lf 100615985488007) (lf 100615985488007)) (node (lf 1630279) (lf 9076536751577721241612) (lf 1630279) (lf 1630279)) (lf 15906709733) (lf 3318163)) (node (node (lf 86441664369572614550798358) (lf 90170355646496) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 59928820162573) (lf 7969741119849947774998) (lf 59928820162573) (lf 59928820162573)) (lf 139654017663206) (lf 7822320290746845429784))) (node (node (node (lf 13355901063) (lf 109963242962996) (lf 13355901063) (lf 13355901063)) (node (lf 103916265447589) (lf 1130517868967493702) (lf 103916265447589) (lf 103916265447589)) (node (lf 12691792317210438565960) (lf 8707755005684329529380) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 115457101795695841518534718)) (node (node (lf 83418980840614172431630340) (lf 139652339056726) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227824150015983770) (lf 1071931485487104008) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 6510338079) (lf 3277089)) (node (node (lf 31337759301641) (lf 828747553117241358) (lf 31337759301641) (lf 31337759301641)) (node (lf 57729796874311) (lf 7305649321597894688782) (lf 57729796874311) (lf 57729796874311)) (lf 7449927751) (lf 3178869)) (node (node (lf 434213) (lf 882795697320525860) (lf 434213) (lf 434213)) (node (lf 53331750395977) (lf 1107975676205760544) (lf 53331750395977) (lf 53331750395977)) (lf 1657395038865129552) (lf 138548666662936)))) (node (node (node (node (lf 1138823) (lf 8265060165114212745244) (lf 1138823) (lf 1138823)) (node (lf 7046750217) (lf 972868789379727398) (lf 7046750217) (lf 7046750217)) (node (lf 102762974726248130400632852) (lf 972891874627551264) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1103514964915290292)) (node (node (lf 7453250302387237781643) (lf 9298077847537477845046) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101717107957927) (lf 1062968269717995608) (lf 101717107957927) (lf 101717107957927)) (node (lf 761939) (lf 9076861023945032040484) (lf 761939) (lf 761939)) (lf 3227907)) (node (node (lf 7822230220957885309074) (lf 1130485978969063432) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564855) (lf 7674728314962298044424) (lf 1564855) (lf 1564855)) (lf 106390194929471083827036192) (lf 3195205)) (node (node (lf 101715094446217) (lf 936833944576983060) (lf 101715094446217) (lf 101715094446217)) (node (lf 128107132035271) (lf 8781388850795878055956) (lf 128107132035271) (lf 128107132035271)) (lf 128108541542600) (lf 3359103))) (node (node (node (lf 11074084997) (lf 7896017198347805163550) (lf 11074084997) (lf 11074084997)) (node (lf 1466419) (lf 1130517868027969592) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834291348) (lf 6789149506826970382372) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1144050111280365782)) (node (node (lf 2080497671) (lf 1638472) (lf 2080497671) (lf 2080497671)) (node (lf 9076653868811560468630) (lf 1153059508886437992) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056403) (lf 8707908139066776682552) (lf 2056403) (lf 2056403)) (lf 3244301)) (node (node (lf 84023517546408279781031942) (lf 1130531058946473992) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11953940565910847266820) (lf 936825693675978764) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1925351) (lf 3342673)) (node (node (lf 1286173) (lf 882790749182656534) (lf 1286173) (lf 1286173)) (node (lf 7969930299079227113608) (lf 972859988789952534) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 893005) (lf 86871619387416))) (node (node (node (lf 4764852231) (lf 139648580960286) (lf 4764852231) (lf 4764852231)) (node (lf 64325255864357) (lf 972885282054144068) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061571222) (lf 9002839860469435924516) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 114852565098911132447113276)) (node (node (lf 10134659219) (lf 9298122895628379537484) (lf 10134659219) (lf 10134659219)) (node (lf 1548459) (lf 6051198663690790535176) (lf 1548459) (lf 1548459)) (node (lf 15101305045) (lf 8781695123058330501190) (lf 15101305045) (lf 15101305045)) (lf 3375389)) (node (node (lf 7895918115861830975622) (lf 936833944040112140) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 118210990497927) (lf 7969876222341210996748) (lf 118210990497927) (lf 118210990497927)) (lf 16443613413) (lf 3490145)) (node (node (lf 999903581552459926) (lf 114359611818016) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 130305886871749) (lf 8781695096670051434518) (lf 130305886871749) (lf 130305886871749)) (lf 7449976937) (lf 112160387203096))) (node (node (node (lf 1677795333) (lf 9298077846437966217268) (lf 1677795333) (lf 1677795333)) (node (lf 134702591025301) (lf 1130531063107223622) (lf 134702591025301) (lf 134702591025301)) (node (lf 12691792317210304249880) (lf 8560226089090658467876) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 9445881521099733975230)) (node (node (lf 117108257235091) (lf 139654889193596) (lf 117108257235091) (lf 117108257235091)) (node (lf 499741) (lf 7674584199774221926408) (lf 499741) (lf 499741)) (lf 15101321431) (lf 3506477)) (node (node (lf 31338296188949) (lf 936833944174329870) (lf 31338296188949) (lf 31338296188949)) (node (lf 57729259986953) (lf 8707601871202370748430) (lf 57729259986953) (lf 57729259986953)) (lf 6912794663) (lf 3162487)) (node (node (lf 15302172804) (lf 936838890701586468) (lf 15302172804) (lf 15302172804)) (node (lf 14027432137) (lf 972868784883023904) (lf 14027432137) (lf 14027432137)) (lf 16577880275) (lf 7526983236581629083676)))) (node (node (node (node (lf 1089541) (lf 117658213859356) (lf 1089541) (lf 1089541)) (node (lf 7046897673) (lf 1062940781927301158) (lf 7046897673) (lf 7046897673)) (node (lf 134704470319301) (lf 1107999865461932064) (lf 134704470319301) (lf 134704470319301)) (lf 69826975260759)) (node (node (lf 5167620109) (lf 138550679928886) (lf 5167620109) (lf 5167620109)) (node (lf 105015777091735) (lf 1130537661385048152) (lf 105015777091735) (lf 105015777091735)) (node (lf 1007699) (lf 8560118003799113007142) (lf 1007699) (lf 1007699)) (lf 3326211)) (node (node (lf 17044108140563) (lf 1130494775062216712) (lf 17044108140563) (lf 17044108140563)) (node (lf 17114325175) (lf 7969885227341442498568) (lf 17114325175) (lf 17114325175)) (lf 1013431976714764496) (lf 3342661)) (node (node (lf 828746454143238280) (lf 1044920335634071572) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 128106595147913) (lf 8560117993903508357140) (lf 128106595147913) (lf 128106595147913)) (lf 7449976939) (lf 3473791))) (node (node (node (lf 13221601413) (lf 100066161770526) (lf 13221601413) (lf 13221601413)) (node (lf 11289920813158069854226) (lf 1130531062167699512) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 65426915254295) (lf 7969741127546529169444) (lf 65426915254295) (lf 65426915254295)) (lf 1144050110474928310)) (node (node (lf 86871016292486) (lf 138551887888456) (lf 86871016292486) (lf 86871016292486)) (node (lf 3825655833) (lf 1130537662727225452) (lf 3825655833) (lf 3825655833)) (node (lf 9224371956932425629850) (lf 9076861034940148318264) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3211535)) (node (node (lf 87421443301511) (lf 1130534357481406472) (lf 87421443301511) (lf 87421443301511)) (node (lf 117111478853765) (lf 6789140486433576091660) (lf 117111478853765) (lf 117111478853765)) (lf 1876069) (lf 3490135)) (node (node (lf 85837127663780156267462668) (lf 1044920335768289302) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8560262142083443753096) (lf 6789140491931134230550) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1135037413930598604) (lf 7379508360984463310872))) (node (node (node (lf 9597689991) (lf 9371900839435329765406) (lf 9597689991) (lf 9597689991)) (node (lf 93091568025198314593337380) (lf 1062957274601717828) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777753) (lf 7969876235535350530084) (lf 1777753) (lf 1777753)) (lf 9445872513900345000124)) (node (node (lf 1220629) (lf 139651667968076) (lf 1220629) (lf 1220629)) (node (lf 1564843) (lf 8781325793804024987656) (lf 1564843) (lf 1564843)) (node (lf 14832804045) (lf 9076861048134287851600) (lf 14832804045) (lf 14832804045)) (lf 3490077)) (node (node (lf 7896026205551422750854) (lf 1062934733606715404) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1035945575462789254) (lf 6051198666989325418510) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16443547813) (lf 3195235)) (node (node (lf 53328528793629) (lf 130852286480416) (lf 53328528793629) (lf 53328528793629)) (node (lf 130305886822541) (lf 828752495148040224) (lf 130305886822541) (lf 130305886822541)) (lf 7449944145) (lf 123155503644696))) (node (node (node (lf 13490004103) (lf 1474612) (lf 13490004103) (lf 13490004103)) (node (lf 9002857885867424759956) (lf 1130537660177088582) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622509769) (lf 9076734923155465437220) (lf 123709622509769) (lf 123709622509769)) (lf 8658083965)) (node (node (lf 86321931657349) (lf 139652204838996) (lf 86321931657349) (lf 86321931657349)) (node (lf 1548445) (lf 9445471630853560107016) (lf 1548445) (lf 1548445)) (lf 14967038111) (lf 3309875)) (node (node (lf 48932092846101) (lf 1130531059349127182) (lf 48932092846101) (lf 48932092846101)) (node (lf 57730333745221) (lf 8781695092272004923406) (lf 57730333745221) (lf 57730333745221)) (lf 15638257831) (lf 3309943)) (node (node (lf 450599) (lf 1062939682415673380) (lf 450599) (lf 450599)) (node (lf 1728595) (lf 1107976775717404704) (lf 1728595) (lf 1728595)) (lf 13724936101522781798484) (lf 9371657643955939688476)))) (node (node (node (node (lf 4630585349) (lf 116558702215196) (lf 4630585349) (lf 4630585349)) (node (lf 164933992218636) (lf 1098969578946330662) (lf 164933992218636) (lf 164933992218636)) (node (lf 134704738771093) (lf 1108004263508508704) (lf 134704738771093) (lf 134704738771093)) (lf 13798700558169410289718)) (node (node (lf 112710479093899) (lf 138550679928886) (lf 112710479093899) (lf 112710479093899)) (node (lf 135802102669463) (lf 1130533264412213352) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810635) (lf 8560262118987189125158) (lf 1810635) (lf 1810635)) (lf 3514795)) (node (node (lf 47832447000599) (lf 1130511267736879112) (lf 47832447000599) (lf 47832447000599)) (node (lf 2105533) (lf 8707908112678497615880) (lf 2105533) (lf 2105533)) (lf 1153045214430691536) (lf 3260743)) (node (node (lf 972878684850667656) (lf 1098963531162615828) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 128107668906181) (lf 7674737328758622568468) (lf 128107668906181) (lf 128107668906181)) (lf 16040943819) (lf 6715317487938654404632))) (node (node (node (lf 7231862348606289805445) (lf 7896125284738862252062) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282388627) (lf 1130534360702631992) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415315) (lf 9445480653445977653284) (lf 135804250415315) (lf 135804250415315)) (lf 2089211)) (node (node (lf 1712271) (lf 138552156323916) (lf 1712271) (lf 1712271)) (node (lf 12416639129) (lf 1153059509154873452) (lf 12416639129) (lf 12416639129)) (node (lf 8389402717) (lf 7969930296323065118788) (lf 8389402717) (lf 8389402717)) (lf 3195157)) (node (node (lf 118207768879239) (lf 1130538755527983112) (lf 118207768879239) (lf 118207768879239)) (node (lf 954875284611965060) (lf 7969732107153134878732) (lf 954875284611965060) (lf 954875284611965060)) (lf 7315693637) (lf 3293529)) (node (node (lf 990895282651873420) (lf 1071941933532561430) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1679437) (lf 7969732112650693017622) (lf 1679437) (lf 1679437)) (lf 138554371768524) (lf 100065759117336))) (node (node (node (lf 10134610055) (lf 139648580960286) (lf 10134610055) (lf 10134610055)) (node (lf 101716973740181) (lf 1130537660042870852) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287348761) (lf 9076680879959936892964) (lf 53332287348761) (lf 53332287348761)) (lf 70927023792239)) (node (node (lf 46731190542357) (lf 139652204838996) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466523) (lf 882780298318970888) (lf 1466523) (lf 1466523)) (node (lf 14832738461) (lf 9076870070726705397868) (lf 14832738461) (lf 14832738461)) (lf 3440927)) (node (node (lf 48929945346069) (lf 1153059502712422412) (lf 48929945346069) (lf 48929945346069)) (node (lf 48933166964805) (lf 1107963581577822222) (lf 48933166964805) (lf 48933166964805)) (lf 7986815079) (lf 3375473)) (node (node (lf 10625756950164884652056) (lf 140747891277856) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8707854109071898132620) (lf 972867685371379744) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8657936465) (lf 7896161310237346398232))) (node (node (node (lf 110511187370117) (lf 117659824472116) (lf 110511187370117) (lf 110511187370117)) (node (lf 1499191) (lf 1130531063778312272) (lf 1499191) (lf 1499191)) (node (lf 123709622395033) (lf 8781623046772594769956) (lf 123709622395033) (lf 123709622395033)) (lf 17249067261)) (node (node (lf 117108257235077) (lf 139654889193596) (lf 117108257235077) (lf 117108257235077)) (node (lf 16980091037) (lf 8707610875103090622472) (lf 16980091037) (lf 16980091037)) (lf 70925010280529) (lf 3359035)) (node (node (lf 48932092846089) (lf 85222083526676) (lf 48932092846089) (lf 48932092846089)) (node (lf 48933703852041) (lf 1107966880112705556) (lf 48933703852041) (lf 48933703852041)) (lf 16577781959) (lf 3219847)) (node (node (lf 15436406918) (lf 828753601303609382) (lf 15436406918) (lf 15436406918)) (node (lf 14295916691) (lf 1107986671322202144) (lf 14295916691) (lf 14295916691)) (lf 13724936101521842143284) (lf 7527091322972686172188))))))
set_option maxRecDepth 524288 in
private def p23891 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd3438c871f0efa1d7435086c71c3d17e66388e1d186a15bc0248e2502b2389c161824506422f7463c816102da2ef45c3826f019e31d40a986470862111c1a68c770e3617a43bf87690bf1389e6388e251c0a387461a856f1c4e31dc2c5852b0a96152462a8c750bd238a438a87470eb2149c2cb8e2a9c5330d4638832d07922cf47148e2b8b9231ca714c22701722da2713c29f1bae2ef2712ce051c3a30d40248e2380e61aa438487231b4d3886296858a9c3b01242bb842104022ef413f829d18ee374421d87190e3e1df43ae86a10d8e387463681691c3f01cc001812a9c3b01247028dd700e5386e1058d69186938662cc85ba9c2f0a741004e158b3217226afc1871abd384e2bb8d9d8a8e162a319c01f065e114c203863318ea09bc5c346218da21b7230ecd9d0e1d149631085250c39384600f84528c67007c1978453080631d42a486329c1f15d41c983549c1b07145ee4e038076380a705c5770b1538262bb84209c0f100c20e832f18a9381600b801f00362e1c62a841d0a96380e1cf83429c0310c431a4085810a00526ffc56b08660d326fec3191bf713e40e74df98012155420d83429bef10740864df59a4a1c6a6f9c009002237c620f8def84de04426f6c51f0c6a15e46be4deb82b206540c78c6d170e10d406681289bd314cc2e34de7853e31da6f2c17b17b9114e2a08405065d114622884a508a5378e0348d3e9bc30ff42274ddf804e3776203832e9bb7014c1b0843b1ba737446e9812a9bb3155420d8d989baf05845ee4dd5803a006459e4129869a04a46e9cdb90e3d37462b5843b0699373e0c58dcd80b2020a6e5c57f00ba0d5a6e4c04b038a04a26e3c5490b1d37160258087000d370e304823d0b7d1ae63b986b89b8311141ab4dbf801a00240a64dbd8012053a6ddc06103fd36e63ae86c684fb018c1aa427984fa0b3413c4d2380d2348a6dbc13b09ee113a0aac54b0b1105460aa801102a136d601a81ea9b67033c08546138bea207a306c4cf08f6145a2dfc6130a5a183204fc013013e33f22dec5bf0a5616f23b2c7890ddb1d943764daf8376033c67e42998ab207ca149c29905260b9a101c315040533de067814e845b08b431d8cf68c6f17c412146338bd6183a28fc6330a6218da079c0f31b5d147628f849b0a391e6e3cd870785921c2c3834db1851a1e5437ec77b0df936be26d850e9b5b18c431782a7089936ae14f844c9b53069c0df4da78ade0d2a6d2c05506991dae3ae876a9b4708e41734da18afa367e02d81fe9b3b1dfc3514d9b9b2e1caa399c77b0e6536661d08031068517be29a86410bde12da3c1c5710b151a663c186990e96142a6cbc77d0e31365625184b507b5192631c86489b2727444cb816d02b624b402c89b69b2309841734d8f8a760dcc1964d8d8c0e195a6c5c0cf021936260e783190b95361e27c83190ce11d5618a87549b0b135c19883da9b0718fc27a862d0cdd36060d283050236071a6bfc2f10b6219320e7c1a9039d196631f831309e21a04337857905f2134c32c81138b32044a6bec4f11af91d8626485ab0ec135f631f86811af70c4c3384d79887a1a6c36f4d778346142c20481b2822718f432b86590bd6153c29a410f821e00340894d75805e35ce2ab826d03e135c601d833e9adf001c346c68d0d1534d60338d349adb14343328d6b99d21d22366c77b0d9934d62248d348d4f1cf435344218536080220bc417084212da6b4c57703fd359e2a4858a848309041734d6589ae0f7a6b1c2390555358601d81109abf033c0a946738c7e19ca6aec03d0029356e1fe84b69ab3100c2354d57871235226aac55107aa0d1234ac6950ed9354e2ac803d06813546218846a9a9f17ac31a4d4d888a0e341a94d4b871e35262ba83549a8f101c3e34d4581a20b9a6a1c015011f06b40474d3988d63464197473d8eba1cf236dcd390db5350631f82030afa16043394d3f8b060d5269ec581040134ee067814c9a731e443a44105820a03cc00a40ff81de03fc00a41bd89b606f269bc4d7084d34d62bf83588e6f1cdc2864d338b060d6268ec1a71a3934c638886af8ee61aba697c67f11a9346e0d38d1a9a5b1c4c360c75d0d8134ae2f586089a5313441ed4d278c7a1962692c77f0e1d348e2c182009a431b443a54d1f843a1d2c375c7850dd51cde677874a8e6b1d4439b469b8d361cd2689c1a71a25347626f8d1b85ee06fa68cc70f0efe1cea68bc6fb0ef61b4a673c52719ce1c32689c4e11a25345631f866c9a270bfc0df4d118b3216e23afc75f0bc9343e37d877b0f0d164e2b985888b23164429485929a1b14a429585c48ec71a7c3c5475f8f1e1e443af469d8d3a1d8a681c2ef1a05342e674878099f718e467d46d18f0a1b42684c3f90879341e06b85f3085134162d682209a0713342d6864c9a03068c26681b299ff0bec07c850e99fb06fc0dd82fb022133ee266864a99f304040d04755835204e40e745cd8aaa0d0a2e5c5cb0a5e1732344c6890eaa149a67bc6650f2e1bd63b286f48de31e443784cf5819e0052679c1a903a133c61fe84288ec31794326876119df1e143c14ced8f221b6a675c7990dc31d443704ce98f221e3a673c77d0ea91b5e273884c8d3f1a7c36b41bd834e03ec0de45118a6614bc0d481cf027604e431a450f834e06f2246c511091a143a672c3e91179) (q (ReplayFast.packedGroup 6 0x1da435f87190efa1ce46368c611c4231dc219866d97ba19b43e1c32118f11afe6368c611bfe1afa3b4cc611c0a01cc35487090e46188c63985711c7903965778bbd1bae38745de8c3501ca31842b78c6d15de1da414386bf9c4231da072cbdd15de381470e806b177a1d046308c350ade0104004801113da01cc35186a90efe1c2438786bf0e4637441a68c77086203945c38e65021a121426a80b919f91d060ac8c611c3a30d42b78aef03ba01043e1818d027e04f40c38bdd18da2e1c00d80730d521c2439187411bfe188c1a68c7718e6393428f8c750cd2102463c850308dd1f0e6308e1d186a2bbc0ee8041177a01ac3e18dd49c4315cc7184dd595de31842b78c6d086a0d3438c877d0d42056403980b91ba91f0e0ac8e0500e6064c5c38bdd177a056435186a90efe1c2435f87231ba231dc072c573019a381405c8b3d036203942c5854b0a921f0c62a4e1d95de01945de8e2118da07742bb8c6103fa09fc14e8e1d18ed38860328bbd1bae07747028065177a15dc630804100e61aa438487231ba231dc14e81fc8d87006c352ce6700e517ae710863483bb077403b859083bb318457786c303ba31b4622817f0fb1077662281dd00ca082c61a41dd988a082c61a8c45177a059c7028041001200440308b6917ba071403986a30d4a17ac3bf87730e1e1b94732810d035e0772732ce2f1c0d17ae2bb80410d461aa43bf87090e1e1c8c6e88c771cca0e7c62a8e67086217ac2018e69865e1486290834a9ccf1aa43848723069139962bb8dc70f6d1b0e3618065186a31141058aee9cc714cc2e44dd388760a0c6e946c3833e01046228aef177a082c61a806116d215dc0ac8e0500e61a843be86b50d862f740e281fd00c22da4020827f1cc3049c00280b08bd72e1c2f58c751cbf1504205832e8bd715242f5860f0c1218d411c82fd04e5383e2a5854918aa383c63a4e5d8e321df439c846a9cb7071442c442f8aea0e5c1aa442b88561274217473f880e009c235873b0e7e1dfc3a3870f0eee0cbc291861e9cb3126c2254e578c6617f23dbcb87188a31d413c82510f6d39565c38e5382e22f72728c16517b9393e5c38e3f82b62f726f3c4310866379c0a94469886a014c1a687190efa1ce438d877f0d7e063c6f58b8717ba0334013840701ca075c234406f98de01bc71f8aee9c9b10c42198c770ae6353a0b7c16f17b9392e6368e4982fa2f72723c0bb044e2da2722c6b90e39390e26d81ba9c7f35a461a80bb16d238fc2b88e41844e31ca71fcb69044e31cc71ec58b1c7714ac2e44e1b8efa1b0a6f2c0371c351c863908de50c3d38be20e841f1c5e315271cc26f083e183a71bc70f080e1dfc39d846e9c6b17c41734e318b1616442a583ae9c4f1c546f285249b8315d41c98dc09c370f5c1a047c3881631d2311c567069501be637806f0a6e38047188c771c3630d41058c45008e31847138d9d0a5e15c43118c6d1bfe10cc38c877d0e720c845ee8c7902f619b6281846c8c4731cc1058c450b2231dc0238523073e31542a08c75064231e432f8e3503ee31cc63b8c790cbe27c43118bbd031a0b0c137831b170e2f74336816d0f8538d6291827f0c462ef4148829713e227b41138b691c660c741734e33811a0862713cc77008e14dc291852118e214f429f8c7518aa162c2b88e1f18da37fc21987210e321d1c3be87770d42187c63b804704fe0a1c7138bbd00e6006c5c3826f030e0b0a718c5370d29386e29b85770402163c13f8e3118ee386c6228421177a38cc62a853f1b3a31c2719c39f071231b470e8c609c6315dc100829d1c363112717c54118e938b60248dfe9c5717b4173406f80de31ba707c169008a383a70ec1690ad61da2037c06f0a8e380470e47798e121de270ec06f0ede31dc4f88c611b3a14bc2bb8571186a31cc1058c451c3a31b4190831b17ba147463c866d0a06197c47e4e1d8b220e7c62a8e050a8e38723abc77f0eae149a70ec0491c3a1c343be87191b4d387619683bf0b75188e2b58dd108761c843118de58e8e1dda3b7c5470d2b15cc2c546338d2a1c522fcc77d0edd01be037857518e217e46368e2518aa007c3198c771bca30d4023820b188a38742c5854918ea17a420284530e2a1c3c3a3877f0eda1a8c2fe8073048a05641614e1d98ee15b4636827f0b1614ac2a48c750bd2114c38a87470eb21ddc293861b0b2e19742e38c729bcb01bc2ba81fe8c67389462a801f18da387461a804704163114319870f0efe1a8c6f280729c3b15d470e82009c4b15d41c481549c3b31b414e82a7188a2ef40bf80451c02152c2a48c5518ea383e00f84530c3b18740394e018aea162a2fcce0f00df31840248c711c36311470e8c350bf214c429485710ae631cc2cb8e0100de3894714cde518d9389e0ac8c7718e631c44f882c3063a0c8418d8bdd18f219b40b6865f170e09bc63a86550c8e23fa712cc710ae231cc6d3871b0efe1c3c1138b691c3e315419683c901722cf270fc39f0b21380663b856f009238046368dff0e361c643bf877d0eae1a8429380730bd2007c00d8c7518aa2e1c211826f0c1d38060248e051c4517e62fc8c6d1bca01247128e1d186a15bc71380491c3e1aa438487231c4238041a64e279bca09fc0248769177a0a7c712cc771bfe1c643be86a11c3f01cc00f8c550a96162a3b4c049086a) (ReplayFast.packedGroup 6 0x31dc15381528d93000c095806f18c20644364835b06c2315420e8d711b3215443e089f1000604ac016819118c21b241ad806f1ba630d46f5c20d1889374e0018c7980b6020a3e0c02d00b2033c6c58015014a137c1de83de8d93000c0c886c9186a393462287c113e3000c5de89ed01762f745b481c51bd51f063648c351c9a311400181910f960e8462a8469005a27b402c80cf1c8e030405d8c73167a009422082970f821c6c3bf870f1c0e0aec08847c180060164037856113da0d342188cf703a213e42e544419abe34ec220831b03a10a3e14782e68d93000c02d819113da1b245de80bb17ba2da40e287b503961d0618a81fa8d93000c02d81910f960e8462a8469005a27b40608b3d004a3a0c336c71b0efe1c3c703832d1b1636bc1df83c909c216f46384469800601bc29b853b0e8104ae0378c611ba60dac0958b870ac2000c3368189177a11a421a8c55069a00c438c877d0e7211ac201840918ea15544f8466d80de31846e9836b08ae31e461a812b170e15842c287cb075a1b245de8435069a1c643be87390cd91b263648c77053e07dc3e046c9800600c4037836b086637fc38d87190efe1df4356873908d6100c2048c750aaa0d141df86c89d0f06c404c4dd39ba631b26f4c5790cd237a23accc7718ea17a421d87591ba138be01883a11b9d374e001812b032a1f62329c6530e1931e60958b8700de3184001805b1c2e31dc6e98c6d06d610cc6ff87190e3e1df43ae87390d8e11ac2018409080e31d462a855518f209fc14d8e2f177931e6001805b00de0804298857d18e6175463c86090ca23a1a6e9c0030256016c630806f032a374c744c35b06c2020c0188c549ba704ac5c38c610006016c70b8c771ba62ef4066843b1ba21c7c3ae86c71d11374e001805b1adb0a6c0fd47799c9a3112095cc6102561de24f8c08106851de66368c4500de1edc037836b170e1584001805b0ef231dc2c089f1177a10d41a6871f0eba1b1c717827f040127c65c3877918ee000c02d8d3c8ef301bc1b58003086637fc38d87190efe1df4356873908d6100c204840718ea31542aa8031068a0efc00186c997ba030405d8b3d16d200840d8808701310a862728d6c825731145c3806f18c2158400182a106c231546ec8c7504f209444f8818b177a03340958c770f6e000c0c58bbd17ba27b402d858101762da410181c5105904ae2f48283087604ac30f87790d9127c65c38c45000601bc630836118aa376463a825104f21eea150cc4500de0a843dbc20d18690c7e18f82e68ca71df438c834a85432e1c0018dd3177a062c3db8c5505423182152c0bb00050a86013806f0a76000c02c89f113da3a0c38d877f0e1e0cb419783bf081631d474582a50542030459e83c918e2153c2dd85bd0b3a194c1734e8b800601640fd4e878b9e31c2741c62303fe15f463947b7800637641d087b69ba731145c38c61000603346e98c771c9a30d402d8dd69c9b08340374dd78b0207fa101c20303952bbe6b7871a800701bc5778217188a000c0248e4d18c1000e577806f041e30d40018dc980d204a62c181fe800701bc577820f186a085c62280031d062ef2001caef1bae01bc630856115de0dbc0948431069a1c7c3ae86c70e321df4350820f186a3a1c0308b6900e6000c6e44e8780de31842b08aef06de04a4218834d0e3e1d74363820f186a3a1c0018e89825609fc0fd4e8798c201bc2b08aef06de04a42188e859cfa0d326e4cdc917b904a60378aef041e30d410b8c4502523a0e14d86c380ca07ea094c06f15de31841b78561041e30d45de8e8500c22da43618c6d02d210d41a6871917ba1df40e286a10252000c03946c395de2ef46eb806f177a1b0c5c38aef042e31140c98c61041e30d47408e829d0b2ef40378aef18c20dbc1078c35042e31142c28e1718ee10ec74283b511693a165778dd715de01bc10b8c450d862e1c0c98c61041e30d470b8e8398ee10ec3ea409f89be027a361cc610d863a0c63b46c380de2bbc0ae836f08761b0a741c06f15de083c61a8217188a3a0614e8e7f8b0207f273ec7190efa1a840394e7b888a39aa398c7850e6139e629d8ddc9bd337a43174e778b060d5a73ac59d1c6539ce2b0834a9ce30bf41734e6f80ca34f61538d3c9cdb10d41a64e6b80ce0d4a733c41d0326121a726c047008a30d45de8e318536348a70bc5811c2d38be066815f025531be0c78c6e9b83019c6e04e2989ae10a2710c5751c3b01741aa4e0f8a82102c2fe4e0d8386053a702c0bb16d11ad63be86b49c070644637c02d010507762a581dc8dff13c428d406f98de01bc35fc35b0b21077620e8e0281cb1e4437f82c880df31bc03780e500ba2bbc0338bbd0aea07746368e0f0b1507761c9859081cb01bc0208c6f13da31840ee80e500b2016c02b8bbd186a2da42b786bf1baa31b45ee81c502ca37ae18d81cb0f6937561d585908eb30a1c39040e7819a057c203802701cd1d067178d9918a91afe7068dea84bf05d4204846a81cb31bc0378aef0d7e38a4637806f03ba2bbc70e8c3518c21d0407286bf0012004400789f113da2f740b68b871be631d43ac82c304be09a418d82e7001e086429587698a5e162a3accaef1c0a15bc4f889ed052e0a7c1488c770bd20aec18e811105ce38bc73287150e8e1d64293859504311afe57781dd0082))) (q (ReplayFast.packedGroup 6 0xd9c5c2472d8d82001a394c37d06ca3192392c57506ad1c862608d768e3316046d647158c721d82387c1a719f9080e0d482028e170bc468247098ae21632382c6391afd1c0e31e8d8c8cb319646be41b3834606ca0e4c1a50391193e31c864e836b068c0da41b7834606da0e3c1a5038d198631d86608ccf18ec33346638c76198a380c6391a05192e31c864a8c9b18e432646658c7619920c1c37703051b6638586d88df71d443a746f98ea21ca2347c7090d1d19c638486708d7b1c2435e46b38e121aca354c7090d511a2e3a3868a8def1dec37d46978f0a1a5a348c7850d211b9e3c2872489331e4424c46e58eba1dd2365c75d0dcd1b263b9872c8d8b1dcc37246ad8efe1ab2343c77d0d0d149e3ad852689331d0c24c46978e8a1262164c70305911a4e38282c88d231c0416442378dee08da347c6f9046d001e34880068d1b1a3c00346878d0e001a345c693000d19c634b80068cdf14cc2dc466b834e390a311c04f0c45196e0c98df28caf0db4716465580aa369a30dc63f1af514960338d4c8843019421040d583560352281c63f0cd5122e31f866e88d318fc33841b9834e06e20ddc1a7037507060d381c0888318f432b44398c7a19520e6c1a90399074e0d481d2839706a40e543d38c7a196a19fc2f319f50a960328e0884d301846b441d1862e360a0dfc63f1b0d0366027805516c101461e983408007000c0288c6101b2013c702406f82620052028c06f000601440e88e31188a06fc1ca8e4a83a330d40018269071631541ca8c6d06b601bc7298b8703ee0742141c6b50e1909a6037800300a201641a9844518da39246228c6f1ca901be134800300a2016469f82690006014402c8353088a31b4141806f18890a0e7268c3480df000c028818900b227b4037808318de00c40158b8718aa2cf42038bdd06ee06c43e38e430f4109a60018269186a160c028805903fd09a61348003071631541ca8c6d06b607441414225816600520e8c00300a234d463b822500de083462280bb01822da459e8025054a10c40e887150e8e1ddc29282270cba172c63941d180a2033c001802d00de14ec0e842a58006014402c83590af63902141c00300a20164134839518da0e2c62a835b1a6a31dc0378563170e1cfc21883590af631cc11382a516d109a613f81f71a4630d2112c06f00a2000c0c48dea8257160c1ca835480a32ef409580510006016c029812918c104ae001805101b2016c0944051977a30d4112812b18da39445de8c35044a01444f841d1865e114c2018def18e9014600180810006381402880d90006017411381d08257000c02880d900ba0e54095800318de393a095c0031c0a000c02880d9025631dc1438003032a03641ca805d18de020c0608b87002e2f7459e80cd038a049c6e2868d0d8908963bc8c3483a305bc63941bf8b0638740014183804e39e20b7c57b06a904ae1ca84431b95036609580d918da39540c18bbd019e000c016805900de318406c8c6d06d605bc09581590ac216141068083188a0eb46f3834d0e321df439c800302b22f7406081bf0806119c28187c2837f033c001802d00de27b40868daf1aaa31c42ed87c2830703646368e5102550366001806f18c203641b08c5500620d6c234812b02b227b4717808301822ef40088bdd02b62e1c20e8d61067e122c086826909a206fa08cc5511bc903660018183177a38bc62a8119170e0a0c095806f18c2158406080bb167a2da404380d90efe1c6c1a540d9804e1c3c345832f01b2001a0c1c119170e38fc0954119800600b4095815908d204645de80cf1be231d402c80bb00de31842b089ed088209fc14f8c770bd2060c390834c8307000c016812b02b211a408c8bbd019e37c463a89ed00b202ec220829f18ee17a414b827f1c5e31540608b3d004a2da4158845701ae01b40c186cb0f221e3c630806f0ac205bc723828313de10c421c8cf703a213cc24284031cca1c543a3876d0eee17dc30d82250cee199208cc12b02b2000c4f681150232015c5b4807717ba071441d81cd09ee1b1e2798488823311a4001828302de04ac0378c610ac2380c1d08e47018202ec62a8c73167a2da401286c71c2a31c41e4832d0e1a1df434381188d8f01bc2b085310a5215e471c875882331c646e28119069911a63bc816f825605640378c61000630d402d8e8902dd0a9e018808282df30d40b782a708d119b60e280b088d304ac6228e4b188a000c5c3802d00b604ac0ac8c6113da11a470183a10182315459e8bdd004a058c741866d177905be0b78c35054f1f0c001806f0baa3684639416f825605bc6224283800601bc29c853b18ea376462a418f80b6385a096c6690a3d04ae095806f00060a9c0c78c450f6e000c02d8dd700061b24636806f18c20dac09582a7030a2ef421a8561069a1c7c3ae86c717ba063c6228c77050604b40e28e04854f01bc63086c918da0dac0958585054e1f2c1d6877913e21de4037836b000600b42b089ed00b2033c6f3834d0e321df439c846b0806362c0608daf1aaa137c2708c710f9e16ac3f342a78d9231846368003186a016c1538bbd086a1f946eb8450854f1b240378c6118da0dac0018c3500b604ac01689ed019e0a9c38c877d0e7234f463b80c108661f9423584031b1633f424e8e58854f000c02d806f06d615841a68dff0862) (q (ReplayFast.packedGroup 6 0x72c0fb83150f79000600380c118e2094436380030e52012c395800118722cf459a8561010e3112000c0030d8e001c1288c710e52030439587c50096195438d871d0e3e349435c8db90e861d140588001000a021c0fb812f16562d0467e815b164e31bc32d84871cce2d142018d030a720cba3a2c251023a22aa3a1c04b054e02c40438b2b02c62cda395c04b17b62cec0e280870f8a02c40ad81650d6a2e14631872b005a1e3c3a283ec8e53001c0608c7104a21b1c0018bbb17822ed45d48d551652013c32a8031010e1c7435c86c901621f2c0ec83ed0bba0efc3c28bc2854f2ef43bc820d167909461288007000616444f687c700ba0a9a128c59104a2016c73b800700060a9c3db46bb8062152c1a042518b220942241c7af0a421efa128cc7100061b1c0038251090627bc5db86bb0ef91c3e253851a8d771aec06087288d77071402587b7010e02c435d86cb0912399c27d874302b606c40ef44838f6e00c404180110ea22edc0258281041a03045de877d0e52058c04380b10d7636e409380cd0e861074241810d09aa1c3a2b1c5630ade31923a8cc3306ce30e2394cb4106ce2cea128c00700061ca412887c316d631b41b28b668e531d440188c7884a3001c00186c718e21ca43a8854b04a11af635e872e84a3000c128877b038a1ca43848cfb06ca1dca67dcc6318e605943eb8cfb0f5d001e060800698eb0bdc2874c6b8622072a35bc34d0d1b1c7c39e846c8a430c540e5428398ea2f6a091c23b01a9001e0ac86c70006001c14181910d6e048c5928b6516ae2d6c1e281b1100e228c26f81ba82471b1c00382830322000c0ac86b718e21abc0918b2b038a20e403d807518d5048e00186c7000e0a0c0c881590d6e31c434686af010e00941e2804b115601ec03a8c6b107207140918bdb0d0e19c438687230a411a36357804b16722e0c5ec8087019a00840e2868d0161340e0258b3918b22f6462980870ac20714622c34b16f7391405846af96522eec5dc8b7b010e00941e2804f01321aac3578d970e22148235bc6b70f8e31b462246b798e234140258d0306ba2ce45c18bd9010e00840d881c501621adc35d86ad0d9602641f381de9a07012c6298b3b17b631dc01283c5010e071404c8d030d5534165dd835d17711a3635c868c8507001c36380030ea20a0c5928b6516b22dac6828b6700a610d469e8b6d00061d446a14d3d804a15843e08c819bea0d325dfc4d7084e22b625683da85070a0c6368003000e1d4436388ad18c62efc5ef81c5115620e421d81cb039a13e464083150a3d22b6001828318da001c3a886c71ac234f45ed8c73038a22b46b8ccfb107135860018b2917522ee428083c5115a228c26883db094e145a329c0250f8215843294d5596522f045dd8bb90ac2013c01286530f810a0e6388003000e1d440ac86c71aaa012c6b08d3d050535866298c6516762f6c63980250f82071438886c503c135565948ba9177e2f045dc85011a9b0f144f8c0250f820fb436487108507315c63d8b3f17be19b401282830f811d463a8805d0e4a27c462b837318f5350e5b586c716b231b45b38d3d886a22aa682cb591b962dcc21b88b49a071ad40584c6b839a12946354b7b96522dec5d44cfd965210d459f4cfb89e6073263bcb3b17b606c45c24b7b83622dea336cb3f177e021c3364007800e22ba63acbdf086a2ea2639cc630a022f6a623cc4718f6083461b45cd88461732638c05d06a531b602e872498d7072c0e682d505ae129c06a8d4298c313e40e940078b22001a3a0c3bd002909465df83651775001e363800304a2017402d89ed000e1df2128c00304a22db43e189ed032a39dc5b1820d16c10946363800306a61ca43be8191032a37644f78279000e2edc0e2874118c20d9c5c2825118d531866438b8b04a3094441647418e82072a62ac52903fd30d61de808e93d727a44f584b6976f2f041b38bba800f1ca40ca89ef032205645db8367009e2f045a08c3917160a0406681c5010e00840938db9000d2ef65e081c517c12ede63289ef041a30ca59ecbb5038a2f523bccbb7038a2f5a3bac3c506591486290832c8d8f2ef402c8775001a054c0a78315167a00b40158031000633cc252849b09e61b1c213877917be2df45ec8407186a1f4a59ec059167a1c943ba8031001a000c3a8818b029e054c18a86c719e531165b3835d16c92cf65de80590eea00340a9814f062a000c018802b167a00b43e28c35800633cc24d84a709e606ec1ed88ad100e228c0ed8bd9078a2caa5eec28301612ef603d8774967b016459e4b87966a0f146184b6998820f1459b4b3d86a61ede3db8c6506e6314a4f8c37d06e231624f7cc4906ce310a4f6cb6d06ce2d9a3e3cb6d06e62d923e1cb6b06fa2db23e0c3c51b1d1ede1b3835d18b11e460108407078a0caa3c7c3bf078a0f1c6298c670f0b15441a0477f804235ba3becbe106ce2f6a3bdcbdf06ca2f6a3bac05906a6373c3ba88ae8ef322b42808b89167e06c4403877785ee06e23bac0030e521d442a587090eea15dc2c647758eea30cc5b3822718d11dd61b28b6b0ee730dc1138c7e8edb026c00a4761819e33dc0a983150ebb13cc679475b89aa06ea394c72918c60d9c63d47598afa07fa3a8c75118c60d7462b475186e20d94629474f97021d1e0d88b348e8b13ec24447439716) (ReplayFast.packedGroup 6 0x35bc19581af0196100c08646b38a02059423642a78caa1c7c39e871d0d921ae438d8d250e2214041f683c5054e05f40b88b69164e357c3b0829f168e10cc47042a7854e19b63b087d68ca7009c04383c51d0d158e5d48b290a020f141f642a7850214041f6846f078a101c593428196fa1e44595412d87460eac1ad8c5717b21404140807701822ce404380b1038607145dc8cf7029e2e0c065812c85030564237846d086a10cc5dc8c5f030a15cc5c184091ace3172042c001000a0e8c1cb83ab06b6000c6318c53010201dc0608c731676021c1e280850cb6049e67b8761019e054c18a8cf30936129c1ed88d0810b2cec0128b8518ee101c04c8d31065500160008003024e02140028b6116da2dac5b383a116ca0d6c0608b250a72062e3868d970ca904be18b82e6800b0214093800106b6000c15383ad000a30e46198c31009e15841a5871b1a4a14e40608b34800b0d6c2b1818b06b6195438d87230e3a1ae4140804d000a2ef4058808701822d02002c35b0182195438f8db90e3a1ae438d8d25009a35546818539165607142eb85e101622d0c5a481f7000a04bc21d8de9168d0a060ca804d00b2030414182810162021c2f0832116910a06692804d0386053c67b80cb015a35bc1408b39004e2c9a140c53900422e0a0c5c18b0caa1c7c6dc871d0d7201343298c4917c22f045de816305023982329c04d041a0304329418b8caa1c7435c8723009a062c0608653041a0a0a2b1c04d18ca314c1068c43032a158c5ed8bbb038a19b40608b3a8cdb021c5ee85388ac7314c632804d00b203043638b3a854f0d6c1d08c3718c62f7c02686550e3a1c8c35c8c47054e030433642a780b206240608b3f010e02c40e1814f19ee032c0968b88810b049c0008457075a02145b08b6d16ce158c06c800106b6000c5ad8501054e2d640b284350d6d1aae39e871e854f01640018b5b006200041ad82a68d1b37fc243c4330d190a9e280834b0e3a1c7c364873d07da17741df8b6f0aa20d14201846f08ce05f40b8843316c62d5c1538b72810b00040938457075a0d6c0018085187230cc027856106961c7438f86c90e7a177461d855117aa00c428083ed077e0d14201846f08ce05f40b28171086630bc5da8b81187a0164153c29f1abd0216000812708ae0eb41ad8003009a0a9c0428c650caa1c7438f87230d721b2439e8be10a021aac14186b317810a0e02c80c11682021c05881c3029e33dc0658b8b025b00843384085800600041ad8521010a00c422b812d0cb6195438e871f0d921cf41f685d70bba0efc243828317c61af42334487890e1ace0b2843508d9121e5e284871785196e22b800317b62eec0e28cfa825b115c00185010d650216026803100b2030432d86550e361c7438f86b90d921cf4388850107da175c2f085dd077e04b40678cf703860214058412d8e5e11bc233817108662e3c5c98b91053e04b2397c403068a15442aa8b8d08123232388c04d1656021c05881c3029e33dc065877f16f9196e22b8c730cb61d8447446e3859e36a232dcb3b010e115c6398bdb009a31dc5c281710042120c32d83bf078e1ce4633846f0d7b154435ac40306891ace14188e2854f049c0008457075a0d6c00182a71892319432a871d0e3e1b2439e8be1006214040be83ed08de0efc20183450aa2030464183c716811aae0ac80310a020fb4236846f077e10d42018bc1068a06142aa8b8b0812321a153c001024e115c1d6800300020d6c1538501041a310c32a871d0d920fb42eb85dd077e313462584878aa23862153c20d17ad049e000835b00060e541c58127187230dc060848718622cd45c389f0824f0174001812716da175c3438b7083c30a440a9412780020e2c02e839500060134153812718f6315c04080c1167e14e4363870d0d6a19b45ef4127809a00041c5839506b6000c359852101821aac0938b41177a2f8404383c50a0202c435e83ec824f01343888b29165605940e281e10d6a386c058800503ee049a0f0c50102ca1b8c0f047118a720f1438886c907da140427f832117d11aae02e80c10d5600b46af80cf19ee0a5c67984a50936129c00a808f059e36a46d98d8b0e5709bc21246ab80ba030402686ab01821caa355c6ab16811cae3638b2716561ca628081710e511b1e0438539004a196c38646b380020e2c0018c5900ba0d642bd86af8bae316a241c3ed01321acc39742a7809a00041c5805d072a0d6c0018c470d8e14843958c4901822d043558bc102d60a0415384828d570f1401280870d5e196c20184070d562e2c04c802d035e362a357c087078a196c357472b841a0304395850117ad1cae59b8b6913e11ca671b81828d8f31641068c408d5f1c3419546878af60d6232dc6b50d0e02c40658e0c8a43020400044878a022f52128c319000f13e467940018002001c12886c7090d0006000805b04a2001c3638083006200ac0168e7700061484357465398922cdc3298c408a7300943e040018d8e00041288007090f14845ac400184a2001c36380010a422ed2000c6c7000e09440008c6d090e000c06086550e36349429c85218f8a22ac08f811d110a148441c45399652089c5e287090a6e152c5dc80250ee9121e5dd8c3317b6071424381650a72318a000c00116c22db4001820d16c617841908b748a7335c424444878f56)))) (q (q (ReplayFast.packedGroup 6 0x8459182170847049c66e428195762ae414081ef1b6a14a4295825d03fe003c0fe8219052a0b9a1f6ce7d0c450a0613381ea83c714a41aa41df820233c20c2c13501a9049e2a681ee804300846538da119be016c063812719ad033e2ac81ee8043033c5d380bb16f206141408cdb018e030466b8c2716aa05c40d8850103c6334421183ed17a600840e286b10d96077a211c185018e335c61380c116aa0a0466d80cf174e05c40d8850103c6334402c83ed00421ac439e8423031232dc106846d19ba10c439244238f421d6c3e44021819e2e9c0608b55004202ec5bc8087184e06c40638cd70ca6026466483bf1aa61aec647820919b9078e32a871d0d8a078a0afc15f07c7001421a8e5c869b0334043802115de0012140c18505020e841ca83a7075633246688cd719ba19541a6871a850306140678ba70182309c1408cb7032a164466e83e302b62f4c6e7802f0412323a1f1cba7184e2d540d887a1041206e464782fb07bb00bc0f542818b22083466e4185830a0f8a0c8c027019a1cb4073418586b6061466d837d06ca33747108cd0830b0d6c0c2859119b906161ad836706e63344664805d0062020c0ca83dc819f00b40678cdb03220614668805d072a020a0c2c0cf19b600b405d8b79009e031c0608cd7184e2d541408423194e36840c2862319bd108e0678cdb018e335c14080bb16f203045aa8c27009e00b40c2865485030d9c1ae8cdd03ba33220c2c0870e361c7469286b9016207145e98dcf1c5e0eac664853919b9033e05d8b79005a0a045e981850846334402c80c70182335c6138b550a0237340678ca71b42337c093c5d71ad23372067c08706ca013c0c28059005a1954093871d0e3e0f1435c873d199202c41d181c319ba33dc2188209191e1564067442380b2309c06380c119ae2d54280808307db335c1ad838b072e33246a68cdc8503309c14083e3818e335a140c28119ba02ec5bc81c501822d5404383e319a2017421743e380960d9421a8b7b06910a0605d8b79038a012c22b837d01822d54043828119a21584622428187ca0a046538da10bae337a140c05d07c60e2c14043e398de0f761068cb6875b03e417d84df0a1d0a0666b8cc90502336a1a6cd250a7203045aa4281841208346478cb7005e309c394817d974e09ac0f5412d87ba127c1f14085804e04b2002c0531cd90006042828116ce14840be8b5900022dac21a87d502ca2d6a000c08500020eac5b68003069a0012141c5e908a6187c372871282fb00146d080850002000c002828116ce14840be8b6b07560a0c5b6417d9cde2dcc2b58b5b00b60d6c2808433069a2db42bb83a3054a08045b28b6304fe05f43f1873f0ec22d5a1a6cda10507175c5b8418f8b3a022a06cc1c508762122042c005010a032e02d8d68810b036400080cb009e001402d835b0eb23214311871d0e461ae404080c10506021206cc18f0196013c001800500020d6c2b0834b0e36349406c85390bae11ba06cc34d074203621a6c00300b61d6435740d98006016c06c420388460d120c7c0cb068e001402d800108ae063c1928d690759063e0018001069a0fb428080050196013c02d835b0406063c6b48c890d1a05940b88bc117160a6c6af43ed97b20e8c5f0420380020014065834d00b60d6c6b480030a02013c624817d07da1a346448e6f17822ef4101843510910fb62ad85810696121c644434d8196013c001800500020d6c2b0834b0e3a1c7c364873d069a000c2ee83ec88cf10cc47143ed800a063c1a3800108ae16141d6805b0006175c3ac8031000a016c000835b00062f94649850108660fb435988e108ce0efc5e280810ec21cba1a6c5610bae013c1a5871f0e7a016c1a681fe88df016c3ac80c116850d362be8581189a2f94649817d0a0210cc23642a78c32225214bc5a10117022c10c40cb8002032c14b82a718ca0eac63142a7872a0e5c63d42978002032c002805b00060a9c3ac8296854f016c1ca80d98eb2175c63f40cb8002001422b805b0a420a9c06c8bdb18ca0e8c32d82a5019605f462142a7800a016c3ac800305020a5e2eb8c688503001406cc05b1a65033e0938467077e1ad2065c00318e619b46298c63000631cc5c284070fae1f4c267860d094a109a04fc5711b3902165de8b41010e02c2002c001000a0e5c0428b6116ce03642b78001072e2d9c1d58b6b06b6000c5ad809f16b210d435986ab0699027e001800107562dac5ad850107462d941cb8b6706b6016406580c1164a00941e2809f02fa05c45b18b571abe0a5c67b8761053e33cc5b9849b094e10cc1ed88ca813f01644b282810806101c5ab802d0ec2033c08687cd013e0052140c46f1a320caa093c6551b360fb2065c159030a032c5ab4085800200141cb80851866013c00183ab186e0d6c5ea8127176a10d41a486ab0d65049e0008085000a0eac61b83a31862000c5ea850101020d6c02c80c1166a2e1c0438025024e1d3c24140cb804e101c237873b0e7234946cb8e68810b00140658084825b101c19540cb80020d6c00186550e3e1cf438e86c90d721c6c3568723009a0eac09680cb17be030459f8087004a0f1404c80b103ae0fb2065c003000201341ad86550e461c7435c86c90e3e1cf409680810e361ab469283a300fa01dc06082a70ac610d43598b2b0502021c01283c50132) (q (ReplayFast.packedGroup 6 0x2f6e5098227154125b64ba836712d92f664ba837312d12f4e0d581ad115e01f400a4bc5948e22ba1c3c4ab096201a42c18e3106b20d541c38e17089d2f0e4fc821515412f060d581a71bed29a62a3858c948f291c5e0836106ee29a2523ca4714a60dac5274bc1978229b21a0c55100620e741a04bc186be2a2a5dec36706e6291a5ddc1ab035a00c400a4bb986ba294a5dbc02f0029036e6928d6f01b60caa2c9c593089d064e0d581a7007209ac0c9810a867b0e6419e4bb59cbe38444c94ba9803a00644a4416f86b60d8c0b78a6c974f15c42e24a4b974e0dec1c08a4a974f24941b9891c867b106c19e435788ea0d5a5c9c1ab034e00e4086472b8356069c25184b1021a1cac0854b91889e0d625c7c1c50f392e360d581a9088a053a5c5c55107320d061e88340971306ac0d68014970f06c44e84b85970a00f40188912970b247401789e697070a6c6df4b8188860ab2381c4d905fa1c0a5bec4331cba37fa5bdc26d03d92de604b81b48b3f190c2cf84b696eb13043b04b739a2600cc5a24149828a052400a469789ca18ec0d184c10d2d180630086050a692dc618a84f70296073a5b7c5310a52183a5b6c3150272072a5b5c4f7027607325b4c4f70276073a5b3c315028e072a5b2cd210a152d8e36d850a9637330458d836319952d8617f84409073138441c4b4589c22d125adcdc304e52d6607c8278969313845a44b5789ea122a07dc0fb0cd52aee17d8aba8e0b12f43bc8704965318b45944b55880a22c25a4c0f916892d1e0528d12968b0bfc2874b43814a06ea5a0c3130d022cea3a2c4d30e892cfe17c86830e452cf617c8d2696770bd41608322967301840fd4b37812e088259ac1f704551f263e487869657170c5934b2982820ab2593c30d09da1992592c6f704ad2c8e189867f06452bbe27a861a957703e40dc475f87d21d7a4f8c55303dd27be26685ad0cee178c326477f81ae1dfa442c2ef098617d436c878d11091e3e34184411a4e1ad62a786b50b751d163418d268dff132432646bd89aa1d1437f45f18be21af237fc6810dfd1a4e07286e90439133e2a981ec84970c140d282c90d261bf437a878e845307dc11441b7849606da238c4cf08e10f361e684930a0d178e3c087890de21bb434e822b043a08242f149ed8dde1a7c0db48e183da232e2ab855307a522ae0528d1c910b16c4264864e90730bfc69347e389921c123ebc2ff03791f2e277851a8f931ccc20747c785da17d432547c38e6a10f23e0c0bb011d1efe2e18664868715441a1425985da096432547bd8dfa1b7a3d5c57d03f91e863ab871a8f2333a433243ff87fe03523c7c289038a08a23bfc5f304ed0a2e0fb828a8efb040413b477b8b861d7a3bcc78b0df6141a3afc75f0cc91dd63b2821c8ee708c40fb86930dea08aa333c63b0c3208c4333476181ba06ca12ccd0f04b11d6e6f685791cc5041e083850e8ccf1e6c3334415882a12da3a8c6190cc511c6277847089870ba426180970e9f038c0db474589aa0bdc0628da888e311c428c47358e6a1e623a1c55703d91cfe68b825a8e7700e40f54739822a1854156472f8a9a07b2394c4d51a351c9626a8da88e470c3c15f83228e2305dc20380271a711b962a686cb805e07ba364c39718d91b1e02f8cf48d8b183c30482391ce11af606882428d6f01843ac46b58a66183a359c0e50dd20882358c5311cc519b600d83791bb905f601a81ee804305f466e866d194e00841078b228ca71564329417d8cda329c0108b2302fa081c647417d82fa15343c1460d80721832357c4f719e517b62f6824284e300e42ab827103e11aae2ac803d06891a362d082188cdb05f42be8e3b02fa15f40ff800900422c8c3368cdd042a07bc647466d8f0605f232dc5330a56183a329c03d068501462a5839b00a1173601d85cc80a300dc028460d8a9a163e13581f08ad701a46ab45638a8a0cb2290c5450ee910be2ba858c884708e41564389873e163a140c5750712371a0beccdf00422c8c0be80170502337435f842316aa00dc01a80331992323c5d38207042215146538cb70aee09a41528b7917a6010c217807307da1a8c6688d25065e37742058cdb19c20e4c6e344238502337400b800900422c8c6b48ca7040e323c01e803919922e9c2118cd1087605b4613446f874a1642211c46f00422c8c023842300e5120e2ba83930b1d11be0108b2302ba05d45e98dc119b5108e3518d251a96352466b8393078a021466d428180120084591820f042e08546538cb7191e00f401c803519922e9c5aa837b090633441408d6d17a50a060108b2302ba10ea0beccdf00422c8c1408b5502fa1afc66e820f06de329c6e48cd082fb0084591846f02fa33740938c8f040e08446538cb7054a108c5e944a580ca35a20bec021164611bc1078217042a329c65b8c8f090e01945e9815d02f9121e0ff852903dd11be0108b2308de33442438cdd041e3724653448780422c8c0938c8f040e329c0348d6889070084591820f0252329a237c02108762c8a236c01907d910ee2b38049003239f41a543ed80860fb2140c02116460a046478207194e085466e8211196e007466f8c27054a2f4c0108b2302c209a46b4806919a22de40108b230086031466b836907d910be0108b2308470584613428180422c8c2178cb70502329c1078422885f) (ReplayFast.packedGroup 6 0xf14280880f108207543e647af896a12ac251894b14261ebc1c8838b07b6282c28b8a03078a140446847af915e031c1be8a0a825712ac25889b7041226ac70b84550256113a388c1ab095612c40d4814d136e08244d58e171a4611521d5c1ab0352053c4db8209135634cc5dd89af17ba26c21c2c59100fb01f45c4412982ca00ac0d581a9134e01640a7814d053e0a6c4e381290709059601789f08253164425584b1072e0eac225402b82ca1c44297852b0f66031c004802b005a00c43d7807d115e163405d812906aa291a3d9c16500561c442cc802d005e00c406384b509460f6c2de82d105be12c44a389c7139a25fc4e783c50f66194413d842d186627623d9c9d70bb2277a388c165096a00c4251802b018e0f6c19087108f5f12ac25183210a35120e2a385ba825312d425183db115e120c0ad81290b221eba094c15b034e06a44a7812912dd1ebe0d48bd9038a1ecc1f387ac885f151c21744839312263c1ae83731316265c2a3848282cb05945c4471185a2128c2de85bb0a9e11020b2c05d00b602ec4f880c7096a12ac25184b100ee16440b28711000627ac4fa8367115d1c460d4834d070a22bc4b681c5072629b41ae87af14a62f046c9439384120d9c503416580ba016c08a84ab094612c40d4844d0a2e00041a68385115e25b40e2838902ca14043d94389951608245074385939608244e8434d9416082453e41938af21722094c1b1171d01e6536820913d101ae4f3820914a5006600c8a81071201e44fb806b00322a0409483a5188904a61a68a5700d60d6c09486a31a4a1a846cb819314e201b454783b31c22195c55a8ab90a921a52094c19314e201241a68a5700f227dc014806b06b600645408073042a2a742378129151d064e03c8392825305ec4ea407980d600645408079001200bc498819314e20e3c54e820f0252285a0c9c079005e24c41a68a5700d60064540804903262a3c1d28a9d0ac20e143508d9706950e1603580191502064c54783a5153a01e40178931009200e44cd801706b606a40398c27042e05640ae8a39170626ea0c9c079005e24c402480391336005c035835b02ea01cc03c806b005e0d1c1a684570766153449883850d4101e6388827100d60d6c03c8a9d00322a041d28a8f071e29c41d489310092266c0ba834d14ae101c2a68b7d03251c4600c8a8100d601e454e83a912620e3c538834d14ae0e94547854d06b62ad4708870d070b365c32b81938d2a2ae203cc34d00d6006454081ab094612c40d6819312620e9c1c284250e222e4c03c80148e230064540806b032624c41d38a8f069a295c1c88a710ac214ec1ad81ab035a266c0138ddd0e1a365c00289bb00b200521c2c06b00322a040c98931072229c41d38a8f069a295c29d835b1aea28e4138899b0e2208342198435142e2ae473789ba832716140c98a7102da309a0c9c34d14ae007c036858500d60d6c1a383b3184e085c51c819313360e145588d73156a397c3868d970c46310a1c2c34d14ae1d642be806503fa3a044dd827f004203340ae8dda869b0064540834d018a255a1a6c019150201ac1c28a71073a24c4024839b153a15841cc8a8f06b606ac0d6884b13ee357455e899b184e01840328979069a26ea55ec84b13ee156401e8019150201ac1ce893107362a7410b81f104d628e2425c019150201ac1ce893107363112035c01915022af4457806b12f2018c02b884a80d722bc55e8019150201ac4dd805900ce212e4988a7106de0db44258a9c80d70064540806b0713031c498406b8712045455e80ab00da01ac6188a571c4a309a1c4c8af1862295c55e806900b629c4498836f06da2a74547854b0aee0e22618c8af157a0024620893106f60d8c54e8a7102da285c61885750a9a1632620c019018e2a0255ecabd153a006454081ab035a031c49888af06f6295c6ae821513ed30f62aa833c86970d8c1a54c31840e27da20dc41b0c1d2af600c8a81018e24c46a58a71115e0db4425c46f151d1aee1b188ae82db06ac0d680690029006600c8957018205b44fb8931042a2a7442586bb1471212e0b6821113ed1aee4ea86bb12f212ac1f2816d13ee128c1908abd0a3614144258207054a285a1c9c9f7040e08541088a17153a0e4c51c46bb803202e44ab416d8032255c1f28035096a069c25181ad0152033c1ec40198d7625e40b6801917c6285a0b6cc41187a24c41f284b5094602441ef835b06ea354c52b4019987a24c402381f518821aec4bc820b184e28e42a6860d13360064031805f14e226ec0ae843b18610066620860d1336153461e8931003206ac0d68d5d14ae27540b680730d46349472f8b7b1569310661e893113ee3104622c2151539310e5f1897898831aec4bc8c4104d2285a620c9f7187a081c4984c3d8d7602ec4bc4bb7835606b45db4c3384a6102c43546bb986624c41f284b5094602441ef8c3d00ba29c46208a5700ba29c403b88af0d760d9c54e4c41878a0d7403b88a2987b30cc49883e5096a128c04883df0356069c0d68bbb14ae0f14405801513aa00b40d8899a87270a942bb84ab096201a470b835506b20e4c2274c3380da02ac04883e5019130c63c18ab0909706a44ea89bb038a212a613ca17041e2a725f2c009016d292e4968a4b115d2f8e0d681a900c202da5efc37b0706293a5eec36117a5))) (q (q (ReplayFast.packedGroup 6 0x2aa422780790d4201cc1ad836d1cee29b203ccd970cae34cc5364077835612ac25881a900ca39bc14d8e310896055a002c04f042a27cc015807d00d601dc03c898102ea0e0c0028009006e1d644a48bc308760e1c4f44005808a013c10a89f3005601f4035807700f226040ba801b070612d425584a3096205b44f585611cfa001203cc55113e60e0c25a81ab0956128c25881ad007605b400a89eb00ca15844d48169086a001438f873d1ab20d0c1a283d1076901de10a89f3070601f425584b100ee01a42c18e311c2e2e4203bc3b3115d01ae015807900ee01ac1004077923201dc4964079805601e402781e50aa627c401c80350012005c01e81ed0eb2091406c80bf010a2e1448c8909120224b449481770306101c38986c101d206c448840858726010c1be8a8b146a294c4cb837902fe01cc3548717010a0efc08c85bc86fb010c5ef8217130e28a451881750c3a060a08cc39f05a20b7c13b86510232085c2ea8a42823312c425184271516294c4cb840711b5036603c8be30191013e01584b50946013c06c837d0aa627c401a803d07b6046403c8be3075501e603c892d122a083448c43ab809e0df44f88035005603221cfca3d042e2a821c9c975042e259a1bec0d9005605bc1be891900ee384c496437d805603640b7837d1c2608021bec02b01b205bc709806a82df0df44898915040a246206cc0d9001227c4027802b02de01f41c4839317860e7c001821514f90e7e2ec85d706422ab21c9c925125a175c49a416f81b200244f8804f0056151c04f858b0aee0c840b78925126a17644a0416f82de0e4c2ec8a1b040e27e21c9c003040e282a0b7c9fd040e2892094c5470231036602781ab05a2128c0d6812901b227c46ae8b7b02de0eac2de433d86d222ba08cc76909050366094804f01b216442c5839f0a5e2e240b785ba81b3013c015807d1b922e24015807d17c6032406c803707610366015811901b104a601585290a8e154c0ff807d825201f4496416f896a128c05183da81b30364525404f809e0e4c0b783a5067a04a462a839302de0e94027833d02520fbc2dd852f03fd0cf60b783ef074a0e4c02782d10946154c2dd85bd0a5e0cf45bd83ab8642110219ec1ff00f105be1c9804f017e0cf4237816e869b18cc707416f915e161c45781ad03563574529897502de0d8c5368de317b50cf61c9804f018a0b440d382df08de0d345c480d907a2154419e803b04f601fc4fa8953132e2a940d882530ff5036645780d9042a0dec4f340d9915e04a45298de306c603621c9c04f001227c45c5839308de04a403488af01b20d8c1b78a528727013c062800913e22ea405f835b074a0e34094806501b20d341c2816107122f0c1f6838b92ea08544b243898afa38521c2c9b7042a26a206cca6d042a27a2027c0bf018a00ac4888901120a021c237892d070a0d6c1c683ef12420e2448980770412246448a804f00ca02c6015890d124212ac25881a91d0224f422a80d8809f013c3ac89350c461c7435c81fb01620a6c0e2890c871300ac2a989f1001238642dd89350a5e089c0ff8914870b00ac237892d00ff161c457407980f201fa1bec37d0422082c4f0437d93fe081c4f2434d938e08544e84201946a08544f2406b842e01aa094c1291426081c4fa4129841e08544f0407f946a083c4ff407d922a08244894079842e082c50940778426085c489406b925a08444fa402b82ca01f403b88af00d6016c5dd80790056160c1a6402b82ca00ac035805b00ee22bc03c807f177601f41008129069b031c1a68213177a000a1a6c7b314f904a602d82d905be0df4699407f80b62eec69f8a4680f315dc534406b80ee01f40b2802b00d6164403c407d805604a41a6807f00fa22ba03fca3500b62eec51482d905be01fc1bb8d231a6628c41bec445170101f602d807c869b016c2a3857700fa1632094c02b025202ec4b3412b80f60052094c02b02ca01ac51a854702521c2403bc35b00ee2f4a094c9ff044e28f203fca3514560d84514407993ea0814509406b80d6084c10689e080d7279410489fe805712ac258802b032a0624095806b1c2e2eec2278e13010239dc5e2406b805606240ca84ab096201e40358547072e164c364406b82562edc015819500fe04a40358081018e22bc1b8837714f904a60958bba80ff0e244f9406b80d6280a03cc0bb025600ac03c859100fe2e2203cc02b010200ac0c484ab09620654226812b035606b409488af148e0d046ae800100f20e241b2834c825701d401541299426281c507836b115d00ae01581ab03520594094812b135201640a7814d053e0a6c060843104fe27ec4f08949070a27d40638003072616641d58b8d0af627cc1be88af071617144f3865d1c4e14e21d5c431096a12ac25184b113d6112c1b380551c5e34f44f3439385b212ac02c81a90356053414f867313f6053c25180030726145c23b8e2f171a1edc457439393f2000c19089fd0cbe141447e412b825600ac02b805b00b2258c4d58209136e027c11389be825700ac25584b1070a0eac388812b053e0a6c3d7844b1c5e01f445780c7069a0e4c3d9cbb914d91ebe0158129070a0eac388812b053603040b28b8d07121ebc3d98083115e031c018834d06e201aa3d9c20912a60e2425a81a70956128c0d4839107160f6c28b834d00d6) (ReplayFast.packedGroup 6 0x1a32366c6df03031b340c047698ece05f4139416f89da0c346768ce902dd1d9e139855704ed1d8617882210c9f1d943274429847210a225bc2750aa612da1dec3bd05cd1d762a182208ea30f0c1c3474589ee052c0e947398d3e1e6239bc54304350ab635482ac8e5b2be4575821315f91b0625784a1084d19b63368add17d6083c5fd44eb8ae21b02137c26f1689048627581208e57131c06f81b28e3f0c44191471d801e07ea388c2f31a01165618684ed0b2a2c9a37fc3611629017e0e7805f19e51b263c1858b0d8315cc33946b9948a2abc10b89428d5316046dd46a78b161e0c2b98d148d2b1a54108820b17a91a5656d820515b119b6336820d04162b92336cbf1042e2b6a2f5c5730bd5197e64d8b03042230fa328c0650eb119163d58e7f1a2918ce27483aa851b046c1464627801207ea2fece7f1a4607ec0328450800f13e418c80068bf318b433945f7820209e20f2c5a50ca208740f282748bdb04fc1a784508b2b33ac0e3416f82de1ce40e34593897233fa037c13700dd16362d6821c8adb04c41ff455f899a0bcc2af81b28ac711e40cf455f8ec60cfa2a1c6ed0da914e603281fe8a6313e43aa45218c1209da28ac0f102060052227c4d7089d01860a481ce800f35040308006859f0b741678274899703b400a434d869a0b4225bc27504ee00e40f744b5847600521eac4d706620f54212442f8c5610ba1dec3bb077a0862258cc11000608245f644ad806a049a11ec23d05cd120e01b834488cf004c0a9445580b607ea227c33107b111160738193037d097612e82e6887713e418c8672885f189c29a417789b605da214c31505cd041e17d810687db049427581c687ab12b41ec43d18b561bfa1e7c30b0ef50a8631d82a08323061c0c8404f86f2013a1d5c30b0f7d03a627180e8869701241a5439f862e2ca21c9c1db16e90e2e17587608047008c29041e181a607821c4c2ef02fd05be276816e829f0c1c0a743878052158a1c2c55716f50df626287c686870be459142df86f23842168c0271cbd041e26d81068533014c6e8428186221d72132c2f7037902c613280b0813f155404f427b807a033a12fc2f90e89094e2708b60840701a473b4201807a0a620c8c4f9037e039c3aa85790c69061e1888b68830712f41f4850c82ff132c5bc41778a1e36a4044810482df0c34331416d85e613343688cef03661dfc19f414f89d21d420a6c4e30982142a090cd79038d0466275811d038d042e2858d6b0cc503a622c8d0881cf13e418c848a81b304e418a82a881a30c6463040cd879e0f5425b40b181a217b204fc03b0405021608e807d823e20da03cc57b0b8901de28a8684809f05d46a3404b8a760cb2015c67d0e6e193200cc03513e1001600c80050ede12c402784ab1b3a15d4225802b1c26012c03b8079040e288c2338a0680f312d425584a3096227ac23389fa80ef283c10389f28097151c4f8806b006a367429785bb1b2a0fbc2c8402b8a8e382c015804b121a245402789290a8e12ac16c82df09621a5422782af127a0a1c21b8892809700ac48a804b00ee05bc01c89f080ef013c2a381ab095612c40d48695030e01e403b872b0012053c700844a80ef09fc01585470d2a24f42b6860d122624a40d581a7007601dc086810b1272100c12285430bd217f43b385f90c3e3894219892080f312ac25881a91a760544033844a809700ac027892905a2128c16f84b11212012c035891300ee09ec49c84290812094c43e40778056151c34a893d125212ac25882811242112c233406b807a27c2025c02b1212013c49484a30962109c48e8407009600ac494854709560b642588695127a162c04f85310aea24d433986091242112c32884331282197c479404b809600ac02789291212101c01389150a8e24e42a084530e1a1c4c3b58695127a15b42f485f70d1219142ca85b8809700ac027892906b60d7c2178920800b0064027802b035606a4035800503ca154c4f88039006a2dec0048017007a07b4122804b00ee2e144968929121224e429d83771bba101c38986c10e7a1dac0738e0f121a17a449e829f029a055c0ac8d5080ef01dc03c899712a62a945298175080e150433687130d822e1c0744079841e2f7c4a58983143e280c7088175080e1c4c36080e90362272a03bca8b041e283a025c019000a154c0f6824500d62dec02789f1007a00e400b8009006a079401584ab096201dc5f18e17089e012c042807912ea25cc4b0897b12d22f7c03e8e10810b26dc4d7897d1366270c4e0853b0cda101c2f48e5680f3010c03c8a8b149e264c54a8bdf02ba18745da407980f210dc5548a61134614ec336807d9a5a039a03cc07d134601e44ae407d808610ac0d4807d132e267c4c4894517be157c70884050506021c38b8851024219c203ec07912a6256c4a68bdf1c2217a41a6407982d2010c043819114a629745ef825f0d4e01ca025c017170a24a44848901121a241407380cd010e012c396400580d6013c015807d000a2f8c4828079125201dc4868e17127a10dc25584b1089e06a472d891080f301ac015807d000a2f8c482804f00ee01a40588910800b013c035802b00fa01dc1c28005151601e40348a6d06da01841c589f5003a05a41f68389178501e6027806b005601f403b8385000a27d400e8a8b02d2011425584b11c2e)) (q (ReplayFast.packedGroup 6 0x31c13b827b0186153438482d306ba25c4506822715090b4e502896b044e296a061c9ab018509de06381e30d9615342ac89ab14dd030e52a835d14fd02f61ad802f01060b8c25982d305c20b9405e80c30a4a09dc10040c389660b8c1ad802f05ca02f404181e305a60b841b28e03032a030c3b481ea818712cc17187c105c902f606180bd011d0b96017835b05c212bc00a82e506e114960f1827b06c90dc60f1835b096612840b280c701820f7c6a9836586ca0dc4535835d14f50dc61b8835f14cd0d965248a4d06ca2942172cdcf1c06035213bcdd904ed078e0f187450b0e09ec52a4287841628da0f1c6430c82270c1bd81e312e614d42bd828700c6017448389c7122d0a1e4e1837b03c625cc1ad837706e61b2c48b86410c8614d42bd89370952128425982e50bde24fc493892b0ab614ec2928353121e10c4143820d1236182c49d85e90c3e1dc43ab859713971dfc49942779c06065413b41e393860dec1ad852904fa078c034805d122e241c4db89c7844e24da4e1c74506b6270c497805d03c61d144e186cb125d1d162a6874493870de41ba835b14fe2a3429289c31a4626dc05f897792ee28541138aa2938726ec16d82e11bc60aba1aac3b706a925ce321864112e5270649d842516a926ee320863f137526fe1b082d0937715fc221862e936f190c31f80788c17190431e826d0c151d1632186410e8926c61e4832c8eff190c31e877e935f0dbc1bd8a48935726ac1b38373149126ae5338361149926a65378a5506c624ba4c5c2f9131522b626b88ad0859269e3468215041e2f52150c5c305411c8617885ad00550cfe3688cef0df61c8419f49a389e60c440e7499f8236360415a86cc8cbf197c105820515ed15be2b78da493372f5c5f5820715b9131e17b84c6932f265c57a8b07040a2bfa4cbc9970422082c61d49979896081c64c499385f210e24c7c11b060a25324c5c6830881262638886218c42071a4c3c38b0c420462324c2310c911df611c82bd0ef9260e34e874c8c0716d430183d2930319fc0e8479b8c761e6c1d547c986fa17d43e4497f85d606ca4bec2f70e3d15b6077856c92f71524705439385d60e4a3c7c4d30f1d00ae25f802a8f2313943c8850a836b0bbc0da418581da061242dc4e509ce138c42d47638ec61f8a4bcc06519ed25d611c815692e7160c29a44838fd2119445c43d787ae120a4b1c9611622258c58e496f85de06ca3c8c7910e9125b607c81a092d30f24597496789c20f4a07ac00d047603d43d94429835210a24b2c5150a1d25864b08cc306c633324b1c361162d25861b7837b19750616200818492bb130425e84bb1019256e429845910b1255e47d845911ed042e272810a91e739bc2254813822a2532054c8f30151028e0518014830b08ec0c24419897e130425e8812882b106420a4821897e130425d8820899700cc26549538da20e22241c5510905253e07e803e8db71b6c0e3494d89ce2d8c0e3425d84ce0972097c63f047204ba396c94d12a6253c10482150e59254e4a68217041a1cb24a7caed041e30ba4a6c94d129e0814108872c929f325c1038b04929b312461c820b15e51f863f0894d0412085457d494d95e2083c61b47e198f62c741038c9e88cf119c3f284590fc1252e08e8bae929312fc25e88d4928f12d417349459b862d624a0c50d0db6072249ec2fb034e14cc719823c85170c0c1454767897e12f425d88c88a431d9c290446788be118c478400f801e119a0bfc0970b5e05fa3b9c2eb03ce0c0c0fb89e30ee524e65a681b1172d06ee18382e90c7606ea49ac5c3166924462e182ef13dd133e13d84cf1b6a04b2002c4a312220012498c0e311fa2422496c3ab1a160f42494cd0b0c992476118891c924b36d439d81b89243079c627428d860a0a32305c5570c15131e26d8da885470b9c15184c68e9f039c17b871f063213e40e7829f04a206fc0d3863f098e023417346a78aae14d231bc31305f21a9c2a485470871131e0698636855b0bac263874e849f07ec22a8065032d029e26f80f7014d018627b8060848f093c12382ac8dbf1d0c26784388377170c3b940a7814e06ea2f7c57f0bdd0a3636f86fd051924761748690851b08c415a828c82232d145b9811091a716b42d788d29233154c2db491585d6037447e838a84af08c412b42598bea13140708258922724243b1837c855708bc1554649823e1922164cb25059124462d28b3c8bf30c5c2fc47458aea14d22a1c3150e8905fe110854302fd243637b82c88303060436946678606170c274866685570aac0fa822a8e0f06fc07385110325192618386191b62053a156c7070f1a192206ccb6d02720ab406c490985d6131c07181b287db0c141f649059cfe1eac33949018da206ca47ec6d30dee0952479c035006609ca2ffc2fd04de0c8a2fdc6210711148e2ff85230bf523462be85c4896f0bf425b83d284eb09dc01c827489db13b418681c690a30bf430384d907a5212e17d87cc90831a14191480f8f6600bc13947cd81f21da455d47c78a9a152413c47bf8a6614bc31a447388e60ff41988d368f7b1d9432447b789ea19ca144c7bd05111ece139876703dd1ebe3b282228eff154c2dc477b87fa11cc26b83310849051e0a38143002908f6320823c8edf135c6ad468d95ca2b6c1048ad884df09bc129408d811a) (ReplayFast.packedGroup 6 0x83c50c85831a461084353827f053a26f455b8021115e0e3454884370505013e05e804f12a2014c5418a4d0c7a0f240c5404f949a015c00c80351b6a2a0c0f782450aae2a1c027826b1322102c16887130ed616b4291404f802e299c3a282a914fd005e00b80bd00aa01dc0278a7f02fa2a1c13b8951006a36d40f782a904d626444df870d1b2e015c31f80b912e2188c6868a84855328bc10b80c1124d09de00b80bd00aa01dc0278a7f02fa014c54186430c7e09dc39d826b145e083450685cf11a22a1213bc3c9150e128431e84af132210b420585ad119105f6321863f00a62a0c2e78a8511a22834107820d124e35d4517404f802e02f4029854d00ee015400b80bd00ae190c3208a8302fa2a142b385970a6a15cc2bb8a89141a013c2568950809f14fc31f83c9009e1c346cb86890ade185c46b417d8c8615c431f85c480ef190c31f8077174e01dc02a8017017a09dc0298a9f0532285429f80570c7e343432a817d0e362554692804e84ef01dc14c8017017a014c2ee85e114322afc10683211475067605e805280ef01dc00b8055017a014c55983c30c7a062e2d688be80ef005c02a80bd00ee174c029816b8bae2a7a061c0c112b101de32186410a9a14d42a680570c86190431e85770b6e174c50c86550e3634940be8959004a0f14195832d080615043048ab680ab005c05e86430c7a015452a854d00ee16dc52c407780aa295400b8a4d0c8618fc2e98ba714b5015600b8a4d017a014c2ee8a5880a7190c31e8918809f00944d84017802e115c061834700ae190431e80c70766014c52a892f009201542ab82710d822664308804f02ea101c136819d16fa28dc555820b1cde285202ac0c300a62954063801708ae0d1c1d98057094212bc2128b55154d014e0638053123e083c50282990efe296c2e78a5880a7014c00b8457018e190431e805500ee155c138826d0d82184203bc77f002e15840638077156e0d2c4994077802e115c25784a1084a030c0638347076601dc13b80570c7a10142d688b280ef005c22b80c3068e0ecc14c8457095e128421280770b9e2b0203bc05716a9015648d877f041e0dc450085cf053228fa029c0c3002e115c1a380c70766015c25984a1042e247c4e5877f00a6155c138817d0d82242c1f08903080e0f244524053923e115c1a383b3094212bc4e0404b82d60f8a00bc055002e012c5198217041a24ac508877f1b422a442e78a92809701dc16983a7002e015406186b90efe176c1b84017802e030c5558a8d14aa015402b864105b618fc170818b0a5218bc3188431088e26e41548053009624ba029c05305322a8a029ca3702ce007c02980570ace3a120c5c01701862aac02a86430c82062c51b8a1504160a1e063892e8317160429a4055802e030c3058055154e2b1c1438a21041e031c49d40558316005c0618055155601dc56585db0efe0082143c6410c7e160414e863080ab062c06180570c86190431f828705c615841a6862f0c6210c4223829d06ca171c02a4365940a26144d682d100a632021a6c0570186062c03b828705c616042bc834d144e175450e434d8af2015c061828705c601560c5860b00ee015402b8e730e36349422985db0baa0d92171ca5513320b443868d9705c6160432a8a1485c7190431f862f0c6210c414e856f14290a1e135873a8317005c1a380570c8212a431f84af14a22a643058a970316265422585290c5e36ac318418b868e1904257863f09521c64508818b05a109de171893a80970e9c457401785a6005c03b827701860d1c02b863f151a294454983b3005e012c6ba8a970bd2343422581f1132a09141a6404b8c8618fc519820d11a2284200bc2770186005c0258a8d15461dfc54f8299142a14941d3892f0a76191c553860b050d14ee31e863f11fe19ec1f983ef11a5149654f80570c7a16b445b404b802e09dc02585db06cb1dfc55942998c8618fc468404b8c8618fc2e2857d0096176c10780c71395012e3bf85db1431005e13b80c3155e2b14532877f157e18fc6868057002e05f44af83c900961c346cb8299138a0d943288a2686cb083c0638942802f005c0f7427786ca09dc2e785d50efe2afa229cac914ca26fc4d2444b8072163a13bc77f04ed0f662f4868884ef01dc13b836486e328ec10b893286cb030c5468077155e1744172c77f153d01de31e863f00ed0b8e1078a2084ef173c54841e38c86190429a40c385a60e942a6877f0b1615cc06181e3095e128421284a9068e112c55b8a59152209dc01041e385a60e9425784a10a9a030c21281e30efe1e0c2c5857305c6156c2cb82e514be2944531853d0cae17a43d042e58ba2153470582e515362844190820b14650b962e8854d0b1615cc2ad8e0b06962884172860d041629021a5c2df0e1a365c1a542e589520d1c257844b00da2b1c56489a10866101c0ba87df06420682061c6410c7a09c406142e380ae296c5498ab31586007c29f86570e3634942298ddf158209c44ce42d380ae22ba0f1c1e3075216420f1c54d068e12a425084af123e078c49d85910b160e942b984251256112c49f8277880a10cc47841e38a9a190431e827108de030e360860880af1afc02b40bd896612841ed801907b1015e05e805703c609ec4d440bd80ae078c13d89af12460d8448f4057817a015c02d81e306b6))))) (q (q (q (ReplayFast.packedGroup 6 0x30941048bf71b4230a42eb85cf182e0d04010437f82ca008400d8c25024f031c2ee8c168037387c00d40bd84162fda00dc12700362ba4028c54b07461c2405e84428037307c0938b7f003605d432b8b5f0a960dfc028839b0e1238945998c29181a0db4236437f96be305c1bf86490ccf010c03986a11b2e19546b48bf68caf2dfc60f81750036049c5af80430cae2ecc0338065181a2fdc1b68e228caf2dfc60f81750036049c08a8c1f04f62f9c034864d840e2fda034cb5f008601a4606805506da1a92093c64d17ce00f4093464d8c9a09a45fb464d8176081c57446499aae3032321cda10bae30a2318c0c1166518be17f8966880f07340e5849b080d188e006800902a500be0178c788ad30e4c69085688c3f0c2c488456983b615a20efc47503bd0a0e1b6828280a70fac029426b86e609aa301c2b50c91114e33d845289430c3c250407785fa01da163c4dd0c05015e33e805685570b1c15540db804e036a30bc2f90f1d184617486668c170bec4b2458d860624d212ec2f10b19005e00b825c8c1313d42f7c2f9062617a633f81130869143e6fd850f04a117561138c148ba7031c28e45d1817e147223bc4770a39096611882588b8f139c6c045c589ca19920e0c4e1038116de11883e28b2f075c484458f934e1a345f8820717c1077e30381de8b070c14450458185062c3224ac3cb092a10322bdc4f309a115c608e845f1299159e22f850a8227044c245450f81661b1a26ac2f709aa1c942b3850e8adf33cc02f81768ad3117c0a64567934600cc140456589e21a04189848a8abf1b340e3455d8da233bc3888d070c9502261f9851c8067022401986c68a8b33cc203c2cb1b51044e2bc81131a4d00a62a284070051156e031835289a313441f8851a87af139c36d8508825f18d4097862e806f00dc1eb83450aaa0f4a2abc3750ea114fe1fc84c5898a1f2229ec5ad0b5e21ba29dc5c311cd14de1ba88ae843f0c4c3db40a383ce087a04ec09d014514d6050876c879300346de43c78a6a0f1c5a883c3169d0f1e1e383c9197d14d66698b53078a3312292c7330e4d148e272851787d60a5614a83aa895f1c0c24244a989f210d2150c67b05411096187842489430aec6b1445389ca0eaa150c30b0541110e5fb8c29044e2d7a21bc2bb068510d633f861a88670bbc39544258576108a210c30d0231102e0f082e687c70c2c3cd43e1862634521ecc1db0e550e061b3838116190e9e26283f901c21f221cac1f717550e464948b26871b0f141e18b3086ef094c20f8b4486e3300c4b48c1286d719ec186879082ff0bbc0bf435589820d521b2c36f161d0d7e4a9874a86ab076c2848d2107250d36184898686970aec1914347856e079c1188914865f161c2f34255921a09520e0c2ff03810cae18c8b6885cb137c5a142e386c62b92170c2f505822cec16a87b285b702040d042d38712348424642a986161e4214ec69513350a661898b3a852b35ac283428f86221aba143c96106da0e0c1bc8cbc85070d7c1b58b1284ef0ddc58c426b86f61bfa0f1c7630711067611c82bb02d9062e1e38c0682fb17cc06b855e82d715e470a4155852a0a3a061c5290a5e16ea05ec57702a901e602d8c6e80ef181c3be405785e216b425f864c80ab01545d684371819015621a84331765014e1f488a2805300a4197404f89a6262a00bc27b00ae013c1f2805500da005c3a2805300ee160c03489730a6e155c3ac8de306b20edc22185dd14aa2a9c5518aab003e0f0c19685970aca17a4673407780a6005c3a2805500da013c02b807714aa285400f853f07860cb4386820b146e182c55389b7154625dc2b48a550a7e0f9403189b71546165c34485e9155615fc4dd835480ef013c2ee8053802e1d1402a819d153e014c1078a1880a7067400b805302fa2aca029c19d009e005c3a2816a802f013c1f280bd002e01dc0298a7280ef005c03b8a6f00aa190c31f820f141223442e78a7480ef005c03b405580aa005c3a28077809e0f9405e86430c7e014c53985d300ed0156027801700aa29bc0ce85dd14e5015602783e5017a015403c80c300a624ca061c19d018609ac13b818b033a2a443208643156615ec29a8557156e10140f1804f07ca02f41e288c6833b013c1f2819c84ef190c3208a5914b6154c2bd853484d7175c02741e3894212bc36082710849062e02b81e280f3015402783e5017a014c54f4055809e0f9405e80570c86190425084af00aa062c03c8a5515460f0c2bd85350aae2a9c0f18a8d084a101454683e5095212844e985170a0223120f1c395115d062e02785dd125d05f6034875880f3177402740558ba6013e00b804f00f2015414387450315015603c804f00aa005c02b86430c8205f45248a6f0a7e15340f1860d0c16263453b82d10e1a14d42ad85710ae629d453c859707b1078e00b8a2d04d615340f1426b8aee082c504417d80f21d140be8a370416372450a417d809e01543a28079136e2a8c19085d1155d01e603c804f02fa09ac13b89b7126d09de02b8391115d09ae00b818b818e248a0bec079002e05f453a8299041e28220bec079009e01540be89b70bb60c84562417d80f226dc10b8a3e80f3013c2e78055802e01543bf8a7280ef2e9c53a40558e8a0b94321863f00f21dfc52c8ab30aba1dfc0638933003e015c321864106e2) (q (ReplayFast.packedGroup 6 0xd8e1138bee86b7139c4a043598cb618ba157c6b704720aba1a0cb1b04d60d9465c413f868221e2047c49f011d04d609f813483331fa423188f680bb04fc226805d03310d2646d84630fb10d1625d84bd118d0d0644c88df04b223ba199c4790bd9087e3d58e7f043d04d609a8014865b19f442e42e590be19e442e4259856a096216fc67b11f50b66233822885a316bc2f242cb8a5a19ba152c55516b509b6136887e853b0cd4096428d8eca1c2a13ec5c3008d09b62fa88f084d3139c4244241853a0904336426783ee200a120c54d0d9108f63208240806300c41b8412f847a04ba0fdc11b07ad064618c863d03520be4254867f0322023471a80e680cb2ce40fd806518d508b61468d8084531214610422583d61d0c00e40d186be060a031c57f06b234d403180d083a70be433f8440837b13dc0a481d2826f15cc2c585490a8e18ba07dc3190a1d029e0de80fb059a0b2c050809b0449029617280a509be029c0758136806713dc14783111a262d1401981ce8247111c60740f1880205140788122827b13d402d4133826604f429a42258ada083c03781ca82eb083c20341379b520b2c10781cb0a8a04dc0ba806e841f02d4112420796da080c112404384060c5426d81cb19e6050c25385350086062a101c0b516cd07c605a817683bb13642f7418b820a19aa0bac4a70085027e17b83110add00de17f84e1006e070401d809f068a154431741739bfa344c5a2803304a105a61e585250819057e26986830a31057607f80150676109a0aac44d0afe09f200cc65d04fe147c30c8018824f08e415e839e81b718b46f040cf81020662065c62d08a102f617a8da2813310442478412810f0c0c114402b85e600aa03cc8b508c223c2021c5350dc6023a018c031008501ce075853480db1394273885680d304e45b68197016602d407f405b86260be426e85e880ab10ec18b87b7079101465a380c31071012e0ec898e809338ac2204047861608b2022c2d9095611a2021c38d165901060eb817e80630dc41c6818a805f197c64d8c51040e2c2a014c2051949009e6598c9b04123142011c2f10fc616c43ba402199ca000a00fc4bf0ef20df200ec27b007210aa00dc7ab1cfe140a00cc01b15d227744ed8019184a085c5ff820f17ee08545f3801d0042176c017401d8aa627c40f6800b0012099c0ff852f043205540fd401b80362fdc00c8c251b42031c61485d7182d006e00c8c2500362f9c0b281270041006e00c82091849006600d8c0900322fdc00f8ae90d7e00c45f3801d16fe009c0148c6f018e0174011402980322fdc0188be7003e2ba435f801b18120ea41cb8023982e303432a871b1a4a008c31840278062009c5f3401d80322fdc0188be70d7e007c574801b1812010460f80290e1a365c2c883970039010600f8dd515d100c600f86e515d1009e5ff8019040a2fda00fc01b1812007c1bc83750062307a00fc041004e2ffc00c8bf7008e006c604801f040e2f9c306872f16fe09b40ba8c2b0c3a0b42020c01917ee01041038be68083307c0138bff0a9a11bc60b878318521764017403188de305a013c0190179007632a8c0c8033010400e80cb15d2006c604801916fe009c1348b5f008601143518d250061011635f8072808300645bf801b1812032c5748c1706ea01045ff821117ce00740138269095a2d7c5998043010e0f1403986a30d5a036c04c401d81962ba400c8b7f02e605745ff82a51765006600c80cb15d1006600e8c170036302400f8375094a2ecc022804917ce18341388bff1856059c2a080730d46349419683c3078a008400c8b328093007460b821117fe010670980210bbe00be1908c2c803b00742bb8041074a0e3c0178c1e808301042378c1e8083007421882030aee00be29c8054803b00bc00e804115d20ea403c4041803630241528bb300621c4c39e846f12f6307c615837902d21014235403180363024237897b183e0b7c615401d80363024017860d17ce305c6b48dc90082016c6068ae906c60d2438d8d250aae0072017c591005e3724606402f86b6006c60480cb15d2007c5ff8577009214e45d981670d490076709802080370074612801b15d202ec028401d80362ba4017839d182e00743218bf6803b0e0c017801b15d20e7460b85dd00d6008200dc3410062309400d8c0d0ad6193200dc01d003600c461281dd183e0db4103821117ee2ffc13482a516be2ecc0b480690ccd00c6018801b02be00bc0368399183e083c5fb8dc9181a15841ad8559019e112c355806517fe100c0258bb280db057c1078bf71b9200bc2c2806d00360ed410a841d0d562f9a0afc02f00360ccc10a8be708960dfa067c01b007608542438be6806308545f3402f803600bc5ff803117ce08541048ae900f22fda018c559089500be00d803b042e084c1068ae917ce2fdc01785590ca604040f8401b803630940af8bff042e084c5748be70062033a0afc15f068309ec5f3415f82be0d045fb839b15d2006c10a8c24873700c41d0819518f10d0600d8c2506820e0e1048be6868300f44f8802100363094107812715d1057e00d8c2506822ba40af8c0d1b92083c5fb415f86822ba400d8c2502be0dfe10b8bfe82bf006c612856116fe307c1a08ae9070608545f3803d1ae630ac204815f041e2ecc5fb8065090d0d061bf8be70036) (ReplayFast.packedGroup 6 0x20da1dac823071e1fd21d4c4e311cd0e3e18482d686ef0fac24642598e961b4412c436399de015a15bc4c1009509be3f7838b10550966408838b10d906e6421804b111905ae1c48826827f19ec42f40f38e0a2172078c2f7098e03cc29a403387d21c12015c02b0f9e09bc01984f501e22dc42018039037219d404f802b117e21b44468259118d03c601587cf00560d8a01dc03b0f5a075c3d1403b83b607643f7402b806604fc0d48b71051e05ac01588ea805b260c283402b89f600cc09f81a916e20a3c0b584f50626017c0e78145041e00ac29a85bd0eee00ec01681b90cea027c1f485ab00ae03c43c485c10d3a19cc1a485e7088e11242c283c707660fd20b5c31309ea18fc17c867f068610d4245816b011a0b0c6c88992805700ac0fd87db0b560bc402b87890dda2cdc3d2413f8fb200cc01581db03b204fc30484e10fe904fe01581d9027e217210fc3e906ee1bbc110413f806600ac0ec832d027e087c2d585bd106e07dc15b8c9906f70c8465442ed86062cd209fc62d071a0e3c1c685c103b20cb441883e905da1c52019c13f0f9e00ac0ed837b027e0ea40198810875300ac0ed837b16e204fc27d881100721a14161897c86f70dec09f87ce86f704fc1b1c02b03570764421413f827e1f7409f83a5068904fe137802b035600cc1b18411005609bc0d5836309ee027c5b88033007204fa1b1c67b051e139418884f7039e051404f8b7100be12f429a820f0b961ddc68d802d07d2114c2e1849d0f321bec283845702f6118c1d48b0103ee22420d5c02b03560d8a1bbc4bd0df61be41e6436383b2217a0d5c67b068904465a2863d05ee069c18780bd035604421a2c3e908a6170c200879684df00ac3ec81fb83b62062091c67b1051046e0fb81e7187d008e0f3802281b707640ed87f48057036c25c84bd097e00ac30488be8057046c015867501b60d1438184b905f2349c220854f097a13f426083a5102216ec1bd8c750b32035c20f8d13183a170c423836310e1046e4a480db8236036c015867503a209bc1bb40db880e235c08d802b0cea036c27a83130c120774245861b09c207ec0bf83e9103e1ea43fa846302450dde161834282470ed40918d8884df13d4189848b0c521824251861b05f218f41cd8e150b420f0c4c941fb81b613d401586750236182427081d103ba0c240bf83e9100a207c0fd87a881b7101c06d885f06222dc41da88a1037a0fa40fb8bec81b700ac1d2811b0c7a101c33a80db1052069c41c825300a22d14689854f04e2063c1bb826f017a07f42c580c10e590dde33a883904a6153c2dd8599168a035c68982f911061ad41bb836309fe0f2a1b1c4e70cea267c450830f064602e414d836281b70e9417c867501b6220c1a584e70811036e18484e7074a0e2c3678ced038e360408a88a107d2036c1aa44098812228208dc02b0236104e33e88d4845b0e2404b875c829304544c4411b880e00ac33a841102360cb433e8149037300e43a7411b8056101c20884f50cea0c4c245861503a20e84116867d0612227c0a4811b020e0fa40dc8396845b139c33e8881045a227a208c67d11fd10262fd8d80880f19ec0154405861618ec48e440389c218221e9c4bf11a90dee27b837a878b1304408437b8066027c3b3402b917a0fa4015414982fe209a015c3d3078a16f4015884d062213dc14780b3039e02fc05c8149006200ec3bb402b878a0f4c015828f16e202fc05d837b183100ae42e87f50b561b5c01543d389ce12f4286874919da0c240e3811506b60f141e9840308ae036c2fe840511da0d2427a8de118322fb433485d4880b03141a484c702e9036e22b88ed069213d406d440389ce12f4286874b19de0f1420184bd0fc61012201c3d309ce12f428688ed071a17042014405912e012c3ed44038e9a100634e82d087a719741e5438f86260aec1c7865108450d8e5ae836318390f161f483c5079712f415088ec86f72ce4190837a878b13d433f83130916189430484a30c3615e40ee82f90c7a0e6c70a852b0b42264c30783c385ce09841a143b5817e0a3a1d3c67712590e0e01d838285370a6c2fe40bd861e02f200cc43100310d3622d83a685af07642b841f383aa0d320e0c463009506e623183d682eb23ac0f1881882070bf4302843881e30bc438a403989ee03c401c80a10136083c0a481cc807313dc078808f02ea05241078038811f0bec08181b8807333cc16b808f0a8900d60f98039006a07020decb3903790d2e187834a803713d40e8801a83f7118c0fd429b9b923a0414d845086f312f41bc41bd8a861c740de42a98b860aa21b5c5c306d50ea669188f2874b19ec3f443a38cfa22da1d0c67d0fcd0e7e476867911d50e7623188c6847b0c3c11e439b8b96064c5ab43999a4e10e426c8b6e872f19f447a438f8c5a1282065cdc90bfa0504065438d89ea17e20dec5430c4e06f21c1c7850b9a0f4a014c4bf0982209a013c027005208341098c3e86ff000c1bf8213040a32721bfccad04123252014c02919150dee5fc8ae304162fb20d5c1ab1a890cfe179833e86f30fa4150433f8f260cfc3cc41df89b2077a1b8c0d708e505f63bd817d08e50dbe25d881e86cb220c1b288f682ab04ec27b81551b6d0d964848828866f0cdc1d942e386ca0dbc1b082e286df302c1bd8ae086cb3004602836f15bd))) (q (ReplayFast.packedGroup 6 0x10e0bb838a8077034c00c867f0452034c00c802b076a038406980190cfe1c0c4ae8043006200ac27d8151007603c406d845f021e12145e640db81b620fa078c95d11161ffc44488350152037c16b874b058a2402069c0d303b203840218019006200ac18980f1108613e46fe805f001e188c25a8515028503c607880d280ab015410c40d3820603840218019006200ac27d81070ece0e7424288cd01521d2c677810b023e2ebc0a8800f0c46094407d820f01a6050a085c057111d040e00c80310056233408182510156106405487490de200c402180871119040e20c802b0062010c466845f037103860858019020605cc27c80e08207042c00c8051008600ac018803b119a138c22f884302a60444081415390c60adc3fc411181ba2042085c043003200ac085831909f204446fe805f001e188c0a980fb01a600640158143863206a431f82f70eee0b9c10c8297082104460788110821f047c08e88348207267c44640438032040c087808f021e0064081802b006205cc02188cd11aa0674436408f9bfa080c12881430a6a023c107410f806206ac08782bb00320d0c01888430206043c0e08103020e1d9c1c741c1806200ac27d88cf020e0e7424285ad0b7a306a051c0910b5a015c3b280a2825f1854155410f8032040c028810b806200ac46683d3071e210a081c10301e3076c0784103803204bc0e0810b0c7e0bf4214867f09520aec07385a10c5610bc30081030aa60b3a085c03100562044260810a81c30064018802b09f619fc0ee839d090a043c5d281cb0ff2038440641cb81ba037c43541c1825e070421b8018838300c440884c1006200ac46680a90e961b441c7826e83031d2c0b5ccef0e0104be20c803100562334054874b0222204413f8180822310640158031021705ac46640f18062204200cc0190381014e22f84e5060e18640fd848f02150066149803100560b3407888cd003205d4188845f05f21394018867b052a1e5434d8053091e12ec088843d0c322232088c115023e072c0f8888880a700c414a87990df6344c04d84e108be139401584fb04b2041c3058485006e02d4635805900ce141c1f283af00a50066015803101e2006446640f1859a0a4c01880f1022205d2078c67b025e117c166802b09f60d3410180f0869b00c41e2829085b3181c25b411189c2344c0218203013604440c7808b0c160d62166c12f006206ac01884530f321b842108842852b053c4434293806222fc22983630f250a4620380a884d300c4421425990da180c44641fb829e047c20441c18062235a0cec34d118d006600c888c83030bd446a819d111905d60ed881082d70964054412f805600c446640db8382230a058c389103900c606d81a9006219d4188812f0c7a0be40b5897d1072094c5a28d130a9e02e42dd81cb0b3a0b9c14880b082d704bc06d802b076a00c40b581db024505ae015803102ea12f416f812309c60602097c0db006200ac0b58675073e0bdc18881a9037e039c128874f0af20234097416b806205ac0ed81a682d700c425e802b07d219f40fd84e308be14243a586d102d507ee0bf882483030e24368874b19ca142206dc18101b607ec018867504530c4c2ff805083f700c411481d90659036e06d802b03f61fd41f484bd1092138c22f835f0a1107ee25e83f508be04741f481fa845300ac018818b065a339408e845f097a07ee18483d6834f19f4413418b8cfa23e20c0c0310302076409f418187d200ac01882df02ea216c25e85090e9233b4018813f061204620bbc0dd030105d622f82de820b07dc5e340438406010c05981770316041416680a10a6a051c1ff40f383ce07dc5ea40a989c6159a04fc1930b9215f42504031806202a414a802b076a0fd40fd85bd09f613e404f848504a20fa422f85af017e334a054c03103b20a540158313079a117c0ba80db0152138c1f480f282eb00ac14a83cd08be138c0ba805100560f341f4845f09c60764079417583b2076c25e87eb01a30ba41f485af03ce347c28340a98cfe17fa018c0d1052a00ac0ba83b5052a069c22f802b09f609a414a802b09f206a417a83130c7e09446fe805f016600c431189471c66015604684108063094405985bd1bfa13e40d482f50c7e08e415d8429028e02a4719808d017e09d402a852b0b4600c420b8d2a834f13e4189802b04a2017c1da80b3083a145405c877682eb0a54068802b034e05d427d845f0cfe08a20bac45f005613ec0ba82698b7a16bc08384851835069e0688295034e19fc381802b09f60b620d3c4bd0056069c083885908ce139c1e3850a834f09a40c1874b0da233bc1c487e3104903460688295005613ec0d384f902e6027c2de8467090a16bc60d41a7852a014420584bd071e2132028c2f70626069c31f867f10722d14689834300a238540c783e105ce0a4c2f8440b805609a41e3818281a3034414a802b02ea0ed627c831900be37f412881a90c7e0be42548343011a102a068c02b01a2109c25e83b4884f12f422f84e306be142a068c26901a2205a20ec8e503c6205a208c7bf087508a63818228881318643e1429591da139425e83e907ea117c14a44078e921006674845281e303c42428c210d0a344c5a28111013608640c7851506b10fd601588e2879b076442c43cb810a2eba1e3c74b19de1f8c47c43c3829e) (q (ReplayFast.packedGroup 6 0x18c02587d880c7139c285874b0dd60aa440e889905de018a10fc4e70452142c3a4874b19d21b4410f826188a61f7210fc45311be10cc40e41fb80560d241498b2b090505f601588ab02f905160a2880082fb087c01584f500b607ec273826104c61e9400e817d0f89098e232881902fa22ba130c4bf09ce086210fc02b09ea016c47541fb83f6208427383490433142c10bc3630e9507ee41084e7069223743ed881b0a161d4c36c843283d311d40808cf90d0a01ec170405d8b86213a00ac313167611d4080801500b9079645587f483c7130415441dd851a015a0d6c2a9109d057643081e30fed03364638461114d017627a863f030a0ff426b810108ea34dc02e815d04c206b4066418191ee118445c4175898212ec3f84173897e12ec42a414b867e2caa0a4c5ad05e205d20a3c2ef0b5e025c10f41458982139c0c0850a8213001c42640338cfa00ca07dc2db0102035c0a4819e81db035c04640bd897e015c1f58778811f0b041898cff01f21ddc0e0849b049e0304120408d85820bd40e381c9022a02ac0cb826f00ea01ec16e8c350969021e189867f1675018e11c82bb03c9015627c831904a20fbc14e83350762151c364403d842e133a003c00710ed005e33e8880802b0c8406381a0801f19ec44140078352003c31f831909f2005c16b8b6904a237f402f8007016601bc00a807b05ea0b040d08113042e01541738061007a09e44a7872d0aaa1b2201ec4fb03d200f413186c9076212044568ce5068222ba030c0630d0e10ea02ac25109f20c64719808d0a2210ea00bc017001d00e627c83190bd601ac21d40178fb209440598dfd09f20c6431f81a9002e00e407082f500b6015411c82bb017a051c148827501da086410b8e750a56044c6b28d2a80ab0944059831909f2017c6fe862300aa03ec25a87b2807305cc12880b3063213e402f808e802f0944059831909f2017c6fe863f035200ac0a28061013a0bd400b84d70ede0ff4084833b052210b41318213007d005e01584f900b60c6417a814b000e00e46fe8251015606a40438675072e06fc073832308c602340358447002e084c3f04087810e20620dec1db0865021e177808701ab1c0447540878f021e2c378869f07b2021c448409f813e168405e406b89d638f200ec3eb0e41003e00788ed037a045418882d700ca0b0417a83230cea061c06a84fb09ca0c2c34281fb054e198c3ca869b01d2007444d830b0cc61e5c37a858c803b040430384d910a209e44f8806b003a077421641fb8a3e0c2c27285cb0a7619943cb86f504ce07ec65581f7113907ee0d1830b09ca19943cb86f505de0f8c1158285113906f61608c6b016602d405d81fa801f003c0de881884cf099c11541bd915600643ec400f837a0e7c17e863d0cea06a41888323074a0aec00c84dd001d0a4625983bc837b1f6447681db09820c442e5829111c62dc40de85c3052a2252183c01907490bfe22c887c85f713942e185af0ebd0bce1f7844e811f023c28a84f90632017c6fe8623096a094417d8107127a015429042d7862a08e415e80d8855f11841bb429d87de02d4107809d0539052e18c8543071a18b40a582ae859f205c22c8814805b00b42f240d599fe2aec050809b01a908a6260836e829f18640a7873501d1078611486f280ab18fc0d481e100aa0b9a10ac1a90c7e0c640df80e704a208546fe41b7899a18e41748097059e1f8c3c0878b01ca1a7c0db425584620c0c12a415d89ae0572167c5b1012e1ebc3f142cd85ee2492162c64f04390ade175870103ce16b43ba42b59c2a14a468842898122086a124c23103ee0fb40928288848f16b431c82470c721a4c12487bd04390aae648832118950a8e006800902ad085e05f8250842b0234151421381760942106c215041a084c1028ca0841b320c1068c3a842b32bc62582091931084610b82150422084c58f4215960e085465742179896320c10b8af48017002c5f2429781921aa4396428f96721154064411381720942022c4a30956044c02241cf8336065c0408480839b08c449840d580de127424d81cf039a0b5405a820f09960352137c80f032d079617e81e481df08fc07783fe84c302741374179810211f40d0400f967a11042d9826105ce39d410c828f001e31aa0b1c0c5075d05860b0817902c62b5a0b0cb0902c22f2214ac1f717e906460c88250825f18ec67486f101ca04bc33042938c0e1dea145c08107de0322137c12d07be0cec3a042598b6616d4217403585fe1384465803484a702042b1415582aa2daa116c4c301c623f2114c6fd051507ee00a819683e32dbc6b341dd87ee115c21e41cb818a000a0e0c239109503f627c83190e0d03b618b8d6308461944339401581da03f400a41b989c233fc3eb88390d6a094a0d5c79d024a1e7a0cec4d30d06146a0c9c2811346159434084470ba105de17984e9074d05d62e1839082a711a424586b10af2064c31a843f0b3d050e33f8228823f0bcc2ae4111812e1cdc1c4410f85de08b2085c963050e1602081c3b70aea0eba078c4af175d0386018817501a700ac01d86750032036c1da803109f6204426088cd08be210c08e80e102a2034c4368703090a117c4a5884281a7034c44640e1805600c4466801901b60ed44218811098207cc21b886c80870ae402140db8062104c01d40d3856a) (ReplayFast.packedGroup 6 0x23c42f411781e2091400a8431008a0b0408b8457059e117422c80f905b622c208bc245008a021c08b830901e20054271850b129a1d2c08a8cef09f6091400a8431021603e402b881a822f164c4104087848a001c04380f1008a2d243fa408781e201145a480870452091400a8309022e0c3c11c8431059e011416084e30a161d240b7881c822f10c41678229129a049440240f1848a00542188007022e256c08c81af09c603c442e4119848a00542188007022e256c2608045010e06b208bc245002a045c22c88da822f091402284c1002a05343a586d112de035c27d84310612253408a810b8582073a084c1a1032e115c4094105857a070207dc3e905a503c6410821881db09ec152827881bf077c08088510c0e065c13c82a313e102a63d981ef128901161228044813f19f444f409b82060edc2c585490a8e0f52042c96302160a1c141827680fb13941d4406185de13040d9405380ce018200cc015000e011400c807d074a006402981d70f52014c184801900fa1fa445582fb0f9d01f6189805303ae006403e8675074217fc3d4407d8032014c0eb807d0f52138c21888ab020e119c3f380330f9d01f6189843109f619fc05484370bfe1214233815103562f32029c7b50033014c0ec801903b60792029c31308be076c0ec843109f6014c33a832d0096191405485ff02a2021424281050fd9014e01d81db03b20792022c7d900a619d417a834b0089012e17a834a808b0054003805300fa0e7c2188151008a0c2408c86dd023a117c0258107062618fc06d86d10612069433a82f509f6206426083d707ca027c04d89b3136a130426b86d105de06cc34880d7045e2efc14882e706720f7c2ce85b88137026c244409f8982047a04dc33109ae36146ca84a702a5012e06d83971156012a03ec007002a10c40a88053008a047433a845f09f603c2022c26900fa0cb4022813e80fb19d4218815100fa0b941898645010a0e5441b407d8cea1c0c21884fb090a054422f83ca80a70054003845f05ea10c40298309023a0e3c24781210c2a01f418782390576026c21283c90f6501f6029843102a20e3c26084bf00fa027c381867f020e0c2408c86e10f320e3c26084531051027e083882680fb0c2408c86e10f320e3c25d84bf023a117c21884fb090a2f3447a867f0c6623da029c05305760c3c04f807d00760bd427d8841057608e426b82d880a7027c41b805310bd027e04f807d10ba02a633f870280fb01f422f8853097606b203ec07d013f12fc10b80a880fb00ec03e885d008b0c4c31f82f509ba19fc0228b3d013e09641f0407d886213ec242815110ba117c33f807d1799026e06b830909c610c41c7811d091e157c09082b10c2a108c4bc8d62804b00940ec81d70f4d00963d881db0fe500564718007002a026c01240b183ae20a204dc0b103ae0efc01582c101362062058c0b1077e00ac160809b0fea025c0ee885c81630efc01582c1068604fc1a2885e804b00541df802b0582009433a809b16760c4c0bf8122804b009400a80df077e00ac160809b09ce0de40c1874b0da202c206fc015004a0efc015831309ea049c06f890501cb0c2427384bd07d2060c1ad874d0d3a0efc2de85af05a2089c5f94025802a001c012813f077e00ac33a8298804b0054003802501ca03b41bc815c81db0efc01582c1062613d4093885d120a16f42d583e91826031c12040e5877e00ac1608343097a0fa4150885e81bf0efc043802a804b00541df80e500550056084802501be0052072c2c10135037e0eb82c101be026c40840df875a02be0eb8818802b009400a867516760c4c056c67b11d9005601282c1021213ec00a80ad03d2005405680af0582026c273880b118222fc0a588ba815f13ec05783fd08ea04043428d3706760b82057c2c1013602ba056c015117a077c160809b04522064056845711da170c59585950f260454368821f033502b618484e7015a142a00ac8bd0582026c1a18015015f208440c88db05820c2427380ad0a160abc22b88af01f623aa056c74b0da21d2467682ef036a06cc04880ec8137061407c8abb0136028429a813500ea065a031c6710b4e16a42934025821200940eb81d9005622ac3d44025804a0422025c67d104e227c2e386dd0da206f2012c04b0cea00ac4558063074a0094056867b0331009633a8025015b1c0c1cf40258cea0c2427381a505ea0e7c09184dd167a110426082ef0b4a17cc0a280df0866009436786d319da1ccc0e481c71b02026420780ad015e045c194849707f603943458236828b0dac46f402585de0c240d280df08661b3c36a86d319da1bb439981c9038e360404c840f015a02bc08b849707f6039434782370e2e1a2c1c380250445018e33a802b1156139c18984f500b6074457783a107360eec2cc80630dba33b43688749103210cc0a2839708ca0bcc1d14145898210cc284839707ca359408fc0910369018e2738d811129012e01588ab02fa018c25f804b08ae0d241fe84d704c61e94130811f0f25012e25f84e70a161d243a58ce902da0514025826082db0bd41878239057605bc0b6881c80c700ac455806311d6115c01581fb069220643c983fd0c0e13043688e29043f035c4b7406380c623bc0f1881a80c700ac273821f052621442d280630982201c40e83eb079d018e10f870310a2)))) (q (q (ReplayFast.packedGroup 6 0x1bc2d783e9005901be158806985d2223440888c70462075c0f3893080831ff4020886c80cb00540328b4501ae344c048801f115601bc05388ab00d221b2032c029002a023440c4029803e00e401488ab168a344c06b809100de01cc4214029803e00e401484f500b6210c0a387f4805300e400f802902ea0afc0a0825310be148c41d4029802a00e441882e910be1fd441b84e5034616da010c5f503ce323200fc0210052007c27384bd01a10086010801f00720194271885880cb00cc42e40298042007c01c8015005201462738033110100a641784e3006620ca010c0150072007c014805110b60efc0328d13002a00d4010406580a216bc1f483cf110500a600a801f097a00a4043801f00ca0be400a807706260d0c33f82bf0dbe191404c407790520c3417d406583ae03ea014c01f00720054418885909c612f43fa808f10a5007e03280a50052005403b88ab118e139c45588d519ca007a014c0a500ca22ac01c8015105620f4422883f0052035c0518776814b019405280a7802a00d468988ab004303140f38020814b005403bc8ab10d9019603288210072005403b84e7013a028403d88188143139c410882711ea075c5b28596813b139c44087fd00f7015c0eb869880ef20c442988590fea2174071802880cb0be400a822900f6021c03b8313068619fc15f86df0c8a02640eb80648133046c402407785d2139c0d28229011a20444148077061a0afc18781e704fa145c2e180ab115e04bc14586e905110236273822903ae142c3a586d103c60d9203bc81f00ee208a043c4e710fe1ff40eb850b03c61d244418ced06860fb415f886480f708a401c8015108620c442988590fea137403d885f06260d0c33f81d3057e0e1403ec83703ce19140fb8c3e80f70fe427180870c65017e17481e700bd01a643e806910d101ce4298069107501be5a28d1300e601d43eb803708f20ccc1a78137076501a625e83e7064e1184034874b0a0e124c248816880d31b9c398849480cb079c5f4405f8566095a02ac01510ed014e01c80151061011e01c87f4807f00fc39782e28073011c01c805511c500e60328531112a019402380a700be03f40038191007220640d1830300a606dc45e40539a5e22dc22e8146807337f412880b300de01ec02a80530a6211f401c833680bf011c032831909f2017c12880b31bfa01bc03d833b01fe04c404e803f002a00f2032c065008e01a444a4065808e015403288e280d32db41018139057e02cc077812b00d101565b580b5016603fc09d8475019e0152032c8ed04fe10c428f85cb00ca18642e181f7195501561fe8154808f01540238dfd0262094410780f7063213e402f85350eed01564768047014a0d1445e404791b60154003832b008e206404688cd0322221447c405591b6011c4ae881900aa01f41a281871199023e1f485070e961b44261407d830e239a02ac18700fa001c02a8ce50c76038c1fc84590346141c3a4874b09321b4439882ad081a0f0445e4055800e11640c3807d00aa1d2c28383e91181015636884c311ad011e11481871032011c04788d9011e37f412880b300de01ec0c380530262026422e805511610266271808f1bfa0944059806f00f6061c02981310132015405e88a88133064446e408f9bfa0944059806f00f6061c02981310a62064400380e3011a023c02a8078811f0c4427c805f013a094431f80070352005447285f506fa13143c384910e66007c04c83e5064a04b41658e75056a090c18f81be811b001c0c8845901c60fe426288ea808f2064023808d11be061c03e808f16da02ac13e408f91be061c03e80a0811b001c0c3831101c602a43aa8b6d057e04e424d808f011a115c0cf80d900f608fc107408d861601f404683f90a7619943c98cef06fa2392047c187011d02a6071808f00fa068c1d5879319de0df44728611112d023e047845911cd023e47784c507f2239a023c18700fa001c27d84dd008e023c47b80a187561e5c37a858d1121023e03e82eb0346023c22c89570b6e2272047c07d034623b4185808f0a7619943c984051125023e1fc808d8756021e07187930f321b4439886970df60ab420683b90a0e024419283e507b5011e26e818706221d545b682bf0272129c05f80bb017203640cf83db047e120419a82068053116429f4019848a006200ac245000e2134122801905ea011c0e1824509f60b0400a84310052041c07c877703821f3408580ed01420304062823b02ae02a44b680670f8e0ec42404029815e00a203bc82900ee2012023c047048a0d0c160801880ef04940a74047848a00640e182c1008e181c4288077011d011e0148b4903ae207c02280291692021c22987950f2e1a6c37a830903ae139c2e18047038a08ac07481f50c2a18642508804810f00a45a480b0808b091400a402981be00a40438245002a001c42e80450202138c1608179003a20ea014c0df048a0c24022808702020054218800704ca0bd4160808d08ae00a4084819b00ea03d44ba880e811b0114043826501be00a4122804505820bd404380df0612040400a84e30a1625343a48115024a33b4084826f0472093c06080e5011a221a06fc245008a021c03b88510c0e001c160808f8bee059406f4087848a001c00a84e301e2021c08b87f502e610c44ad850b0e9233a402281050786) (q (ReplayFast.packedGroup 6 0x7f42d28398808f19ec450403180860be433a82450dbe0c6c01a803d057e008c0c382b10c12191457784d909ba1704023804903ce00c4034404981e6201201ecb47037100d628282bf0086008c0c38245007a04fc0eb81e7006a048a01ec04305f219d412286df06360afc01181870562100c3228aef0b8200f4023c7f5106e068c3b940238cea0be4122800305be0c4c0a180fd0c8a1b7c011802d03ae03cc001889c80870afc158803f013d0106001818a807f08c41cf83130cea03f4174832d034a00fc0208aef09ea170424582ed0c2a0782020c00311f100f60eb8048805b000c41140238006216200ec2e903ce0ae412d4003815a000c00c88770046000c00e8431076a2064260884d03ae00b422f811d008500b600187d8803b0c4c00180190046138c33a83a1034e005c22f802106aa13041f281f3065a13e407381bf042a00f4089821300d60c7414b4003815a19f433a80030e460be447540038cea0c4c59d867d0046191407e80030ffa21944188881024a075c0fb82f906862eac0c4818d0dbe163c5f780410b22007417f4003804619d407e804705f20c4c59d86df06860ac43228003009a00b444a404d81e620da001c0230a0a01240d182eb03ae20dc0f381f70006278c12a80c50e8d01263fa880503ee08c417481e713c6092a023c1a7065a075c196802d013d00fe0f38639060608c415986930c8e0b22016c2b306120922011c0231156050c1838023168e19d40dc4023915600fc33e8023005a1f42011c023074100fe1cf88ab0cea0bdc1898723167616f404f82cd0c8a07dc33e88d51102079c2d78c3a806b344c01a81ca807700a401cc0150fb100de33b8148806719ec154403185de0442017c15901a500b60ac80da8053056401d4023877e00c2010c15901c1007e320804880370dc44bf40158052006c00a801f0042008c0eb84e719ca1304286874b0da20e2439088d48047006c00a80210052007c0168ce503ae1304273850d0e961b441c482a111ad0086040847d07de0cc404d401f805e006a00ec2f9004500562c88033003e005400e8867116e015c3c486ed03ce097200ec02903ae1304273801b002a0fac00e850d0e961b440da80610122035c4408021040207ac0f683dd044a00fc004852906ad00ce00f801b04ca00cc2d680570f12202434e83eb065d00ce00d8265104d007e014801b002a0be426c88e1005e21dc2c881e7115e075c00f402f84ca2062016c31305f2136433f80230e46074c3048d27018638546a78d14805300a4029801b04ca00e442e82b70fe900a602980290626006c01c801505f2136433f872311c201f2011c08108fa008a014c01b00a60ba4132803910be1fd427281a308a6170c1f1830b04fa1e4c3cb8233046a1bac37a822b009a079c10d821d03f20254049806280470b1c19883ef0206162c1db402183ce007e2c38be08037006c00a80211156007c22b8029005a16fc017802310f900be00a82bf056222ac2de845708b200bc01985ad0bea0c846714033859a22ac2de88d50b5e011a017c5bd002a14f443f8865053607dc1bd4021803e115c0148081003622ac00a802d004200bc16680330047231c01188f4806716f422b853d05fe00cc43d4021803622ac00a801f08ae00a401685bd0b7e020401c8459005e0b3401b82e900a2032c02a81a5061200842d685f5048e32d2010c02111a90156032885c80a30ba42df895b11f206941368309048e248201bc5bd0a7a21fc019c0cb132d00be00f8457005202040cf801b05ee005401684fb0d0a1c8c16686c3005d00b645581b906422d140758d130a6a00dc040819f00ce058a014c01b1156007c00a80cd0b5e00a42de803310fa00b415882cd008f079c155402d803e005401c801b115603342d780290b7a00cc016807908ae011c166859101960832023c0cd07d216bc0c0806d079d00ce23088ae8053007c00d88ab002a00d45a28d13037203ac29a859100ea0c84014402d88ba22c2014c457033e04cc361872c804316bc4cb401b91b600a40108055003e12ec230801b115e00b40eb891311d500b64138033057e00b2019c253028200b200dc01f08c200a40108055115e006c02383430066094a023c1d705d20ac415f889503ce0732019c5970d9e33b40eb8115028200cc2768582803701540108029003e118445782f9002a011c41489810cfe1b7c00d8098808f139c0d28047057e06ec402404785d2094c0a083e304622012019c4e703ae18842cb40298052015401c806f10b900a601c8853008e068c0108055003e00e400a8461107600cc1a1885f09ca00a2019c46110760ba415882bf106e079c1188931045a140442183ef099e000a014c2e904a605041f18231106d008600f88db08b2238a00fc05f005200542df8039003e22ac2de82cd00a2019427385ad00660084463406583ce214c2d685f51919014600a803910620144436401f802a00e400f802900be019425f806f09ce01ec25f802d017a0afc0a08253101101be17884bf03ce214c2d685f50589019625f809d1061017e00a801f0052220402f8015059a22ac2de88d50b5e0fa40f38c91000631f419080c708f21644108405f807200a400a888101422172016c2e90c26201402f8d0f0c9500a600f80150052139c032814309ea0d0c4c0860900b610d425c85c10082) (ReplayFast.packedGroup 5 0x432017c059005d00e6457858906a20212007c47b1bb2107c4578c71001d004e02e811d0a7500460098011016d00d60018683011100ce03888ae80530ec401488ae806313c434084d0801f003c0188ba106ba2e72018c36706e62e62017c3c9010500ae01587e0805b2e540d88b4a805300a41a0826b070100ae0b8817b15a22b4c1048ace80530d04014837506ba2c62014cb1306d232f2012c49f0e1d00862e188ec803b170c44c40158042007400a819311d6008e476861f103100860118681088a14ac4d185651cde35f4140802100960a7c05d878303da1cb2011c01d002a008c2bd88e311d623b440c81771179008e00e80150cea238c47588ed103218cc0b58792804335f43ad8564803b0a0427980bf0339006e17789ed04410066299808b0479005e0b08bfc802b1354001400f97362e8c1b08b9e8007000c4744007979e2ddc0e28c228007000c003802103b600e2003c00f005600540038017005a206200ac01b0006005400c8831002e00a4012830b00360074001805d0b8a008c3c9402d8726100436740298006005400d87b4804b009400dc0210056000c00a80190052006c0178876803700b400184c1002a006401d87d508a61ee415083eb0f261f14368801a805b1304001838f007100a6001801500321304016802f005221ca017c00307261b3c6748b2a805b114c3dc87d30e72165a015c01d11d900a62318032804b007442f40238da20e4c40c401d800600740118007002a00ec0a1801900b613d43dc8875105a000c1c784c10ff5008e00e814310320074001800f005215a402d84f511c500760078159003221dc00e80218006003c01488ab1031007600783930db21e3400180d4802f000c455803a801f00e4001c003008a0074007801d0006009402280170f76008c0a1813d00410096189801d0cea2cec00b82f90c6e050c39187fd000e1914011860909ba21b441881d7003a005c17c86750dbe163c06383e90961008e00e800310fd00760158023060e0e9445582b90246007426081db068e011a011c02500460d0a015c02505f2008c12286750e4600f438f83430646011c09f8123060206940eb82eb0dbe0122012c0410062027c01283a1005622ac0d384c103b60d1a012c031013e0acc01f4023848a0ac401182c3003b00c417c8675003a0c1c1d288ab09ba048c22082eb072603740f385f30e7d007601880030cea07440a183b5004a00b401a802f0726037426e86d303a61bdc2f9801c806b000c3f240318cea0e7c0e88040804700d433a8043007a0afc011818705f2091436f8031027e048c0d282eb008e0c14024c23103ce272412280f30d26))) (q (q (ReplayFast.packedGroup 4 0x331c1f88c3c800f007c0018009000d007e00186590b961a0c12f804f09a6031c06080bb02ca1f2c28e802500023764694812901861f646cf803d0015002632c8020800f000c34186590b96013c26980070f961474004801d88fe1f62004c59100fe2c8466a8537067a331c6678df906a5001e00186590b9600541f980c5017e164403f87290012001c3fa401782c2005c57381671761002e1bf80270bb2178465882051945002600186590b961a0c12f804f05f200540048323061e00442c8807f00160fc406181fd0e5a19b41388939005a07dc105801d1641002e064828f001627c4396401185f2000c341800906460c3c16a872904be013c00a83f3006a0324147847f08f6002c00889f104e607c4396400980061a0c002825f009e153c17c84d30c7a0c6c00483f3006a032423d8e75001b010400f860e8013000c027838506361a0c002825f0a9e0be4269863d0b2200a41f880c30b7614cc2ce859b00820b9c30b8471008a00e43c28383001a002412181ff167e163c01587d8808b144c20a40298b220c6c001825f009e153c34182f909a618f43e5851d019239d42ad8041003e106c01440438086056c0098c2280872f445e785d91795010618d8d90807f0bbc59b403d8006065419085d280770db44574015802a000a008c00b0022) (ReplayFast.packedGroup 3 0xcc5908ad515ca017400981c50f9602fc56640018032001c0018683000a097c027854f0cb2172c17c84d30c7a005406380c1017605943e5851d004a00046ec8d290252030c2dd8d9f0b3a002c020861708f6003c03f80428033001c0ac80030d06013c26980150032031c06087cb0a3a00940a8802f1bb2012c23d8d290c2d0066003815900061a0c002825f009e153c32c85cb05f218f400a8009004e0fcc23b8035002211ec0a8818f061e006436240098012000a003c0030cb2172c00f8007003a0084013401d8006007401a4027809e164403f8b21004e057c66c84ef007639ac66740279cf6333c19e86bb19aa)) (q (ReplayFast.packedGroup 2 0xc35e80010b5a005442688190612069426482f10c72025c087876100361acc0ea824d0fb22d0443b40059156000c0188023000323ac001863d09a60be432c804f04be1a0c2e5854f000a001c00c8001001600d4008847b031e002400b831b0019002e0008019000e000c32c85cb0d06134c00a859100fe) (ReplayFast.packedGroup 1 0x400288bc800300042d682f1002a000c00383d10f121bb4110803f01221ca40048d7d0b82178c18487f4801313243fa80371051001e000867711da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23891 : (runProg 6 (evenMask 217) (s23891,get4 s23891 0) p23891).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h39 h60 h72 h80 h84 h88 h96 h103 h120 h124
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u96 (R u88 (R u72 Z1235 72) 88) 96)
  have u86 := (R u96 (R u88 (R u72 Z1241 72) 88) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4637 u39 39) u60 60) u103 103) u124 124)
  have u81 := (R (R (R (R Z4638 u39 39) u60 60) u103 103) u124 124)
  have u33 := (R (R (R (R Z4639 u39 39) u60 60) u103 103) u124 124)
  have u97 := (R (R (R (R Z4640 u39 39) u60 60) u103 103) u124 124)
  have u20 := (R (R (R (R (R Z5394 u39 39) u60 60) u84 84) u103 103) u124 124)
  have u22 := (R (R (R (R (R Z5485 u39 39) u60 60) u86 86) u103 103) u124 124)
  have u23 := (R (R (R (R (R Z5563 u39 39) u60 60) u87 87) u103 103) u124 124)
  have u56 := (R (R (R (R (R Z5832 u39 39) u60 60) u103 103) u120 120) u124 124)
  have u21 := (R u29 (R u23 (R u22 Z1044 22) 23) 29)
  have good : Claims4 f s23891 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5130 u39 39) u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z986 u81 81) u84 84),Z6408,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u109 Z2122 109),(R Z7444 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2979⟩,⟨⟨(R u72 Z185 72),(R (R Z5650 u60 60) u124 124),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1368,Z6610,Z1368,Z1368⟩,⟨(R Z2289 u124 124),Z7550,(R Z2289 u124 124),(R Z2289 u124 124)⟩,(R u96 Z3300 96)⟩,⟨⟨Z501,Z5954,Z501,Z501⟩,⟨Z1553,Z6814,Z1553,Z1553⟩,Z2453,Z3591⟩,⟨⟨Z588,Z6178,Z588,Z588⟩,⟨Z1837,Z7202,Z1837,Z1837⟩,(R u113 Z2616 113),Z3873⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5176,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u22 (R Z1119 u21 21) 22) u24 24),Z6440,(R (R u22 (R Z1119 u21 21) 22) u24 24),(R (R u22 (R Z1119 u21 21) 22) u24 24)⟩,⟨Z2179,(R Z7473 u80 80),Z2179,Z2179⟩,(R Z3024 u60 60)⟩,⟨⟨(R u72 Z284 72),(R (R Z5706 u60 60) u124 124),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1400,Z6658,Z1400,Z1400⟩,⟨(R u109 Z2316 109),Z7618,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3351⟩,⟨⟨Z524,Z5994,Z524,Z524⟩,⟨(R u96 (R u88 Z1650 88) 96),Z6870,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,(R u49 Z2490 49),Z3649⟩,⟨⟨(R Z617 u80 80),Z6224,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1859,Z7259,Z1859,Z1859⟩,(R u113 Z2720 113),Z4911⟩⟩,⟨⟨⟨Z88,Z5280,Z88,Z88⟩,⟨(R u93 Z1293 93),Z6524,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2222,Z7512,Z2222,Z2222⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R Z5795 u39 39) u103 103),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u96 Z1451 96),Z6692,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u45 Z2333 45),Z7742,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3417⟩,⟨⟨Z548,Z6026,Z548,Z548⟩,⟨(R Z1761 u97 97),Z6953,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u49 Z2530 49),Z3732⟩,⟨⟨Z722,Z6282,Z722,Z722⟩,⟨Z1931,Z7314,Z1931,Z1931⟩,Z2787,(R (R Z4999 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5312,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1337,Z6562,Z1337,Z1337⟩,⟨Z2253,Z7531,Z2253,Z2253⟩,Z3233⟩,⟨⟨Z475,(R (R Z5823 u39 39) u103 103),Z475,Z475⟩,⟨(R u93 Z1495 93),(R Z6784 u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2365 109),Z7846,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3465⟩,⟨⟨Z570,Z6102,Z570,Z570⟩,⟨Z1821,Z7082,Z1821,Z1821⟩,(R u49 Z2578 49),Z3827⟩,⟨⟨(R (R Z802 u8 8) u32 32),Z6350,(R (R Z802 u8 8) u32 32),(R (R Z802 u8 8) u32 32)⟩,⟨Z1975,(R Z7405 u80 80),Z1975,Z1975⟩,(R u56 Z2857 56),(R (R Z5039 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5154 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z993 20),Z6416,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z2152,(R Z7451 u80 80),Z2152,Z2152⟩,(R Z2993 u124 124)⟩,⟨⟨(R u65 Z221 65),Z5673,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1381,Z6624,Z1381,Z1381⟩,⟨(R Z2293 u124 124),Z7555,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3318⟩,⟨⟨Z505,Z5962,Z505,Z505⟩,⟨(R u29 (R u23 Z1567 23) 29),Z6835,(R u29 (R u23 Z1567 23) 29),(R u29 (R u23 Z1567 23) 29)⟩,Z2457,Z3613⟩,⟨⟨Z599,Z6194,Z599,Z599⟩,⟨Z1847,Z7208,Z1847,Z1847⟩,(R (R Z2675 u120 120) u124 124),Z3877⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5191 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u23 (R Z1169 u21 21) 23) u24 24),Z6494,(R (R u23 (R Z1169 u21 21) 23) u24 24),(R (R u23 (R Z1169 u21 21) 23) u24 24)⟩,⟨Z2185,(R Z7484 u80 80),Z2185,Z2185⟩,Z3042⟩,⟨⟨(R Z298 u86 86),(R (R Z5761 u39 39) u103 103),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1407,Z6666,Z1407,Z1407⟩,⟨(R u109 Z2320 109),Z7626,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3359⟩,⟨⟨Z534,Z6002,Z534,Z534⟩,⟨Z1727,Z6918,Z1727,Z1727⟩,(R u113 Z2506 113),Z3677⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6238,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1863,(R Z7293 u80 80),Z1863,Z1863⟩,(R u56 (R u22 Z2747 22) 56),(R (R Z4918 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5286 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1311,Z6536,Z1311,Z1311⟩,⟨Z2235,Z7516,Z2235,Z2235⟩,Z3180⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z5800,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u29 (R Z1483 u21 21) 29),Z6708,(R u29 (R Z1483 u21 21) 29),(R u29 (R Z1483 u21 21) 29)⟩,⟨(R u45 Z2337 45),Z7761,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3430⟩,⟨⟨Z556,Z6046,Z556,Z556⟩,⟨(R (R Z1787 u33 33) u39 39),Z6958,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R u113 Z2550 113),Z3758⟩,⟨⟨Z748,(R Z6295 u80 80),Z748,Z748⟩,⟨Z1943,Z7349,Z1943,Z1943⟩,(R (R (R Z2836 u87 87) u103 103) u120 120),Z5016⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5614 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1345,Z6574,Z1345,Z1345⟩,⟨Z2264,Z7535,Z2264,Z2264⟩,Z3242⟩,⟨⟨Z485,(R (R (R (R Z5829 u39 39) u60 60) u103 103) u124 124),Z485,Z485⟩,⟨(R u29 (R u22 Z1505 22) 29),(R Z6791 u80 80),(R u29 (R u22 Z1505 22) 29),(R u29 (R u22 Z1505 22) 29)⟩,(R u45 Z2394 45),Z3527⟩,⟨⟨Z574,Z6130,Z574,Z574⟩,⟨Z1825,Z7087,Z1825,Z1825⟩,(R u49 Z2588 49),Z3843⟩,⟨⟨Z929,Z6366,Z929,Z929⟩,⟨(R u56 Z2044 56),(R Z7410 u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u49 Z2895 49),(R (R Z5055 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5162 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1003 20),Z6424,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z2160,(R Z7462 u80 80),Z2160,Z2160⟩,Z2997⟩,⟨⟨Z247,(R (R Z5680 u39 39) u103 103),Z247,Z247⟩,⟨Z1389,Z6636,Z1389,Z1389⟩,⟨(R u45 Z2302 45),Z7560,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3323⟩,⟨⟨Z509,(R Z5970 u80 80),Z509,Z509⟩,⟨(R u96 (R u93 Z1582 93) 96),Z6841,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,Z2461,Z3635⟩,⟨⟨Z606,Z6204,Z606,Z606⟩,⟨Z1851,Z7213,Z1851,Z1851⟩,(R (R (R Z2679 u84 84) u120 120) u124 124),Z3881⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5244 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1255 29),Z6506,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2189,Z7491,Z2189,Z2189⟩,(R Z3047 u124 124)⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z5771 u60 60) u124 124),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1413,Z6674,Z1413,Z1413⟩,⟨(R u109 Z2324 109),Z7719,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3376⟩,⟨⟨Z539,Z6010,Z539,Z539⟩,⟨Z1749,(R Z6941 u80 80),Z1749,Z1749⟩,(R u113 Z2512 113),Z3708⟩,⟨⟨Z682,Z6258,Z682,Z682⟩,⟨Z1867,(R Z7303 u80 80),Z1867,Z1867⟩,(R u22 Z2754 22),Z4931⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5292,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1323,Z6544,Z1323,Z1323⟩,⟨Z2239,Z7521,Z2239,Z2239⟩,Z3195⟩,⟨⟨(R u65 Z440 65),(R (R Z5808 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1487 93),Z6751,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2357 109),Z7789,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3452⟩,⟨⟨Z561,Z6072,Z561,Z561⟩,⟨(R (R Z1812 u97 97) u103 103),Z7009,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u113 Z2554 113),Z3763⟩,⟨⟨(R Z774 u80 80),(R Z6326 u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1962,Z7387,Z1962,Z1962⟩,(R u56 Z2842 56),Z5027⟩⟩,⟨⟨⟨(R u20 Z161 20),Z5624,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1353,Z6582,Z1353,Z1353⟩,⟨Z2269,Z7541,Z2269,Z2269⟩,Z3261⟩,⟨⟨Z491,(R (R Z5840 u60 60) u124 124),Z491,Z491⟩,⟨(R u29 (R u22 Z1509 22) 29),Z6799,(R u29 (R u22 Z1509 22) 29),(R u29 (R u22 Z1509 22) 29)⟩,(R u109 Z2411 109),Z3536⟩,⟨⟨Z578,Z6140,Z578,Z578⟩,⟨Z1829,Z7091,Z1829,Z1829⟩,(R u113 Z2602 113),Z3852⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z6372,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R u72 Z2071 72),(R Z7417 u80 80),(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R u113 Z2934 113),Z5066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z5169 u39 39) u60 60) u103 103) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1091 u81 81) u86 86) u87 87),Z6432,(R (R (R Z1091 u81 81) u86 86) u87 87),(R (R (R Z1091 u81 81) u86 86) u87 87)⟩,⟨Z2174,(R Z7467 u80 80),Z2174,Z2174⟩,Z3018⟩,⟨⟨(R Z269 u8 8),(R (R Z5686 u39 39) u103 103),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1393,Z6648,Z1393,Z1393⟩,⟨(R u45 Z2312 45),Z7583,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3331⟩,⟨⟨Z516,Z5986,Z516,Z516⟩,⟨(R u93 Z1595 93),Z6850,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R Z2484 u80 80),Z3642⟩,⟨⟨(R Z613 u80 80),Z6212,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1855,Z7248,Z1855,Z1855⟩,(R u113 Z2708 113),Z3885⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5269 u39 39) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1281 93),Z6514,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2206,Z7495,Z2206,Z2206⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R Z5787 u60 60) u124 124),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u20 Z1427 20),Z6682,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2329,Z7733,Z2329,Z2329⟩,Z3385⟩,⟨⟨Z544,Z6018,Z544,Z544⟩,⟨Z1755,Z6949,Z1755,Z1755⟩,(R u49 Z2524 49),Z3725⟩,⟨⟨(R Z718 u80 80),Z6272,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1871,Z7310,Z1871,Z1871⟩,(R (R Z2782 u86 86) u120 120),(R (R Z4983 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5300 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1330,Z6552,Z1330,Z1330⟩,⟨Z2243,Z7525,Z2243,Z2243⟩,Z3208⟩,⟨⟨Z463,(R (R Z5817 u39 39) u103 103),Z463,Z463⟩,⟨(R u93 Z1491 93),(R Z6779 u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2361 109),Z7819,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3458⟩,⟨⟨Z565,Z6084,Z565,Z565⟩,⟨(R (R Z1817 u97 97) u103 103),Z7054,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u113 Z2558 113),Z3773⟩,⟨⟨Z784,(R Z6338 u80 80),Z784,Z784⟩,⟨Z1971,(R Z7401 u80 80),Z1971,Z1971⟩,(R u56 Z2848 56),(R (R (R (R Z5033 u39 39) u60 60) u103 103) u124 124)⟩⟩,⟨⟨⟨Z176,(R (R Z5631 u39 39) u103 103),Z176,Z176⟩,⟨Z1357,Z6596,Z1357,Z1357⟩,⟨Z2277,Z7545,Z2277,Z2277⟩,Z3267⟩,⟨⟨Z497,(R (R Z5860 u60 60) u124 124),Z497,Z497⟩,⟨(R u96 (R u93 Z1530 93) 96),Z6807,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,(R u109 Z2424 109),Z3561⟩,⟨⟨Z582,Z6150,Z582,Z582⟩,⟨Z1833,Z7165,Z1833,Z1833⟩,(R u113 Z2612 113),Z3857⟩,⟨⟨(R u23 (R u20 Z943 20) 23),Z6386,(R u23 (R u20 Z943 20) 23),(R u23 (R u20 Z943 20) 23)⟩,⟨(R u45 Z2084 45),(R Z7436 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2968 u60 60),Z5118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5132,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z988 u81 81) u87 87),Z6410,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z2136,(R Z7445 u80 80),Z2136,Z2136⟩,Z2989⟩,⟨⟨(R Z191 u84 84),(R (R Z5651 u60 60) u124 124),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1370,Z6612,Z1370,Z1370⟩,⟨Z2290,Z7552,Z2290,Z2290⟩,(R u96 Z3306 96)⟩,⟨⟨Z502,Z5956,Z502,Z502⟩,⟨(R u29 (R u23 Z1564 23) 29),Z6817,(R u29 (R u23 Z1564 23) 29),(R u29 (R u23 Z1564 23) 29)⟩,Z2454,Z3593⟩,⟨⟨Z589,Z6182,Z589,Z589⟩,⟨Z1838,Z7205,Z1838,Z1838⟩,(R u113 Z2617 113),Z3874⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5180 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u22 (R Z1120 u21 21) 22),Z6442,(R u22 (R Z1120 u21 21) 22),(R u22 (R Z1120 u21 21) 22)⟩,⟨Z2182,(R Z7475 u80 80),Z2182,Z2182⟩,Z3025⟩,⟨⟨(R u72 Z286 72),(R (R Z5753 u39 39) u103 103),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1402,Z6660,Z1402,Z1402⟩,⟨(R u109 Z2317 109),Z7619,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3352⟩,⟨⟨Z525,Z5996,Z525,Z525⟩,⟨(R u96 (R Z1655 u80 80) 96),Z6876,(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,(R u49 Z2492 49),Z3651⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6226,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1860,Z7266,Z1860,Z1860⟩,(R u113 Z2726 113),Z4912⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5282 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1304 u81 81),Z6530,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2223,Z7513,Z2223,Z2223⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u72 Z392 72),Z5796,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R (R Z1463 u84 84) u124 124),Z6696,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2334 45),Z7748,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3422⟩,⟨⟨Z550,Z6028,Z550,Z550⟩,⟨(R Z1762 u97 97),Z6955,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u49 Z2531 49),Z3733⟩,⟨⟨Z724,Z6286,Z724,Z724⟩,⟨Z1936,Z7315,Z1936,Z1936⟩,(R u56 (R u23 Z2796 23) 56),Z5001⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5589,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1342,Z6564,Z1342,Z1342⟩,⟨Z2255,Z7532,Z2255,Z2255⟩,Z3234⟩,⟨⟨Z478,(R (R (R (R Z5825 u39 39) u60 60) u103 103) u124 124),Z478,Z478⟩,⟨(R u93 Z1497 93),(R Z6785 u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2383 45),Z7847,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3469⟩,⟨⟨Z571,Z6106,Z571,Z571⟩,⟨Z1822,Z7084,Z1822,Z1822⟩,(R u49 Z2579 49),Z3829⟩,⟨⟨(R (R Z803 u8 8) u32 32),Z6351,(R (R Z803 u8 8) u32 32),(R (R Z803 u8 8) u32 32)⟩,⟨Z1976,(R Z7406 u80 80),Z1976,Z1976⟩,(R u56 (R Z2862 u24 24) 56),Z5042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5157 u39 39) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z997 20),Z6418,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z2156,(R Z7455 u80 80),Z2156,Z2156⟩,(R Z2994 u124 124)⟩,⟨⟨(R u65 Z226 65),Z5674,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1382,Z6630,Z1382,Z1382⟩,⟨(R Z2294 u124 124),Z7556,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3319⟩,⟨⟨Z506,Z5964,Z506,Z506⟩,⟨(R u29 (R u23 Z1568 23) 29),Z6838,(R u29 (R u23 Z1568 23) 29),(R u29 (R u23 Z1568 23) 29)⟩,Z2458,Z3620⟩,⟨⟨Z600,Z6198,Z600,Z600⟩,⟨Z1848,Z7209,Z1848,Z1848⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),Z3878⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5238,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u23 (R Z1170 u21 21) 23) u24 24),Z6498,(R (R u23 (R Z1170 u21 21) 23) u24 24),(R (R u23 (R Z1170 u21 21) 23) u24 24)⟩,⟨Z2186,(R Z7486 u80 80),Z2186,Z2186⟩,Z3043⟩,⟨⟨Z300,(R (R Z5762 u39 39) u103 103),Z300,Z300⟩,⟨Z1408,Z6668,Z1408,Z1408⟩,⟨(R u109 Z2321 109),Z7628,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3372⟩,⟨⟨Z536,Z6004,Z536,Z536⟩,⟨(R Z1734 u33 33),(R Z6932 u80 80),(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u113 Z2507 113),Z3689⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z6242,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1864,(R Z7294 u80 80),Z1864,Z1864⟩,(R u56 Z2748 56),Z4927⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5287 u39 39) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1315,Z6538,Z1315,Z1315⟩,⟨Z2236,Z7517,Z2236,Z2236⟩,Z3181⟩,⟨⟨Z406,Z5802,Z406,Z406⟩,⟨(R u93 Z1484 93),Z6712,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2338 45),Z7770,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3432⟩,⟨⟨Z557,Z6050,Z557,Z557⟩,⟨(R (R Z1788 u33 33) u39 39),Z6965,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u113 Z2551 113),Z3759⟩,⟨⟨(R Z771 u80 80),(R Z6298 u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1946,Z7371,Z1946,Z1946⟩,(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R Z5018 u60 60) u124 124)⟩⟩,⟨⟨⟨Z139,Z5618,Z139,Z139⟩,⟨Z1347,Z6576,Z1347,Z1347⟩,⟨(R Z2266 u60 60),Z7536,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3258⟩,⟨⟨Z486,(R (R (R (R Z5835 u39 39) u60 60) u103 103) u124 124),Z486,Z486⟩,⟨(R u29 Z1506 29),Z6793,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u45 Z2395 45),Z3528⟩,⟨⟨Z575,Z6132,Z575,Z575⟩,⟨Z1826,Z7088,Z1826,Z1826⟩,(R u49 Z2589 49),Z3847⟩,⟨⟨(R (R (R Z930 u81 81) u84 84) u86 86),Z6368,(R (R (R Z930 u81 81) u84 84) u86 86),(R (R (R Z930 u81 81) u84 84) u86 86)⟩,⟨(R u56 Z2047 56),(R Z7412 u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u113 Z2921 113),Z5060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5163,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1004 20),Z6426,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z2162,(R Z7463 u80 80),Z2162,Z2162⟩,(R Z2998 u124 124)⟩,⟨⟨(R u22 Z255 22),(R (R Z5681 u39 39) u103 103),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1390,Z6640,Z1390,Z1390⟩,⟨(R u45 Z2303 45),Z7562,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3325⟩,⟨⟨Z511,Z5974,Z511,Z511⟩,⟨(R u96 (R u93 Z1583 93) 96),Z6842,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,Z2466,Z3637⟩,⟨⟨Z607,Z6206,Z607,Z607⟩,⟨Z1852,Z7214,Z1852,Z1852⟩,(R (R (R Z2680 u84 84) u120 120) u124 124),Z3882⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5245,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1260 29),Z6508,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2197,Z7492,Z2197,Z2197⟩,(R Z3048 u124 124)⟩,⟨⟨(R u72 Z328 72),Z5772,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u20 Z1415 20),Z6676,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2325 109),Z7722,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3380⟩,⟨⟨Z541,Z6012,Z541,Z541⟩,⟨Z1750,(R Z6944 u80 80),Z1750,Z1750⟩,(R u113 Z2515 113),Z3710⟩,⟨⟨Z694,Z6266,Z694,Z694⟩,⟨Z1868,(R Z7305 u80 80),Z1868,Z1868⟩,Z2768,Z4932⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5295 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1327,Z6546,Z1327,Z1327⟩,⟨Z2240,Z7522,Z2240,Z2240⟩,Z3202⟩,⟨⟨(R u65 Z446 65),Z5809,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1488 93),Z6758,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2358 109),Z7798,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3454⟩,⟨⟨Z562,Z6078,Z562,Z562⟩,⟨(R (R Z1813 u97 97) u103 103),Z7017,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u113 Z2555 113),Z3764⟩,⟨⟨Z776,(R Z6328 u80 80),Z776,Z776⟩,⟨Z1963,Z7390,Z1963,Z1963⟩,(R u56 Z2843 56),(R (R Z5029 u39 39) u103 103)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z5625 u39 39) u103 103),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1354,Z6584,Z1354,Z1354⟩,⟨Z2270,Z7542,Z2270,Z2270⟩,Z3263⟩,⟨⟨Z492,Z5842,Z492,Z492⟩,⟨(R u29 Z1510 29),Z6800,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u109 Z2412 109),Z3539⟩,⟨⟨Z579,Z6142,Z579,Z579⟩,⟨Z1830,Z7093,Z1830,Z1830⟩,(R u113 Z2603 113),Z3854⟩,⟨⟨(R (R Z934 u81 81) u86 86),Z6374,(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,⟨(R u72 Z2074 72),(R Z7418 u80 80),(R u72 Z2074 72),(R u72 Z2074 72)⟩,Z2946,Z5067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5170 u39 39) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u22 (R Z1116 u21 21) 22) u24 24),Z6434,(R (R u22 (R Z1116 u21 21) 22) u24 24),(R (R u22 (R Z1116 u21 21) 22) u24 24)⟩,⟨Z2176,(R Z7469 u80 80),Z2176,Z2176⟩,(R Z3021 u60 60)⟩,⟨⟨(R u72 Z275 72),(R (R Z5690 u60 60) u124 124),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1394,Z6652,Z1394,Z1394⟩,⟨(R u109 Z2313 109),Z7587,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3333⟩,⟨⟨Z518,Z5988,Z518,Z518⟩,⟨(R u96 (R u88 Z1637 88) 96),Z6857,(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,(R Z2485 u80 80),Z3644⟩,⟨⟨(R Z614 u80 80),Z6214,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1856,Z7249,Z1856,Z1856⟩,(R u113 Z2713 113),Z3886⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5274 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1286 93),Z6516,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2209,Z7496,Z2209,Z2209⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R (R Z5789 u39 39) u103 103),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u96 Z1440 96),Z6684,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u45 Z2330 45),Z7734,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3386⟩,⟨⟨Z545,Z6020,Z545,Z545⟩,⟨Z1756,Z6950,Z1756,Z1756⟩,(R u49 Z2525 49),Z3726⟩,⟨⟨(R Z719 u80 80),Z6274,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u109 Z1905 109),Z7311,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z2783 u86 86) u120 120),(R (R Z4988 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5302,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1333,Z6556,Z1333,Z1333⟩,⟨Z2246,Z7527,Z2246,Z2246⟩,Z3209⟩,⟨⟨Z466,(R (R (R (R Z5820 u39 39) u60 60) u103 103) u124 124),Z466,Z466⟩,⟨(R u93 Z1492 93),(R Z6780 u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2362 109),Z7825,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3460⟩,⟨⟨Z566,Z6090,Z566,Z566⟩,⟨Z1818,(R Z7068 u80 80),Z1818,Z1818⟩,Z2575,Z3774⟩,⟨⟨Z790,(R Z6342 u80 80),Z790,Z790⟩,⟨Z1972,(R Z7402 u80 80),Z1972,Z1972⟩,(R u56 Z2851 56),(R (R Z5034 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u72 Z178 72),Z5632,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1358,Z6604,Z1358,Z1358⟩,⟨Z2279,Z7546,Z2279,Z2279⟩,(R u56 Z3272 56)⟩,⟨⟨Z498,(R (R Z5861 u60 60) u124 124),Z498,Z498⟩,⟨(R u93 Z1532 93),Z6811,(R u93 Z1532 93),(R u93 Z1532 93)⟩,Z2435,Z3566⟩,⟨⟨Z583,Z6158,Z583,Z583⟩,⟨Z1834,Z7174,Z1834,Z1834⟩,(R u113 Z2613 113),Z3861⟩,⟨⟨(R (R (R Z983 u81 81) u84 84) u87 87),Z6394,(R (R (R Z983 u81 81) u84 84) u87 87),(R (R (R Z983 u81 81) u84 84) u87 87)⟩,⟨(R u45 Z2089 45),(R Z7438 u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R Z2969 u60 60),(R (R Z5119 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5135 u60 60) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z991 20),Z6412,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z2150,(R Z7447 u80 80),Z2150,Z2150⟩,Z2990⟩,⟨⟨Z194,(R (R Z5664 u39 39) u103 103),Z194,Z194⟩,⟨Z1375,Z6616,Z1375,Z1375⟩,⟨(R Z2291 u124 124),Z7553,(R Z2291 u124 124),(R Z2291 u124 124)⟩,(R (R Z3311 u120 120) u124 124)⟩,⟨⟨Z503,Z5958,Z503,Z503⟩,⟨(R u29 Z1565 29),Z6833,(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2455,Z3594⟩,⟨⟨Z593,Z6184,Z593,Z593⟩,⟨Z1845,Z7206,Z1845,Z1845⟩,Z2628,Z3875⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5181,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 Z1165 23),Z6446,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2183,(R Z7477 u80 80),Z2183,Z2183⟩,Z3037⟩,⟨⟨(R u72 Z288 72),Z5754,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1403,Z6662,Z1403,Z1403⟩,⟨(R u109 Z2318 109),Z7622,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3353⟩,⟨⟨Z531,Z5998,Z531,Z531⟩,⟨Z1712,Z6887,Z1712,Z1712⟩,(R u49 Z2496 49),Z3672⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6232,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1861,Z7277,Z1861,Z1861⟩,Z2734,(R (R Z4913 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5283,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1307,Z6532,Z1307,Z1307⟩,⟨Z2224,Z7514,Z2224,Z2224⟩,Z3158⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z5797,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u29 Z1468 29),Z6700,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2335 45),Z7749,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3424⟩,⟨⟨Z551,Z6034,Z551,Z551⟩,⟨(R Z1763 u97 97),Z6956,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u49 Z2532 49),Z3735⟩,⟨⟨Z729,Z6292,Z729,Z729⟩,⟨Z1937,Z7316,Z1937,Z1937⟩,(R (R Z2834 u103 103) u120 120),(R (R Z5013 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5595 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1343,Z6568,Z1343,Z1343⟩,⟨Z2260,Z7533,Z2260,Z2260⟩,Z3235⟩,⟨⟨Z481,(R (R Z5826 u39 39) u103 103),Z481,Z481⟩,⟨(R u93 Z1498 93),(R Z6787 u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u45 Z2385 45),Z3471⟩,⟨⟨Z572,Z6114,Z572,Z572⟩,⟨Z1823,Z7085,Z1823,Z1823⟩,(R u49 Z2586 49),Z3830⟩,⟨⟨Z883,Z6358,Z883,Z883⟩,⟨Z2030,(R Z7407 u80 80),Z2030,Z2030⟩,(R u56 (R Z2864 u24 24) 56),(R (R Z5044 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5158,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z998 20),Z6420,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z2158,(R Z7459 u80 80),Z2158,Z2158⟩,(R Z2995 u124 124)⟩,⟨⟨(R u65 Z232 65),(R (R Z5677 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1383,Z6632,Z1383,Z1383⟩,⟨(R u45 Z2297 45),Z7558,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3320⟩,⟨⟨Z507,Z5966,Z507,Z507⟩,⟨(R u29 Z1569 29),Z6839,(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2459,Z3632⟩,⟨⟨Z601,Z6200,Z601,Z601⟩,⟨Z1849,Z7210,Z1849,Z1849⟩,(R (R Z2677 u84 84) u120 120),Z3879⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5239 u39 39) u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u23 (R Z1172 u21 21) 23) u24 24),Z6500,(R (R u23 (R Z1172 u21 21) 23) u24 24),(R (R u23 (R Z1172 u21 21) 23) u24 24)⟩,⟨Z2187,(R Z7488 u80 80),Z2187,Z2187⟩,Z3044⟩,⟨⟨(R u23 Z314 23),(R (R Z5763 u39 39) u103 103),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1409,Z6670,Z1409,Z1409⟩,⟨(R u109 Z2322 109),Z7706,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3373⟩,⟨⟨Z537,Z6006,Z537,Z537⟩,⟨(R Z1735 u33 33),(R Z6936 u80 80),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2508 113),Z3691⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6244,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1865,(R Z7298 u80 80),Z1865,Z1865⟩,(R u56 (R u22 Z2749 22) 56),Z4928⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R (R Z5289 u39 39) u60 60) u103 103) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1317,Z6540,Z1317,Z1317⟩,⟨Z2237,Z7518,Z2237,Z2237⟩,Z3182⟩,⟨⟨(R u1 Z408 1),(R (R Z5804 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1485 93),Z6742,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2339 45),Z7776,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3434⟩,⟨⟨Z559,Z6062,Z559,Z559⟩,⟨(R Z1789 u33 33),Z6986,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2552 113),Z3761⟩,⟨⟨(R Z772 u80 80),(R Z6310 u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1948,Z7382,Z1948,Z1948⟩,(R (R (R Z2838 u87 87) u103 103) u120 120),Z5024⟩⟩,⟨⟨⟨Z141,(R (R Z5622 u60 60) u124 124),Z141,Z141⟩,⟨Z1348,Z6578,Z1348,Z1348⟩,⟨(R Z2267 u60 60),Z7539,(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3259⟩,⟨⟨Z488,(R (R (R (R Z5836 u39 39) u60 60) u103 103) u124 124),Z488,Z488⟩,⟨(R u29 Z1507 29),Z6795,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u45 Z2398 45),Z3531⟩,⟨⟨Z576,Z6134,Z576,Z576⟩,⟨Z1827,Z7089,Z1827,Z1827⟩,(R u49 Z2590 49),Z3848⟩,⟨⟨(R (R (R Z931 u81 81) u84 84) u86 86),Z6370,(R (R (R Z931 u81 81) u84 84) u86 86),(R (R (R Z931 u81 81) u84 84) u86 86)⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z7415 u80 80),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,(R u113 Z2928 113),Z5061⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5165 u39 39) u103 103),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u20 Z1005 20),Z6428,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z2165,(R Z7464 u80 80),Z2165,Z2165⟩,Z2999⟩,⟨⟨(R u22 Z264 22),(R (R (R (R Z5684 u39 39) u60 60) u103 103) u124 124),(R u22 Z264 22),(R u22 Z264 22)⟩,⟨Z1391,Z6642,Z1391,Z1391⟩,⟨(R u45 Z2306 45),Z7580,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3326⟩,⟨⟨Z512,Z5978,Z512,Z512⟩,⟨(R u93 Z1591 93),Z6848,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2478,Z3639⟩,⟨⟨Z611,Z6208,Z611,Z611⟩,⟨Z1853,Z7221,Z1853,Z1853⟩,Z2681,Z3883⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5249,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1261 29),Z6510,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2198,Z7493,Z2198,Z2198⟩,(R Z3049 u124 124)⟩,⟨⟨(R u72 Z331 72),(R (R Z5776 u60 60) u124 124),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1416,Z6678,Z1416,Z1416⟩,⟨(R u109 Z2326 109),Z7724,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3382⟩,⟨⟨Z542,Z6014,Z542,Z542⟩,⟨Z1751,Z6946,Z1751,Z1751⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3719⟩,⟨⟨Z695,Z6267,Z695,Z695⟩,⟨Z1869,Z7307,Z1869,Z1869⟩,Z2777,(R (R Z4934 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5296,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1328,Z6548,Z1328,Z1328⟩,⟨Z2241,Z7523,Z2241,Z2241⟩,Z3206⟩,⟨⟨Z455,(R (R Z5814 u60 60) u124 124),Z455,Z455⟩,⟨(R u93 Z1489 93),Z6773,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2359 109),Z7804,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3455⟩,⟨⟨Z563,Z6080,Z563,Z563⟩,⟨(R (R Z1814 u97 97) u103 103),Z7029,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u113 Z2556 113),Z3765⟩,⟨⟨Z778,(R Z6330 u80 80),Z778,Z778⟩,⟨Z1967,(R Z7398 u80 80),Z1967,Z1967⟩,(R u56 Z2845 56),(R (R Z5030 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z5626 u39 39) u103 103),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1355,Z6588,Z1355,Z1355⟩,⟨Z2272,Z7543,Z2272,Z2272⟩,Z3264⟩,⟨⟨Z495,(R (R Z5850 u60 60) u124 124),Z495,Z495⟩,⟨(R u96 (R u93 Z1527 93) 96),Z6801,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,(R u109 Z2420 109),Z3540⟩,⟨⟨Z580,Z6146,Z580,Z580⟩,⟨Z1831,Z7094,Z1831,Z1831⟩,(R u113 Z2604 113),Z3855⟩,⟨⟨Z936,Z6378,Z936,Z936⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z7419 u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z2965,(R (R Z5070 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5171 u39 39) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u22 (R Z1117 u21 21) 22) u24 24),Z6436,(R (R u22 (R Z1117 u21 21) 22) u24 24),(R (R u22 (R Z1117 u21 21) 22) u24 24)⟩,⟨Z2177,(R Z7470 u80 80),Z2177,Z2177⟩,(R Z3022 u60 60)⟩,⟨⟨(R u72 Z277 72),(R (R Z5695 u60 60) u124 124),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1395,Z6654,Z1395,Z1395⟩,⟨(R u109 Z2314 109),Z7606,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3335⟩,⟨⟨Z519,Z5990,Z519,Z519⟩,⟨(R u96 (R u88 Z1643 88) 96),Z6863,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,(R Z2486 u80 80),Z3645⟩,⟨⟨Z615,Z6220,Z615,Z615⟩,⟨Z1857,Z7251,Z1857,Z1857⟩,(R u113 Z2714 113),Z4904⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5278,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1287 93),Z6518,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2212,Z7499,Z2212,Z2212⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u72 Z386 72),(R (R (R (R Z5793 u39 39) u60 60) u103 103) u124 124),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1442,Z6686,Z1442,Z1442⟩,⟨(R u45 Z2331 45),Z7735,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3390⟩,⟨⟨Z546,Z6022,Z546,Z546⟩,⟨(R Z1759 u97 97),Z6951,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u49 Z2527 49),Z3729⟩,⟨⟨(R Z720 u80 80),Z6276,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u109 Z1906 109),Z7312,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R (R Z2784 u86 86) u120 120),Z4992⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5310 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1335,Z6558,Z1335,Z1335⟩,⟨Z2247,Z7528,Z2247,Z2247⟩,Z3211⟩,⟨⟨Z471,(R (R Z5821 u39 39) u103 103),Z471,Z471⟩,⟨(R u93 Z1493 93),(R Z6782 u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),Z7835,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3462⟩,⟨⟨Z567,Z6094,Z567,Z567⟩,⟨Z1819,(R Z7075 u80 80),Z1819,Z1819⟩,(R u49 Z2576 49),Z3823⟩,⟨⟨(R (R Z798 u8 8) u32 32),(R Z6344 u80 80),(R (R Z798 u8 8) u32 32),(R (R Z798 u8 8) u32 32)⟩,⟨Z1973,(R Z7403 u80 80),Z1973,Z1973⟩,(R u56 Z2852 56),(R (R Z5035 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z5635 u60 60) u124 124),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1359,Z6606,Z1359,Z1359⟩,⟨Z2283,Z7547,Z2283,Z2283⟩,(R u56 Z3278 56)⟩,⟨⟨Z499,(R (R Z5867 u60 60) u124 124),Z499,Z499⟩,⟨(R u93 Z1533 93),Z6812,(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2447,Z3575⟩,⟨⟨Z584,Z6170,Z584,Z584⟩,⟨Z1835,(R Z7188 u80 80),Z1835,Z1835⟩,(R u113 Z2614 113),Z3866⟩,⟨⟨(R (R (R Z984 u81 81) u84 84) u87 87),Z6398,(R (R (R Z984 u81 81) u84 84) u87 87),(R (R (R Z984 u81 81) u84 84) u87 87)⟩,⟨(R u109 Z2110 109),(R Z7440 u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z2970 u60 60),(R (R Z5124 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5149 u39 39) u103 103),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u20 Z992 20),Z6414,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z2151,(R Z7448 u80 80),Z2151,Z2151⟩,Z2991⟩,⟨⟨(R u1 Z195 1),(R (R Z5672 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1380,Z6620,Z1380,Z1380⟩,⟨(R Z2292 u124 124),Z7554,(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3317⟩,⟨⟨Z504,Z5960,Z504,Z504⟩,⟨(R u29 Z1566 29),Z6834,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2456,Z3596⟩,⟨⟨Z594,Z6190,Z594,Z594⟩,⟨Z1846,Z7207,Z1846,Z1846⟩,(R u56 (R u20 Z2647 20) 56),Z3876⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5190 u60 60) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z1167 23),Z6448,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2184,(R Z7481 u80 80),Z2184,Z2184⟩,Z3038⟩,⟨⟨Z291,(R (R Z5758 u60 60) u124 124),Z291,Z291⟩,⟨Z1406,Z6664,Z1406,Z1406⟩,⟨(R u109 Z2319 109),Z7625,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3355⟩,⟨⟨Z533,Z6000,Z533,Z533⟩,⟨Z1723,Z6903,Z1723,Z1723⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3674⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z6234 u80 80),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1862,Z7285,Z1862,Z1862⟩,(R u56 (R u22 Z2738 22) 56),Z4915⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5284,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1309,Z6534,Z1309,Z1309⟩,⟨Z2225,Z7515,Z2225,Z2225⟩,Z3169⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z5799 u60 60) u124 124),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u29 Z1473 29),Z6704,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2336 45),Z7755,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3427⟩,⟨⟨Z555,(R Z6042 u80 80),Z555,Z555⟩,⟨Z1765,Z6957,Z1765,Z1765⟩,(R u113 Z2549 113),Z3756⟩,⟨⟨Z747,(R Z6294 u80 80),Z747,Z747⟩,⟨Z1940,Z7325,Z1940,Z1940⟩,(R (R Z2835 u87 87) u120 120),Z5014⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5609 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1344,Z6572,Z1344,Z1344⟩,⟨(R Z2263 u60 60),Z7534,(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3237⟩,⟨⟨Z483,(R (R Z5827 u39 39) u103 103),Z483,Z483⟩,⟨(R u93 Z1499 93),(R Z6789 u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u45 Z2386 45),Z3472⟩,⟨⟨Z573,Z6126,Z573,Z573⟩,⟨Z1824,Z7086,Z1824,Z1824⟩,(R u49 Z2587 49),Z3842⟩,⟨⟨(R u22 (R u20 Z894 20) 22),Z6362,(R u22 (R u20 Z894 20) 22),(R u22 (R u20 Z894 20) 22)⟩,⟨Z2041,(R Z7409 u80 80),Z2041,Z2041⟩,(R u56 (R Z2866 u24 24) 56),(R (R Z5054 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5160,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z999 20),Z6422,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z2159,(R Z7461 u80 80),Z2159,Z2159⟩,(R Z2996 u124 124)⟩,⟨⟨Z244,Z5678,Z244,Z244⟩,⟨Z1388,Z6634,Z1388,Z1388⟩,⟨(R u45 Z2298 45),Z7559,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3321⟩,⟨⟨Z508,Z5968,Z508,Z508⟩,⟨(R u96 (R u93 Z1580 93) 96),Z6840,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,Z2460,Z3633⟩,⟨⟨Z605,Z6202,Z605,Z605⟩,⟨Z1850,Z7211,Z1850,Z1850⟩,(R (R Z2678 u84 84) u124 124),Z3880⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5241,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1254,Z6504,Z1254,Z1254⟩,⟨Z2188,Z7490,Z2188,Z2188⟩,(R Z3046 u124 124)⟩,⟨⟨(R u23 Z317 23),(R (R (R (R Z5765 u39 39) u60 60) u103 103) u124 124),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1412,Z6672,Z1412,Z1412⟩,⟨(R u109 Z2323 109),Z7718,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3375⟩,⟨⟨Z538,Z6008,Z538,Z538⟩,⟨(R Z1736 u33 33),(R Z6938 u80 80),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u113 Z2511 113),Z3696⟩,⟨⟨Z671,Z6254,Z671,Z671⟩,⟨Z1866,(R Z7300 u80 80),Z1866,Z1866⟩,(R u56 (R u22 Z2750 22) 56),(R (R Z4929 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5291 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1322,Z6542,Z1322,Z1322⟩,⟨Z2238,Z7519,Z2238,Z2238⟩,Z3183⟩,⟨⟨(R u65 Z434 65),Z5805,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1486 93),Z6750,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2356 109),Z7783,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3451⟩,⟨⟨Z560,Z6070,Z560,Z560⟩,⟨Z1800,Z6994,Z1800,Z1800⟩,(R u113 Z2553 113),Z3762⟩,⟨⟨(R Z773 u80 80),(R Z6318 u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1956,Z7384,Z1956,Z1956⟩,(R u56 Z2841 56),(R (R Z5026 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u20 Z155 20),Z5623,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1349,Z6580,Z1349,Z1349⟩,⟨(R Z2268 u60 60),Z7540,(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3260⟩,⟨⟨Z489,(R (R Z5837 u39 39) u103 103),Z489,Z489⟩,⟨(R u29 (R u22 Z1508 22) 29),Z6798,(R u29 (R u22 Z1508 22) 29),(R u29 (R u22 Z1508 22) 29)⟩,(R u109 Z2409 109),Z3533⟩,⟨⟨Z577,Z6138,Z577,Z577⟩,⟨Z1828,Z7090,Z1828,Z1828⟩,(R u49 Z2591 49),Z3850⟩,⟨⟨(R (R (R Z932 u81 81) u84 84) u86 86),Z6371,(R (R (R Z932 u81 81) u84 84) u86 86),(R (R (R Z932 u81 81) u84 84) u86 86)⟩,⟨(R u72 Z2069 72),(R Z7416 u80 80),(R u72 Z2069 72),(R u72 Z2069 72)⟩,(R u113 Z2933 113),Z5064⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5166 u39 39) u103 103),Z35,Z35⟩,⟨(R u20 Z1009 20),Z6430,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z2170,(R Z7466 u80 80),Z2170,Z2170⟩,Z3011⟩,⟨⟨(R u22 Z267 22),(R (R Z5685 u39 39) u103 103),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1392,Z6644,Z1392,Z1392⟩,⟨(R u45 Z2307 45),Z7582,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3327⟩,⟨⟨Z513,Z5980,Z513,Z513⟩,⟨(R u93 Z1592 93),Z6849,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R Z2483 u80 80),Z3641⟩,⟨⟨(R Z612 u80 80),Z6210,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1854,Z7242,Z1854,Z1854⟩,(R u49 Z2682 49),Z3884⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5255 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1278 u17 17),Z6512,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2199,Z7494,Z2199,Z2199⟩,(R Z3050 u124 124)⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R (R Z5786 u60 60) u124 124),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨(R u20 Z1421 20),Z6680,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2328 109),Z7725,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3384⟩,⟨⟨Z543,Z6016,Z543,Z543⟩,⟨Z1753,Z6948,Z1753,Z1753⟩,Z2522,Z3722⟩,⟨⟨Z696,Z6270,Z696,Z696⟩,⟨Z1870,Z7309,Z1870,Z1870⟩,(R Z2781 u120 120),Z4981⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5297,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1329,Z6550,Z1329,Z1329⟩,⟨Z2242,Z7524,Z2242,Z2242⟩,Z3207⟩,⟨⟨Z459,(R (R Z5815 u60 60) u124 124),Z459,Z459⟩,⟨(R u93 Z1490 93),Z6775,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2360 109),Z7810,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3456⟩,⟨⟨Z564,Z6082,Z564,Z564⟩,⟨(R Z1815 u97 97),Z7039,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2557 113),Z3767⟩,⟨⟨Z781,(R Z6334 u80 80),Z781,Z781⟩,⟨Z1969,(R Z7400 u80 80),Z1969,Z1969⟩,(R u56 Z2846 56),(R (R Z5031 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R (R (R Z5629 u39 39) u60 60) u103 103) u124 124),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1356,Z6592,Z1356,Z1356⟩,⟨Z2273,Z7544,Z2273,Z2273⟩,(R u56 Z3266 56)⟩,⟨⟨Z496,(R (R Z5851 u60 60) u124 124),Z496,Z496⟩,⟨(R u96 (R u93 Z1529 93) 96),Z6805,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,(R u109 Z2421 109),Z3560⟩,⟨⟨Z581,Z6148,Z581,Z581⟩,⟨Z1832,Z7159,Z1832,Z1832⟩,(R u113 Z2605 113),Z3856⟩,⟨⟨(R u23 (R u20 Z941 20) 23),Z6382,(R u23 (R u20 Z941 20) 23),(R u23 (R u20 Z941 20) 23)⟩,⟨Z2083,(R Z7421 u80 80),Z2083,Z2083⟩,(R Z2967 u60 60),Z5072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5175 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u22 (R Z1118 u21 21) 22) u24 24),Z6438,(R (R u22 (R Z1118 u21 21) 22) u24 24),(R (R u22 (R Z1118 u21 21) 22) u24 24)⟩,⟨Z2178,(R Z7472 u80 80),Z2178,Z2178⟩,(R Z3023 u60 60)⟩,⟨⟨Z282,(R (R Z5705 u60 60) u124 124),Z282,Z282⟩,⟨Z1396,Z6656,Z1396,Z1396⟩,⟨(R u109 Z2315 109),Z7612,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3337⟩,⟨⟨Z522,Z5992,Z522,Z522⟩,⟨(R u96 (R u88 Z1647 88) 96),Z6869,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,(R Z2487 u80 80),Z3647⟩,⟨⟨(R Z616 u80 80),Z6222,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1858,Z7257,Z1858,Z1858⟩,(R u113 Z2719 113),Z4909⟩⟩,⟨⟨⟨Z87,Z5279,Z87,Z87⟩,⟨(R u93 Z1292 93),Z6520,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2218,Z7500,Z2218,Z2218⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R (R Z5794 u39 39) u103 103),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u96 Z1445 96),Z6688,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u45 Z2332 45),Z7741,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3413⟩,⟨⟨Z547,Z6024,Z547,Z547⟩,⟨(R Z1760 u97 97),Z6952,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u49 Z2528 49),Z3730⟩,⟨⟨(R Z721 u80 80),Z6278,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1924,Z7313,Z1924,Z1924⟩,(R (R Z2786 u86 86) u120 120),(R (R Z4994 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5311 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1336,Z6560,Z1336,Z1336⟩,⟨Z2249,Z7529,Z2249,Z2249⟩,Z3216⟩,⟨⟨Z472,(R (R Z5822 u39 39) u103 103),Z472,Z472⟩,⟨(R u93 Z1494 93),(R Z6783 u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2364 109),Z7844,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3463⟩,⟨⟨Z569,Z6100,Z569,Z569⟩,⟨Z1820,(R Z7080 u80 80),Z1820,Z1820⟩,(R u49 Z2577 49),Z3826⟩,⟨⟨(R Z799 u8 8),(R Z6346 u80 80),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1974,(R Z7404 u80 80),Z1974,Z1974⟩,(R u56 Z2854 56),Z5036⟩⟩,⟨⟨⟨Z182,(R (R Z5640 u60 60) u124 124),Z182,Z182⟩,⟨Z1360,Z6608,Z1360,Z1360⟩,⟨Z2286,Z7548,Z2286,Z2286⟩,(R u96 Z3294 96)⟩,⟨⟨Z500,(R (R Z5872 u60 60) u124 124),Z500,Z500⟩,⟨(R u93 Z1536 93),Z6813,(R u93 Z1536 93),(R u93 Z1536 93)⟩,Z2452,Z3589⟩,⟨⟨Z585,(R Z6174 u80 80),Z585,Z585⟩,⟨Z1836,(R Z7200 u80 80),Z1836,Z1836⟩,(R u113 Z2615 113),Z3868⟩,⟨⟨(R (R (R Z985 u81 81) u84 84) u87 87),Z6406,(R (R (R Z985 u81 81) u84 84) u87 87),(R (R (R Z985 u81 81) u84 84) u87 87)⟩,⟨(R u109 Z2116 109),(R Z7442 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2972 u60 60),Z5129⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23891 ok23891)
