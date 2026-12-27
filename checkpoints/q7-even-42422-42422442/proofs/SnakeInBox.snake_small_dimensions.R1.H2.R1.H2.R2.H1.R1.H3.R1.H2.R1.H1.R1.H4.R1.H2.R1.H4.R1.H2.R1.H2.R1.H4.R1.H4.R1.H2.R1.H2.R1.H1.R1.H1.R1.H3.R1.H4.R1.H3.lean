import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s39422 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17248952529) (lf 1130504671606538262) (lf 57349)) (node (lf 6509797401) (lf 3375473) (lf 8707908114877520871436) (lf 6509797401)) (node (lf 12819292335) (lf 8855211858086892765208) (lf 8781713142954398154832) (lf 12819292335)) (node (lf 123709622509781) (lf 9371810779537410097204) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 1677795335) (lf 114852565098911132447113276) (lf 1130534361507938372) (lf 1677795335)) (node (lf 15771984011) (lf 878307490923020316) (lf 9445669792535699652622) (lf 15771984011)) (node (lf 57729259970569) (lf 95667980976156) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523604055) (lf 1080969471202017344) (lf 8523604055) (lf 8523604055))) (node (node (lf 1543675923) (lf 3547567) (lf 9076428662987640897544) (lf 1543675923)) (node (lf 31339638464533) (lf 1144021519279570988) (lf 8560172045895129923620) (lf 31339638464533)) (node (lf 8707800064226900869260) (lf 900825483422728222) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676901) (lf 1144046255204073550) (lf 15906676901) (lf 15906676901))) (node (node (lf 1677910025) (lf 3408193) (lf 8781541966586139164680) (lf 1677910025)) (node (lf 12953526453) (lf 117653516173379) (lf 7674737355146901635140) (lf 12953526453)) (node (lf 102762974726248130400632852) (lf 8265060173910305767468) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104396091565) (lf 1130538755527983112) (lf 139104396091565) (lf 139104396091565)))) (node (node (node (lf 1335435) (lf 13724936101522781798452) (lf 891802896575283236) (lf 1335435)) (node (lf 10773348927599370608674) (lf 3219847) (lf 6789140487533087719438) (lf 10773348927599370608674)) (node (lf 1614019) (lf 8855256894083166552088) (lf 9445795934007196483672) (lf 1614019)) (node (lf 761931) (lf 117659824472116) (lf 761931) (lf 761931))) (node (node (lf 13624254603) (lf 115457101795695841518534718) (lf 1153030366660919366) (lf 13624254603)) (node (lf 103915460010125) (lf 10469531676) (lf 9445831922122285285390) (lf 103915460010125)) (node (lf 128106595147913) (lf 109961632350236) (lf 128106595147913) (lf 128106595147913)) (node (lf 141302345490641) (lf 9372026958916594040896) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 117108257235091) (lf 3277079) (lf 6124994647185017716744) (lf 117108257235091)) (node (lf 6936804533563976614036) (lf 12080930868) (lf 7231952430489609371686) (lf 6936804533563976614036)) (node (lf 1712209) (lf 1080976068271767582) (lf 1712209) (lf 1712209)) (node (lf 16040927463) (lf 9372026971011221946454) (lf 16040927463) (lf 16040927463))) (node (node (lf 84122774184073) (lf 3375437) (lf 9445705818034183798792) (lf 84122774184073)) (node (lf 1548459) (lf 1080981565829988419) (lf 8707836088069808390212) (lf 1548459)) (node (lf 8117540287063797563540) (lf 9372080991117006307372) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 69826438324271) (lf 1130533258238197772) (lf 69826438324271) (lf 69826438324271)))) (node (node (node (lf 10000343173) (lf 69826975031351) (lf 1130511269750145062) (lf 10000343173)) (node (lf 12282355879) (lf 878287699444989976) (lf 9076545759876487626766) (lf 12282355879)) (node (lf 8412634141899923931268) (lf 10201186328) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1728715) (lf 8265060179407863906358) (lf 1728715) (lf 1728715))) (node (node (lf 112711552966797) (lf 70926889525345) (lf 1130534362850115672) (lf 112711552966797)) (node (lf 11745419407) (lf 109955995164702) (lf 7305658333195195957270) (lf 11745419407)) (node (lf 8560262142083443753096) (lf 139648446742556) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 106994141370981130044981282) (lf 123158724870216) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7822230220957683957892) (lf 3326245) (lf 9076536749378697986056) (lf 7822230220957683957892)) (node (lf 101717107957911) (lf 1008911880586788928) (lf 8560226090190170095654) (lf 101717107957911)) (node (lf 62128917192777) (lf 1135030259721961502) (lf 62128917192777) (lf 62128917192777)) (node (lf 1621357445551800392) (lf 698134917183275016) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 1269787) (lf 3408215) (lf 8707502790911056789516) (lf 1269787)) (node (lf 4362575917) (lf 1144046255204073539) (lf 8781587036667273412678) (lf 4362575917)) (node (lf 135804250415315) (lf 9371810776238875213870) (lf 135804250415315) (lf 135804250415315)) (node (lf 62129856946281) (lf 1130522263255973902) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 4764852231) (lf 1144050110474928310) (lf 1062950677531951160) (lf 4764852231)) (node (lf 1515685) (lf 954870333587488792) (lf 8781532962685419290638) (lf 1515685)) (node (lf 1646665) (lf 9372080980121890029592) (lf 1646665) (lf 1646665)) (node (lf 15101305045) (lf 131953610063926) (lf 15101305045) (lf 15101305045))) (node (node (lf 95667109314694) (lf 1157564759124345024) (lf 1108015258624950299) (lf 95667109314694)) (node (lf 16174817453) (lf 138549404860446) (lf 7969930271034297679894) (lf 16174817453)) (node (lf 100344827939109294114947084) (lf 11677319198) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1876069) (lf 9298167931624653324364) (lf 1876069) (lf 1876069))) (node (node (lf 118207768879251) (lf 3506479) (lf 8781478916191355863048) (lf 118207768879251)) (node (lf 1515577) (lf 1135017065582231619) (lf 9445624779629170049080) (lf 1515577)) (node (lf 14430150867) (lf 8264961094718503436332) (lf 14430150867) (lf 14430150867)) (node (lf 15772246187) (lf 1130511267736879112) (lf 15772246187) (lf 15772246187))) (node (node (lf 8117414155484147122316) (lf 3375457) (lf 7305793435686459179020) (lf 8117414155484147122316)) (node (lf 16980091053) (lf 85772107743256) (lf 9076861042636729712710) (lf 16980091053)) (node (lf 9076770979996205891734) (lf 123156980039726) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132507192107217) (lf 1130494775867523092) (lf 132507192107217) (lf 132507192107217))))) (node (node (node (node (lf 548871) (lf 16577896691) (lf 1130522263792844822) (lf 548871)) (node (lf 532505) (lf 3506545) (lf 9445795892225754628108) (lf 532505)) (node (lf 8657575993) (lf 7084333434206809341976) (lf 9003083079038570184784) (lf 8657575993)) (node (lf 123709622509721) (lf 8855337974269622157364) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 10268778631) (lf 139104664527037) (lf 1153029267149291588) (lf 10268778631)) (node (lf 59926403964965) (lf 918841536836894748) (lf 9002983963562884136974) (lf 59926403964965)) (node (lf 57730333745161) (lf 8855247889082935050268) (lf 57730333745161) (lf 57730333745161)) (node (lf 8523603999) (lf 8265096213702441074752) (lf 8523603999) (lf 8523603999))) (node (node (lf 14161191059) (lf 3260681) (lf 6789041405042750504968) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 107214061289518) (lf 8560181053094384680996) (lf 93091568025198314593337380)) (node (lf 61028331806791) (lf 1008911876090232862) (lf 61028331806791) (lf 61028331806791)) (node (lf 9003074085041038983332) (lf 8855401042256591503444) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 48929945346057) (lf 3195205) (lf 7969930263337716285448) (lf 48929945346057)) (node (lf 864792845495992472) (lf 639043) (lf 8781541999571487998020) (lf 864792845495992472)) (node (lf 119311307530437) (lf 1008900880974069804) (lf 119311307530437) (lf 119311307530437)) (node (lf 9298240007368016167116) (lf 1130481581190922252) (lf 9298240007368016167116) (lf 9298240007368016167116)))) (node (node (node (lf 1089541) (lf 139104664576181) (lf 936838890701586468) (lf 1089541)) (node (lf 12148121765) (lf 3441021) (lf 7969732108252646506510) (lf 12148121765)) (node (lf 1613893) (lf 8855301930079440338968) (lf 9076870070726705397868) (lf 1613893)) (node (lf 778267) (lf 9371954894725486215220) (lf 778267) (lf 778267))) (node (node (lf 1155085) (lf 141304358887615) (lf 1044949473161969744) (lf 1155085)) (node (lf 61026049810471) (lf 1135014318951071772) (lf 7305793440084505690132) (lf 61026049810471)) (node (lf 128107668906181) (lf 9298077833243826683932) (lf 128107668906181) (lf 128107668906181)) (node (lf 141302345441489) (lf 112163608428616) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 86321931657349) (lf 3473693) (lf 7969669054559328321544) (lf 86321931657349)) (node (lf 9002857884217955877012) (lf 900819991971561526) (lf 7674728331454972461094) (lf 9002857884217955877012)) (node (lf 5436465229) (lf 123151745400862) (lf 5436465229) (lf 5436465229)) (node (lf 16577847527) (lf 9298240000213807661152) (lf 16577847527) (lf 16577847527))) (node (node (lf 119307280507017) (lf 3490125) (lf 8781713103371979554824) (lf 119307280507017)) (node (lf 1564843) (lf 1135024762163740739) (lf 9445705851019532632132) (lf 1564843)) (node (lf 9003002018649834291348) (lf 7896026214343152943150) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140203907735787) (lf 1153059502712422412) (lf 140203907735787) (lf 140203907735787)))) (node (node (node (lf 11074117765) (lf 13798700558169410289718) (lf 1130531060959739942) (lf 11074117765)) (node (lf 15503515783) (lf 783715955561054232) (lf 7674674275065304383502) (lf 15503515783)) (node (lf 47834058006599) (lf 116558433779736) (lf 47834058006599) (lf 47834058006599)) (node (lf 1663131) (lf 1080963973643878454) (lf 1663131) (lf 1663131))) (node (node (lf 918828892453707914) (lf 14167680482238421270592) (lf 1153059507812696152) (lf 918828892453707914)) (node (lf 16040452239) (lf 5235040286) (lf 7969822184643240591382) (lf 16040452239)) (node (lf 13758980235) (lf 94563234840606) (lf 13758980235) (lf 13758980235)) (node (lf 1876163) (lf 138551887888456) (lf 1876163) (lf 1876163))) (node (node (lf 47830836387863) (lf 3260711) (lf 7305658325498614562824) (lf 47830836387863)) (node (lf 101717107859607) (lf 12885450816) (lf 9076734924254977064998) (lf 101717107859607)) (node (lf 123709085556937) (lf 1144046255204073502) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175145189) (lf 1130481580922486792) (lf 16175145189) (lf 16175145189))) (node (node (lf 1286299) (lf 3539287) (lf 7674584201973245181964) (lf 1286299)) (node (lf 8389107765) (lf 16913031292) (lf 8560262136579375169606) (lf 8389107765)) (node (lf 135804250415303) (lf 112161863598126) (lf 135804250415303) (lf 135804250415303)) (node (lf 62129856913489) (lf 1071934784021946382) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 9597689991) (lf 1040507) (lf 1130538758749208632) (lf 9597689991)) (node (lf 1908921) (lf 10939990040) (lf 7969885230639977381902) (lf 1908921)) (node (lf 40136939708425) (lf 1008892084880654364) (lf 40136939708425) (lf 40136939708425)) (node (lf 14832804045) (lf 139650191573046) (lf 14832804045) (lf 14832804045))) (node (node (lf 1006739465) (lf 1157563658807279808) (lf 1153059509154873452) (lf 1006739465)) (node (lf 3691421747) (lf 139646432993310) (lf 9445669796933746163734) (lf 3691421747)) (node (lf 130305886871749) (lf 864790088797028382) (lf 130305886871749) (lf 130305886871749)) (node (lf 7047258149) (lf 139651667968076) (lf 7047258149) (lf 7047258149))) (node (node (lf 118209782145159) (lf 3424565) (lf 7674728314962298044424) (lf 118209782145159)) (node (lf 35737953542169) (lf 112163272900684) (lf 8781587028970692018232) (lf 35737953542169)) (node (lf 14430134419) (lf 7527136367765052981292) (lf 14430134419) (lf 14430134419)) (node (lf 68726792478765) (lf 1130517864806744072) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 2080612377) (lf 3162467) (lf 7969885229540465754124) (lf 2080612377)) (node (lf 4362592303) (lf 783709901133430808) (lf 9445840960107865620550) (lf 4362592303)) (node (lf 53332287348821) (lf 138550143057966) (lf 53332287348821) (lf 53332287348821)) (node (lf 16175194345) (lf 1130517865612050452) (lf 16175194345) (lf 16175194345))))) (node (node (node (node (lf 1204357) (lf 16577880243) (lf 1130534358420930582) (lf 1204357)) (node (lf 303139) (lf 3277173) (lf 6051207674188580175886) (lf 303139)) (node (lf 17248559293) (lf 95667712540696) (lf 9445840965605423759440) (lf 17248559293)) (node (lf 119311307448473) (lf 9298077846437966217268) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 110511187370117) (lf 9335178535360133824700) (lf 1130522267014070342) (lf 110511187370117)) (node (lf 11068532865973856059404) (lf 954870333855924252) (lf 8781713106670514438158) (lf 11068532865973856059404)) (node (lf 119310502125765) (lf 100066027552796) (lf 119310502125765) (lf 119310502125765)) (node (lf 139653010940118) (lf 9371900858127027437632) (lf 139653010940118) (lf 139653010940118))) (node (node (lf 29139004497941) (lf 3408145) (lf 8707502788712033533960) (lf 29139004497941)) (node (lf 99517816152213) (lf 11677491246) (lf 8707800041680603316260) (lf 99517816152213)) (node (lf 61029271330887) (lf 1144019866924613662) (lf 61029271330887) (lf 61029271330887)) (node (lf 7047274567) (lf 131955623329876) (lf 7047274567) (lf 7047274567))) (node (node (lf 5972893717) (lf 3162439) (lf 9002947931467330224136) (lf 5972893717)) (node (lf 1007677) (lf 139646433083459) (lf 7969930296323065118788) (lf 1007677)) (node (lf 121510599237781) (lf 117659287601196) (lf 121510599237781) (lf 121510599237781)) (node (lf 9298226494919463764140) (lf 1130511268005314572) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 4630585349) (lf 1135041812513980628) (lf 1062939682415673380) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 3359103) (lf 9076536752677232869390) (lf 8412526040113556504708)) (node (lf 97926681115943859833552900) (lf 8855337958876459368472) (lf 9445831974898843418734) (lf 97926681115943859833552900)) (node (lf 1810643) (lf 139650057355316) (lf 1810643) (lf 1810643))) (node (node (lf 5167620109) (lf 9408965512754617893054) (lf 1130534362313244752) (lf 5167620109)) (node (lf 11142328850567594852390) (lf 94568939094046) (lf 8560181044298291658772) (lf 11142328850567594852390)) (node (lf 119311039013001) (lf 116558702215196) (lf 119311039013001) (lf 119311039013001)) (node (lf 1153045214564942032) (lf 1080973869248528456) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 117108257235077) (lf 3473695) (lf 9445408580458776805384) (lf 117108257235077)) (node (lf 34638441930791) (lf 1144014369366499382) (lf 9076680881059448520742) (lf 34638441930791)) (node (lf 6510223439) (lf 139646433083422) (lf 6510223439) (lf 6510223439)) (node (lf 16577781927) (lf 9372081019704308629600) (lf 16577781927) (lf 16577781927))) (node (node (lf 119309428007061) (lf 3457359) (lf 9076870015751124008968) (lf 119309428007061)) (node (lf 1466523) (lf 15033172035) (lf 9076861041537218084932) (lf 1466523)) (node (lf 65426915254295) (lf 9371765740242601426990) (lf 65426915254295) (lf 65426915254295)) (node (lf 140203773452463) (lf 882790748645785614) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 13221798021) (lf 135805995245751) (lf 1130537658029604902) (lf 13221798021)) (node (lf 12416508069) (lf 864774695835664408) (lf 8781478919489890746382) (lf 12416508069)) (node (lf 98531217821732469624815622) (lf 123155503644696) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510321741) (lf 8265096208204882935862) (lf 6510321741) (lf 6510321741))) (node (node (lf 2080497675) (lf 141304358904033) (lf 1130537662458789992) (lf 2080497675)) (node (lf 1433773) (lf 123156241842206) (lf 7969876227838769135638) (lf 1433773)) (node (lf 59928551710789) (lf 11543085086) (lf 59928551710789) (lf 59928551710789)) (node (lf 1892547) (lf 1080976068271784012) (lf 1892547) (lf 1892547))) (node (node (lf 47830836371463) (lf 3391789) (lf 9002758780282980319240) (lf 47830836371463)) (node (lf 135802505322663) (lf 1144021520621748288) (lf 7305793459875714990136) (lf 135802505322663)) (node (lf 123159329734856) (lf 8264925065921484406828) (lf 123159329734856) (lf 123159329734856)) (node (lf 1925227) (lf 1130485978969063432) (lf 1925227) (lf 1925227))) (node (node (lf 1946329101) (lf 3342681) (lf 7674593209172499939340) (lf 1946329101)) (node (lf 12953559221) (lf 1144052852273938499) (lf 9076770970644182138950) (lf 12953559221)) (node (lf 118211661586583) (lf 11677581358) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926084186193) (lf 1130537656418992142) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 10134610055) (lf 2056435) (lf 936856485035114564) (lf 10134610055)) (node (lf 1400875) (lf 1143997876692082712) (lf 9076689875064563744782) (lf 1400875)) (node (lf 57730333745223) (lf 7527046286976412385308) (lf 57730333745223) (lf 57730333745223)) (node (lf 14832738461) (lf 918839882334961728) (lf 14832738461) (lf 14832738461))) (node (node (lf 5435940873) (lf 3219847) (lf 1130538762775740532) (lf 5435940873)) (node (lf 16308936883) (lf 918841537910636588) (lf 9445804904922567524374) (lf 16308936883)) (node (lf 130306155323589) (lf 1144013269854748702) (lf 130306155323589) (lf 130306155323589)) (node (lf 7852564517) (lf 14362001486) (lf 7852564517) (lf 7852564517))) (node (node (lf 7896026202252887867526) (lf 3309881) (lf 8781532959386884407304) (lf 7896026202252887867526)) (node (lf 1405158271937331224) (lf 1080976073842098252) (lf 8781623057767711047736) (lf 1405158271937331224)) (node (lf 46734814781461) (lf 105564659515436) (lf 46734814781461) (lf 46734814781461)) (node (lf 68726792233005) (lf 1130531058946473992) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 253977) (lf 3178857) (lf 7969930265536739541004) (lf 253977)) (node (lf 4228309023) (lf 83568118448152) (lf 9002983999846767853648) (lf 4228309023)) (node (lf 48934106505241) (lf 7896026217641687826484) (lf 48934106505241) (lf 48934106505241)) (node (lf 132507057856721) (lf 1130533258775068692) (lf 132507057856721) (lf 132507057856721))))) (node (node (node (node (lf 1204359) (lf 68727329415253) (lf 1130494776941264932) (lf 1204359)) (node (lf 1368227) (lf 3277175) (lf 8781325797102559870990) (lf 1368227)) (node (lf 565315) (lf 7379508360984463310872) (lf 9076843038133824847960) (lf 565315)) (node (lf 977398781112287384) (lf 8265096207105371308084) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 1138699) (lf 115457138711704186634747998) (lf 1130533262130511942) (lf 1138699)) (node (lf 11611185293) (lf 1080953531236483100) (lf 9003083042754686468110) (lf 11611185293)) (node (lf 128107132035271) (lf 7527172387765978988572) (lf 128107132035271) (lf 128107132035271)) (node (lf 8657838169) (lf 9298167925027583557696) (lf 8657838169) (lf 8657838169))) (node (node (lf 83418980732527781374738436) (lf 3195157) (lf 9445372551661757775880) (lf 83418980732527781374738436)) (node (lf 134702591025301) (lf 107214463942708) (lf 9445669804630327558180) (lf 134702591025301)) (node (lf 100949364581849158054887438) (lf 1135017065582231582) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7449927719) (lf 139652204838996) (lf 7449927719) (lf 7449927719))) (node (node (lf 3825410057) (lf 3342663) (lf 8707836055084459556872) (lf 3825410057)) (node (lf 1007659) (lf 14228414548) (lf 9002947964452679057476) (lf 1007659)) (node (lf 134705007206597) (lf 131952938975276) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826572574823) (lf 972862741059141644) (lf 69826572574823) (lf 69826572574823)))) (node (node (node (lf 2483200005) (lf 9298262528114529304756) (lf 1130538757407031332) (lf 2483200005)) (node (lf 10847144912193109418018) (lf 3506559) (lf 7969741115451901263886) (lf 10847144912193109418018)) (node (lf 125908377247941) (lf 112160387203096) (lf 125908377247941) (lf 125908377247941)) (node (lf 1827027) (lf 8855337975369133785142) (lf 1827027) (lf 1827027))) (node (node (lf 112710479093899) (lf 70927023841345) (lf 1044953871208480856) (lf 112710479093899)) (node (lf 11745452199) (lf 100060054863902) (lf 9445831925420820168724) (lf 11745452199)) (node (lf 7969930299079227113608) (lf 131951865233436) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 942181) (lf 8855392028460266979400) (lf 942181) (lf 942181))) (node (node (lf 6641530511650192507012) (lf 3195173) (lf 7674584199774221926408) (lf 6641530511650192507012)) (node (lf 65424633258023) (lf 105558351306816) (lf 8560181054193896308774) (lf 65424633258023)) (node (lf 5436448841) (lf 1080981565829988382) (lf 5436448841) (lf 5436448841)) (node (lf 13282160193960349040712) (lf 139654889193596) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 972878684850667668) (lf 3391829) (lf 6051171644292049518604) (lf 972878684850667668)) (node (lf 2056347) (lf 16107044931) (lf 9445840959008353992772) (lf 2056347)) (node (lf 103366625961301253300994070) (lf 8265006131814288850990) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1144046262788374702) (lf 936833944174329870) (lf 1144046262788374702) (lf 1144046262788374702)))) (node (node (node (lf 2617319431) (lf 1144050111280365782) (lf 1130512370469748792) (lf 2617319431)) (node (lf 1908903) (lf 918841536568459288) (lf 7674728318260832927758) (lf 1908903)) (node (lf 963880284776317062) (lf 9298239960631389061144) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6241820701) (lf 9371909859828724056118) (lf 6241820701) (lf 6241820701))) (node (node (lf 5301985295) (lf 141304224686273) (lf 1071986464089030764) (lf 5301985295)) (node (lf 1974447) (lf 131954482479134) (lf 7674737329858134196246) (lf 1974447)) (node (lf 59928551661581) (lf 95662746484766) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925283) (lf 8855401037858544992332) (lf 1925283) (lf 1925283))) (node (node (lf 84023517546408279848181778) (lf 3522861) (lf 7305739390291907379208) (lf 84023517546408279848181778)) (node (lf 9076653869361651925142) (lf 109964249645128) (lf 9445615772429915291704) (lf 9076653869361651925142)) (node (lf 1080987069898653896) (lf 8855247897879028072492) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 15906726091) (lf 1130494775062216712) (lf 15906726091) (lf 15906726091))) (node (node (lf 846763051944411276) (lf 3473755) (lf 7674674273965792755724) (lf 846763051944411276)) (node (lf 12685058221) (lf 6420169582758764707864) (lf 9003056051943247773766) (lf 12685058221)) (node (lf 135804116066455) (lf 8855401021365870575662) (lf 135804116066455) (lf 135804116066455)) (node (lf 13577380161132323209296) (lf 1153059502846640142) (lf 13577380161132323209296) (lf 13577380161132323209296)))) (node (node (node (lf 13355901063) (lf 114852675792889672658419804) (lf 1044942876092203076) (lf 13355901063)) (node (lf 7181033515) (lf 774704902311346204) (lf 8707800029585975410702) (lf 7181033515)) (node (lf 57729796874309) (lf 7084333436405832597532) (lf 57729796874309) (lf 57729796874309)) (node (lf 6510338127) (lf 9298077853035035983936) (lf 6510338127) (lf 6510338127))) (node (node (lf 663565) (lf 3350935) (lf 6789032397843495747592) (lf 663565)) (node (lf 1482805) (lf 11543273516) (lf 7674674287159932289060) (lf 1482805)) (node (lf 121509793800333) (lf 1080963973643681822) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638241477) (lf 1135030259721961550) (lf 15638241477) (lf 15638241477))) (node (node (lf 1677910037) (lf 3506491) (lf 7674737322161552801800) (lf 1677910037)) (node (lf 101717107974297) (lf 1135019269370642508) (lf 8781713129760258621496) (lf 101717107974297)) (node (lf 51132995510293) (lf 109962706092076) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104127639757) (lf 1130534357481406472) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 794655) (lf 3342697) (lf 8560262104693537964044) (lf 794655)) (node (lf 8523341855) (lf 1134990677302820888) (lf 8781695128555888640080) (lf 8523341855)) (node (lf 12691792317210438565912) (lf 9297978767246163886132) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16175177937) (lf 1153006726691160084) (lf 16175177937) (lf 16175177937)))))) (node (node (node (node (node (lf 155653) (lf 1990771) (lf 1130511268676403222) (lf 155653)) (node (lf 532509) (lf 3408241) (lf 9003056020057410568204) (lf 532509)) (node (lf 17114325175) (lf 94568200896536) (lf 9003074071839315427408) (lf 17114325175)) (node (lf 119311441764553) (lf 7822320306140008218676) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 4899020805) (lf 141304224719085) (lf 1130537660042870852) (lf 4899020805)) (node (lf 8633859947400709554314) (lf 900805692213452828) (lf 8560262105793049591822) (lf 8633859947400709554314)) (node (lf 57730333810761) (lf 9371729701549977747484) (lf 57730333810761) (lf 57730333810761)) (node (lf 6376054815) (lf 12885540928) (lf 6376054815) (lf 6376054815))) (node (node (lf 82814444134824463330082835) (lf 3383707) (lf 5534662808028219293704) (lf 82814444134824463330082835)) (node (lf 64325255864357) (lf 819750794189783086) (lf 9445615761434799013924) (lf 64325255864357)) (node (lf 8707854109071898132620) (lf 918839882200645662) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443547845) (lf 16912449614) (lf 16443547845) (lf 16443547845))) (node (node (lf 3825410071) (lf 3522881) (lf 9002902895471056437256) (lf 3825410071)) (node (lf 106115288703129) (lf 131948912164931) (lf 7969885260326791331908) (lf 106115288703129)) (node (lf 102762974708232082422267924) (lf 112161729380396) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507057627309) (lf 1153006725885853704) (lf 132507057627309) (lf 132507057627309)))) (node (node (node (lf 1597579) (lf 13724936101522781667380) (lf 1130512369127571492) (lf 1597579)) (node (lf 10773348923200854310916) (lf 3375485) (lf 7231862345302922264590) (lf 10773348923200854310916)) (node (lf 1630403) (lf 100065759117336) (lf 9076861061328427384936) (lf 1630403)) (node (lf 761883) (lf 8855446060660679245876) (lf 761883) (lf 761883))) (node (node (lf 13624270987) (lf 141304358953199) (lf 1153059506604736582) (lf 13624270987)) (node (lf 130303739076749) (lf 13087506460) (lf 9445840929321540042766) (lf 130303739076749)) (node (lf 119311039013061) (lf 9298059818845317169180) (lf 119311039013061) (lf 119311039013061)) (node (lf 123709890961617) (lf 138551351017536) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 99516339626131) (lf 3293463) (lf 7231799291609604079624) (lf 99516339626131)) (node (lf 9002857885867424759972) (lf 12080144436) (lf 7305739406784581795878) (lf 9002857885867424759972)) (node (lf 44535523156041) (lf 13690830878) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577798375) (lf 138552827412566) (lf 16577798375) (lf 16577798375))) (node (node (lf 101715094462613) (lf 3391821) (lf 9003056017858387312648) (lf 101715094462613)) (node (lf 1548443) (lf 1080981571400237142) (lf 8781623064364780814404) (lf 1548443)) (node (lf 9003002018649834406036) (lf 98967723868206) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 61030076637231) (lf 1130534357749841932) (lf 61030076637231) (lf 61030076637231)))) (node (node (node (lf 11074084997) (lf 13798732086116386390102) (lf 1130512369261789222) (lf 11074084997)) (node (lf 11745419399) (lf 89620398456856) (lf 9445480641351349747726) (lf 11745419399)) (node (lf 8412670170696942895236) (lf 1134990677303214104) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056403) (lf 112162400469046) (lf 2056403) (lf 2056403))) (node (node (lf 774704907278172292) (lf 70926889525313) (lf 1130537661385048152) (lf 774704907278172292)) (node (lf 16040452263) (lf 112155286855710) (lf 7674593214670058078230) (lf 16040452263)) (node (lf 1663051) (lf 819749693805658142) (lf 1663051) (lf 1663051)) (node (lf 1892581) (lf 9371954905720602493000) (lf 1892581) (lf 1892581))) (node (node (lf 7822230220957885309060) (lf 3162407) (lf 9445471630853560107016) (lf 7822230220957885309060)) (node (lf 135802102669491) (lf 1008913531800387648) (lf 8707800042780114944038) (lf 135802102669491)) (node (lf 6510223433) (lf 1144037459110920222) (lf 6510223433) (lf 6510223433)) (node (lf 1621357445551784008) (lf 1130480481410842632) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 237595) (lf 3424599) (lf 8781289767206029213708) (lf 237595)) (node (lf 4362575901) (lf 1144046259834699888) (lf 9002947965552190685254) (lf 4362575901)) (node (lf 119311441748119) (lf 7896107279136445759534) (lf 119311441748119) (lf 119311441748119)) (node (lf 70926084202605) (lf 1130531059349127182) (lf 70926084202605) (lf 70926084202605)))) (node (node (node (lf 2617434119) (lf 9372058511608756486326) (lf 1130533261190987832) (lf 2617434119)) (node (lf 1351817) (lf 1008913529116033048) (lf 9002893891570336563214) (lf 1351817)) (node (lf 44535120453701) (lf 783712100156686364) (lf 44535120453701) (lf 44535120453701)) (node (lf 15101305037) (lf 9298239977124063477814) (lf 15101305037) (lf 15101305037))) (node (node (lf 11678113930) (lf 1157564759124213952) (lf 1108015261108060268) (lf 11678113930)) (node (lf 1974465) (lf 138546787147806) (lf 8707800033984021921814) (lf 1974465)) (node (lf 100344827939109294114897932) (lf 1135002771930857502) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315726437) (lf 131955086458956) (lf 7315726437) (lf 7315726437))) (node (node (lf 100615582834823) (lf 3522863) (lf 9002839845076273135624) (lf 100615582834823)) (node (lf 35737953558581) (lf 1135017070347386952) (lf 7969930289725995352120) (lf 35737953558581)) (node (lf 16309199059) (lf 8855256905078282829868) (lf 16309199059) (lf 16309199059)) (node (lf 9224444023324234301610) (lf 891797947497889800) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2080563215) (lf 3408225) (lf 7969876222341210996748) (lf 2080563215)) (node (lf 16980091037) (lf 9297861658262689251352) (lf 9445795924111591833670) (lf 16980091037)) (node (lf 9076798002144061472918) (lf 9298167915131978907694) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16175194349) (lf 1130504671472320532) (lf 16175194349) (lf 16175194349))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16443662547) (lf 1130531059885998102) (lf 77978150488493595035746308)) (node (lf 794649) (lf 3539313) (lf 9445804899425009385484) (lf 794649)) (node (lf 11806492703664705601592) (lf 783709903281045528) (lf 9076870055333542608976) (lf 11806492703664705601592)) (node (lf 119311441666201) (lf 109963242962996) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 110511187370119) (lf 9445872513900345131228) (lf 1153059506470518852) (lf 110511187370119)) (node (lf 59926403915789) (lf 85767142006812) (lf 9076770939857856561166) (lf 59926403915789)) (node (lf 99135164195684672269221896) (lf 98966515908636) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15101321431) (lf 8855392024062220468288) (lf 15101321431) (lf 15101321431))) (node (node (lf 14161207443) (lf 3293449) (lf 7231763262812585050120) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 963865983540813870) (lf 9445624768634053771300) (lf 93091568025198314593337364)) (node (lf 44535523106831) (lf 1080969471201902622) (lf 44535523106831) (lf 44535523106831)) (node (lf 1892455) (lf 117661971955796) (lf 1892455) (lf 1892455))) (node (node (lf 48932092846103) (lf 3260741) (lf 8560226073697495678984) (lf 48932092846103)) (node (lf 516157) (lf 138546787237955) (lf 9002902928456405270596) (lf 516157)) (node (lf 119311307530389) (lf 1080958476085739564) (lf 119311307530389) (lf 119311307530389)) (node (lf 9298240007368016167084) (lf 1130484879725854732) (lf 9298240007368016167084) (lf 9298240007368016167084)))) (node (node (node (lf 872488965) (lf 139104664461493) (lf 1130517866685792292) (lf 872488965)) (node (lf 15369347237) (lf 3473789) (lf 8560027918612425900046) (lf 15369347237)) (node (lf 46734412161093) (lf 105563317338136) (lf 9445804952201567518828) (lf 46734412161093)) (node (lf 680011) (lf 131953475846196) (lf 680011) (lf 680011))) (node (node (lf 3020005387) (lf 9445881521099734106334) (lf 1130531063778312272) (lf 3020005387)) (node (lf 61027123585063) (lf 1144003926019784732) (lf 7674728321559367811092) (lf 61027123585063)) (node (lf 119310502109321) (lf 1080949679992717340) (lf 119310502109321) (lf 119310502109321)) (node (lf 9445746397716005191888) (lf 9298077857433082495048) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 99516339658901) (lf 3359007) (lf 8781325793804024987656) (lf 99516339658901)) (node (lf 9002857885867424645268) (lf 1080971125167358006) (lf 7969876236634862157862) (lf 9002857885867424645268)) (node (lf 62127843434569) (lf 131948912164894) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040911047) (lf 9372026976508780085344) (lf 16040911047) (lf 16040911047))) (node (node (lf 119309428007063) (lf 3539277) (lf 9003074032256896827400) (lf 119309428007063)) (node (lf 1564827) (lf 1144031961552699459) (lf 8707908145663846449220) (lf 1564827)) (node (lf 1761367) (lf 8264961095818015064110) (lf 1761367) (lf 1761367)) (node (lf 140203907735783) (lf 1130484879860072462) (lf 140203907735783) (lf 140203907735783)))) (node (node (node (lf 13221601413) (lf 13798732086115580952630) (lf 1062940781927301158) (lf 13221601413)) (node (lf 100617059360903) (lf 810731500307120152) (lf 7969822180245194080270) (lf 100617059360903)) (node (lf 98531217821735768226848834) (lf 9298113859841822457880) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9224371956932425629850) (lf 12214452278) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 7527046286980775231620) (lf 141304359002353) (lf 1062977065811017832) (lf 7527046286980775231620)) (node (lf 131403384938639) (lf 13086867486) (lf 8781478923887937257494) (lf 131403384938639)) (node (lf 15772246155) (lf 963864884028997662) (lf 15772246155) (lf 15772246155)) (node (lf 1876131) (lf 139651399532616) (lf 1876131) (lf 1876131))) (node (node (lf 47832447000599) (lf 3309863) (lf 7674593206973476683784) (lf 47832447000599)) (node (lf 135802102669479) (lf 13087801408) (lf 9445669805729839185958) (lf 135802102669479)) (node (lf 132505178579145) (lf 16912449566) (lf 132505178579145) (lf 132505178579145)) (node (lf 15638241481) (lf 698139315229851656) (lf 15638241481) (lf 15638241481))) (node (node (lf 1269907) (lf 3178841) (lf 7969732107153134878732) (lf 1269907)) (node (lf 4094009373) (lf 17046986878) (lf 8707836089169320017990) (lf 4094009373)) (node (lf 119311441649815) (lf 963865983540903982) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926084202577) (lf 1071941932995690510) (lf 70926084202577) (lf 70926084202577)))) (node (node (node (lf 10134560903) (lf 1007731) (lf 1153059505665212472) (lf 10134560903)) (node (lf 1908873) (lf 10201096216) (lf 8560181040999756775438) (lf 1908873)) (node (lf 48933703852103) (lf 1080949679992324124) (lf 48933703852103) (lf 48933703852103)) (node (lf 16980353237) (lf 9372080996614564446262) (lf 16980353237) (lf 16980353237))) (node (node (lf 122893) (lf 3162371) (lf 1130537662861443182) (lf 122893)) (node (lf 7717953587) (lf 139651063988254) (lf 8781623039076013375510) (lf 7717953587)) (node (lf 112713566560397) (lf 1008905279020367902) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693637) (lf 9372081008709192351820) (lf 7315693637) (lf 7315693637))) (node (node (lf 819738705199775878) (lf 3178809) (lf 7969876220142187741192) (lf 819738705199775878)) (node (lf 11511056563710617616408) (lf 954875276826345539) (lf 9002947957855609290808) (lf 11511056563710617616408)) (node (lf 8929188018558074372242) (lf 864785691690139692) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727060930637) (lf 972862740790706184) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 253981) (lf 3195235) (lf 8560181039900245147660) (lf 253981)) (node (lf 4362592287) (lf 819738698689265688) (lf 8560262142076933308496) (lf 4362592287)) (node (lf 48934106603593) (lf 139649654702126) (lf 48934106603593) (lf 48934106603593)) (node (lf 17248952559) (lf 1130522263658627092) (lf 17248952559) (lf 17248952559))))) (node (node (node (node (lf 1335429) (lf 16309182643) (lf 1130537656955863062) (lf 1335429)) (node (lf 319523) (lf 3342709) (lf 6124994650483552600078) (lf 319523)) (node (lf 17248559289) (lf 9297942723055982067736) (lf 8707908156658962727000) (lf 17248559289)) (node (lf 123709622395033) (lf 954862082686828596) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 13490004101) (lf 2089087) (lf 1044943975603830854) (lf 13490004101)) (node (lf 11611234445) (lf 963856087936163868) (lf 9003074035555431710734) (lf 11611234445)) (node (lf 128106595147973) (lf 864776895597117468) (lf 128106595147973) (lf 128106595147973)) (node (lf 1843297) (lf 117660629778496) (lf 1843297) (lf 1843297))) (node (node (lf 46731190542357) (lf 3457297) (lf 8781289765007005958152) (lf 46731190542357)) (node (lf 134702322573461) (lf 1135002771931029550) (lf 8781587017975575740452) (lf 134702322573461)) (node (lf 61028197523471) (lf 109956397858846) (lf 61028197523471) (lf 61028197523471)) (node (lf 7047274535) (lf 9298239993616737894484) (lf 7047274535) (lf 7047274535))) (node (node (lf 31337759285257) (lf 3211591) (lf 9076734907762302648328) (lf 31337759285257)) (node (lf 516147) (lf 139651063988302) (lf 8560226106682844512324) (lf 516147)) (node (lf 134704738771141) (lf 8855446056262632734764) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298240007367613317292) (lf 1130512367516958732) (lf 9298240007367613317292) (lf 9298240007367613317292)))) (node (node (node (lf 1409392645) (lf 1135041812513980596) (lf 1130533259848810532) (lf 1409392645)) (node (lf 1368103) (lf 3383707) (lf 9445471634152094990350) (lf 1368103)) (node (lf 117111747322053) (lf 109961363914776) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810635) (lf 105565330604086) (lf 1810635) (lf 1810635))) (node (node (lf 5167751181) (lf 2105473) (lf 1130537660848177232) (lf 5167751181)) (node (lf 11142328842320922066958) (lf 95668450738206) (lf 7969930269934786052116) (lf 11142328842320922066958)) (node (lf 128107132035209) (lf 8855401011470265925660) (lf 128107132035209) (lf 128107132035209)) (node (lf 1153045214564909264) (lf 13422411848) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 117110136316053) (lf 3490079) (lf 6125057697579801018376) (lf 117110136316053)) (node (lf 31339772698647) (lf 900825483422752832) (lf 9445615762534310641702) (lf 31339772698647)) (node (lf 7583965263) (lf 1008922871206674462) (lf 7583965263) (lf 7583965263)) (node (lf 15503777959) (lf 138554572243056) (lf 15503777959) (lf 15503777959))) (node (node (lf 119309428007049) (lf 3490127) (lf 9445804897225986129928) (lf 119309428007049)) (node (lf 2056371) (lf 15033983072) (lf 9445795923012080205892) (lf 2056371)) (node (lf 65426781003799) (lf 7527136368864564609070) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144046262788374758) (lf 882783600545136654) (lf 1144046262788374758) (lf 1144046262788374758)))) (node (node (node (lf 1105927) (lf 140204310323415) (lf 1130538757541249062) (lf 1105927)) (node (lf 11208532105) (lf 878307490654584856) (lf 9076626824669780443150) (lf 11208532105)) (node (lf 127008023060679) (lf 9298167903037351002136) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389402717) (lf 9298113876334496874550) (lf 8389402717) (lf 8389402717))) (node (node (lf 3154239495) (lf 141304358904001) (lf 1130538761970434152) (lf 3154239495)) (node (lf 12953444525) (lf 123158389325854) (lf 8560172038198548529174) (lf 12953444525)) (node (lf 42336231399437) (lf 1135001672419213342) (lf 42336231399437) (lf 42336231399437)) (node (lf 1892515) (lf 13690847308) (lf 1892515) (lf 1892515))) (node (node (lf 47832447049751) (lf 3440941) (lf 9076545756577952743432) (lf 47832447049751)) (node (lf 135801968320663) (lf 918844280247222339) (lf 7674728341350577111096) (lf 135801968320663)) (node (lf 131955422757064) (lf 95669054717996) (lf 131955422757064) (lf 131955422757064)) (node (lf 7449976939) (lf 738675560167014408) (lf 7449976939) (lf 7449976939))) (node (node (lf 85837127663780156267462668) (lf 3359067) (lf 7969741114352389636108) (lf 85837127663780156267462668)) (node (lf 12953559213) (lf 1144052856904466556) (lf 9445705852119044259910) (lf 12953559213)) (node (lf 135804116164759) (lf 1135002771931119662) (lf 135804116164759) (lf 135804116164759)) (node (lf 70926084153425) (lf 1130538755930636302) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 11208351879) (lf 2056427) (lf 1130517868833275972) (lf 11208351879)) (node (lf 3154485291) (lf 85766403506204) (lf 9445624756539425865742) (lf 3154485291)) (node (lf 48933166964745) (lf 8264916049926136627228) (lf 48933166964745) (lf 48933166964745)) (node (lf 16980353181) (lf 8265060184905422045248) (lf 16980353181) (lf 16980353181))) (node (node (lf 663567) (lf 3285391) (lf 1153055655428358260) (lf 663567)) (node (lf 12282388627) (lf 1080958479508570156) (lf 7231871364596804927524) (lf 12282388627)) (node (lf 114912724033677) (lf 864791188308672542) (lf 114912724033677) (lf 114912724033677)) (node (lf 6778560549) (lf 1144031961552699470) (lf 6778560549) (lf 6778560549))) (node (node (lf 963870386017198214) (lf 3359035) (lf 9002893888271801679880) (lf 963870386017198214)) (node (lf 1405158271937314840) (lf 13690830915) (lf 8707908139066776682552) (lf 1405158271937314840)) (node (lf 64327403610181) (lf 9298023798844391161900) (lf 64327403610181) (lf 64327403610181)) (node (lf 110016382146554406048989228) (lf 1062934733338279944) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 4362330137) (lf 3211625) (lf 8560226075896518934540) (lf 4362330137)) (node (lf 8523341879) (lf 1008889885857398808) (lf 9076770976141740277840) (lf 8523341879)) (node (lf 53332287332425) (lf 8264961099116549947444) (lf 53332287332425) (lf 53332287332425)) (node (lf 16175177961) (lf 1130534358286712852) (lf 16175177961) (lf 16175177961))))) (node (node (node (node (lf 1335431) (lf 68727329415221) (lf 1130504672546062372) (lf 1335431)) (node (lf 1400995) (lf 3342711) (lf 9076473702282449567758) (lf 1400995)) (node (lf 581699) (lf 810731501045317656) (lf 9445777919608686968920) (lf 581699)) (node (lf 1008925627771322520) (lf 8855392017465150701620) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 1006739467) (lf 115457138711704186634747966) (lf 1130534361642156102) (lf 1006739467)) (node (lf 15906218149) (lf 1080949679992627228) (lf 9076870019049658892302) (lf 15906218149)) (node (lf 114912455614601) (lf 900805692616146972) (lf 114912455614601) (lf 114912455614601)) (node (lf 106390194929471084095537232) (lf 9371954901322555981888) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 83418980840614172431630340) (lf 3277077) (lf 6789068426640514777096) (lf 83418980840614172431630340)) (node (lf 103915996881045) (lf 954870335466537012) (lf 8560262117887677497380) (lf 103915996881045)) (node (lf 100949364644900102929465358) (lf 954875276826345502) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986798663) (lf 9372081013107238862932) (lf 7986798663) (lf 7986798663))) (node (node (lf 5972893705) (lf 3375433) (lf 8781623031379431981064) (lf 5972893705)) (node (lf 94905178124558540946620442) (lf 14227767363) (lf 9076734940747651481668) (lf 94905178124558540946620442)) (node (lf 121510330671253) (lf 9372026947921477763116) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826572574799) (lf 1130522263121756172) (lf 69826572574799) (lf 69826572574799)))) (node (node (node (lf 4630683653) (lf 1135041811574325428) (lf 1153059504323035172) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 3539327) (lf 8707610878401625505806) (lf 10847144907794593103878)) (node (lf 117111747289221) (lf 9298077831044803428376) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827019) (lf 109963377180726) (lf 1827019) (lf 1827019))) (node (node (lf 112711552835723) (lf 70927023743073) (lf 1130531064315183192) (lf 112711552835723)) (node (lf 11745452175) (lf 105564055535646) (lf 7674584207470803320854) (lf 11745452175)) (node (lf 8560226109437932765320) (lf 9298239962830412316700) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 827427) (lf 116561655005256) (lf 827427) (lf 827427))) (node (node (lf 7822122132367603810436) (lf 3227941) (lf 7969732104954111623176) (lf 7822122132367603810436)) (node (lf 65424633258007) (lf 107215269249088) (lf 9002902911963730853926) (lf 65424633258007)) (node (lf 62128917192781) (lf 14362001438) (lf 62128917192781) (lf 62128917192781)) (node (lf 1621357445551800420) (lf 137997836312584) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 7969822186296669536392) (lf 3424597) (lf 6789041407241773760524) (lf 7969822186296669536392)) (node (lf 9224227824150015983770) (lf 16107724912) (lf 7969930297422576746566) (lf 9224227824150015983770)) (node (lf 103367511432038939215151126) (lf 8855301942174068244526) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1144046262788341934) (lf 936826796073680910) (lf 1144046262788341934) (lf 1144046262788341934)))) (node (node (node (lf 4764803079) (lf 1144050111280365750) (lf 1130517868027969592) (lf 4764803079)) (node (lf 12416508041) (lf 83568118751256) (lf 7969876223440722624526) (lf 12416508041)) (node (lf 1035937878814244998) (lf 9372026936926361485336) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8389369933) (lf 123157516910646) (lf 8389369933) (lf 8389369933))) (node (node (lf 43433863667727) (lf 141304224555201) (lf 1130534364192292972) (lf 43433863667727)) (node (lf 16174817455) (lf 1335326) (lf 7969885235038023893014) (lf 16174817455)) (node (lf 100344827939109294114947140) (lf 963865983540641822) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1990851) (lf 117661435084876) (lf 1990851) (lf 1990851))) (node (node (lf 84023517546404981246148614) (lf 3359023) (lf 7674674271766769500168) (lf 84023517546404981246148614)) (node (lf 9076626847213796245654) (lf 963880284506996808) (lf 7674737348549831868472) (lf 9076626847213796245654)) (node (lf 1728595) (lf 98967589650476) (lf 1728595) (lf 1728595)) (node (lf 15906726059) (lf 828747552714588168) (lf 15906726059) (lf 15906726059))) (node (node (lf 990878240020267148) (lf 3490139) (lf 7969822179145682452492) (lf 990878240020267148)) (node (lf 12685058205) (lf 7084252369413516525592) (lf 9076843028238220197958) (lf 12685058205)) (node (lf 9076798002144061571270) (lf 117659421818926) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13577380161132188991568) (lf 698140415546802196) (lf 13577380161132188991568) (lf 13577380161132188991568)))) (node (node (node (lf 13356032135) (lf 114852675792889672658419772) (lf 1130531062973005892) (lf 13356032135)) (node (lf 11745468587) (lf 783715955829489692) (lf 8781587005880947834894) (lf 11745468587)) (node (lf 44535120437257) (lf 783712102304301084) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523620447) (lf 9371864829330008408128) (lf 8523620447) (lf 8523620447))) (node (node (lf 663561) (lf 3416479) (lf 8707493781512778776584) (lf 663561)) (node (lf 31339638579237) (lf 1135001672419401772) (lf 7305793448880598712356) (lf 31339638579237)) (node (lf 130305886822541) (lf 12214255646) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638241445) (lf 1144037459110920270) (lf 15638241445) (lf 15638241445))) (node (node (lf 13745439023113) (lf 3522875) (lf 7969885227341442498568) (lf 13745439023113)) (node (lf 12953526455) (lf 1144026463994478659) (lf 9076861034940148318264) (lf 12953526455)) (node (lf 64327135043605) (lf 9371846803936382615596) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104127639725) (lf 1098963530357309448) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 6510092319) (lf 3244397) (lf 8707836057283482812428) (lf 6510092319)) (node (lf 12953575607) (lf 1143997876691779608) (lf 9003056057440805912656) (lf 12953575607)) (node (lf 12691760790363645214744) (lf 9371765743541136310324) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 141303419314385) (lf 1153059503249293332) (lf 141303419314385) (lf 141303419314385)))))) (node (node (node (node (node (lf 548869) (lf 7986913395) (lf 1130512368188047382) (lf 548869)) (node (lf 794653) (lf 3457393) (lf 9003074034455920082956) (lf 794653)) (node (lf 17114325167) (lf 9297933715856727310360) (lf 9076861048134287851600) (lf 17114325167)) (node (lf 119311441764505) (lf 7896107282434980642868) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 4899151881) (lf 141304224719037) (lf 1107993268392067099) (lf 4899151881)) (node (lf 1417261) (lf 900827138327379996) (lf 8707836058382994440206) (lf 1417261)) (node (lf 48933703852041) (lf 6715425576528734748700) (lf 48933703852041) (lf 48933703852041)) (node (lf 8523604047) (lf 1135012667535769664) (lf 8523604047) (lf 8523604047))) (node (node (lf 10134659219) (lf 3178761) (lf 6051171642093026263048) (lf 10134659219)) (node (lf 64325255864341) (lf 918829986596020270) (lf 7674737337554715590692) (lf 64325255864341)) (node (lf 8707854107422429315212) (lf 105558351282206) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443547813) (lf 17046683726) (lf 16443547813) (lf 16443547813))) (node (node (lf 5972893719) (lf 3547567) (lf 9076689871766028861448) (lf 5972893719)) (node (lf 12416622745) (lf 131954482479182) (lf 8560181070686570725444) (lf 12416622745)) (node (lf 102762974726246480931749908) (lf 9371864818334892130348) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104127590605) (lf 1153059502443986952) (lf 139104127590605) (lf 139104127590605)))) (node (node (node (lf 1597587) (lf 13724904574675183108148) (lf 936838887815544859) (lf 1597587)) (node (lf 10773348927598900822020) (lf 3391869) (lf 7305649321597894688782) (lf 10773348927598900822020)) (node (lf 1663171) (lf 7527136356769936703512) (lf 9445840978799563292776) (lf 1663171)) (node (lf 778323) (lf 123157382692916) (lf 778323) (lf 778323))) (node (node (lf 13624500363) (lf 141304358953183) (lf 972891879123910736) (lf 13624500363)) (node (lf 8707709974640019669132) (lf 1134996726765027356) (lf 7674584206371291693076) (lf 8707709974640019669132)) (node (lf 128107132035269) (lf 8855355975473992138780) (lf 128107132035269) (lf 128107132035269)) (node (lf 141302345474265) (lf 139650862661696) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 117108525670547) (lf 3326231) (lf 7305586267904576503816) (lf 117108525670547)) (node (lf 9002857885867424759956) (lf 13087703092) (lf 7674674288259443916838) (lf 9002857885867424759956)) (node (lf 53331750412365) (lf 1135019264605519902) (lf 53331750412365) (lf 53331750412365)) (node (lf 15638257863) (lf 139652339056726) (lf 15638257863) (lf 15638257863))) (node (node (lf 119307280507029) (lf 3440973) (lf 9076842994153359736840) (lf 119307280507029)) (node (lf 2056381) (lf 14362001475) (lf 9002983993249698086980) (lf 2056381)) (node (lf 9002984002601856041108) (lf 7379517380278345973806) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826438094895) (lf 1130537656284774412) (lf 69826438094895) (lf 69826438094895)))) (node (node (node (lf 13221568645) (lf 13798732086116386390070) (lf 1130517866820010022) (lf 13221568645)) (node (lf 12282290311) (lf 83567380250648) (lf 7231952417295469838350) (lf 12282290311)) (node (lf 8412670172895966150788) (lf 1143997876692172824) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1728667) (lf 9298077847537477845046) (lf 1728667) (lf 1728667))) (node (node (lf 918820095354028164) (lf 70926889394241) (lf 1130538760896692312) (lf 918820095354028164)) (node (lf 12819226767) (lf 112163272884254) (lf 9445480645749396258838) (lf 12819226767)) (node (lf 5302231115) (lf 864785690750451742) (lf 5302231115) (lf 5302231115)) (node (lf 1925349) (lf 131954818023496) (lf 1925349) (lf 1925349))) (node (node (lf 1237015) (lf 3211559) (lf 6789149491433807593480) (lf 1237015)) (node (lf 105015777091735) (lf 1080969471201927232) (lf 8781587019075087368230) (lf 105015777091735)) (node (lf 7583965257) (lf 16107044894) (lf 7583965257) (lf 7583965257)) (node (lf 132506789404873) (lf 639585915689353224) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 253979) (lf 3473751) (lf 7674521151578461880332) (lf 253979)) (node (lf 8389140541) (lf 16912769148) (lf 9076734941847163109446) (lf 8389140541)) (node (lf 122610110881991) (lf 109962840309806) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129856946257) (lf 1062934733740933134) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 4764917767) (lf 2056315) (lf 1130534360702631992) (lf 4764917767)) (node (lf 1908901) (lf 1080953530968047640) (lf 9445615749340171108366) (lf 1908901)) (node (lf 48933166964805) (lf 864776894657314844) (lf 48933166964805) (lf 48933166964805)) (node (lf 16980386013) (lf 9372026953419035902006) (lf 16980386013) (lf 16980386013))) (node (node (lf 11678113926) (lf 9482770506746634698944) (lf 1108015258960576620) (lf 11678113926)) (node (lf 131954281660588) (lf 138551552344094) (lf 8781587010278994346006) (lf 131954281660588)) (node (lf 114912724082885) (lf 1144009971319816222) (lf 114912724082885) (lf 114912724082885)) (node (lf 7852597349) (lf 9372026965513663807564) (lf 7852597349) (lf 7852597349))) (node (node (lf 118207768879239) (lf 3375413) (lf 9445561702846107680776) (lf 118207768879239)) (node (lf 31339772813337) (lf 1144024264971190339) (lf 8560226100085774745656) (lf 31339772813337)) (node (lf 14295916691) (lf 100067101294636) (lf 14295916691) (lf 14295916691)) (node (lf 1941613) (lf 1130512367248523272) (lf 1941613) (lf 1941613))) (node (node (lf 6375596055) (lf 3490145) (lf 8560172032700990390284) (lf 6375596055)) (node (lf 1564735) (lf 9371648634557661675544) (lf 9445804931310846591046) (lf 1564735)) (node (lf 9076798001593970114710) (lf 9371954891426951331886) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303419363561) (lf 1130511268542185492) (lf 141303419363561) (lf 141303419363561))))) (node (node (node (node (lf 1106053) (lf 16443662515) (lf 1062934734277804054) (lf 1106053)) (node (lf 6510092313) (lf 3424627) (lf 6051198666989325418510) (lf 6510092313)) (node (lf 12953575609) (lf 8264925054926368129048) (lf 9445804936808404729936) (lf 12953575609)) (node (lf 123709622493385) (lf 8855355988668131672116) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 13490004103) (lf 9445872513900345000124) (lf 1130517868967493702) (lf 13490004103)) (node (lf 11068316684945203691532) (lf 107212853329948) (lf 9445705821332718682126) (lf 11068316684945203691532)) (node (lf 99135754527523827993837576) (lf 7379517370382741323804) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 17114603743) (lf 116561118134336) (lf 17114603743) (lf 17114603743))) (node (node (lf 7748434236364146507923) (lf 3326217) (lf 7305550239107557474312) (lf 7748434236364146507923)) (node (lf 93091568025196665124454420) (lf 1008901984982138926) (lf 7969930278730879074340) (lf 93091568025196665124454420)) (node (lf 61028331806735) (lf 12885426206) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449944167) (lf 123159530176596) (lf 7449944167) (lf 7449944167))) (node (node (lf 1677893641) (lf 3293509) (lf 8707800026287440527368) (lf 1677893641)) (node (lf 499755) (lf 138551552344142) (lf 9076689904751377694788) (lf 499755)) (node (lf 134704470319301) (lf 11543363628) (lf 134704470319301) (lf 134704470319301)) (node (lf 8855504637150434525356) (lf 1130494775330652172) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 1409359877) (lf 139104664330421) (lf 1130522264732368932) (lf 1409359877)) (node (lf 12148056197) (lf 3506557) (lf 8781388847497343172622) (lf 12148056197)) (node (lf 97926681079912863791333380) (lf 9371810764144247308312) (lf 9076897092324469669996) (lf 97926681079912863791333380)) (node (lf 104576584825608356753915930) (lf 9298239976024551850036) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 5167489035) (lf 9445881521099733975230) (lf 1062963871671484496) (lf 5167489035)) (node (lf 61026049777679) (lf 1144000075715338268) (lf 7674737328758622568468) (lf 61026049777679)) (node (lf 128106595131529) (lf 10469621788) (lf 128106595131529) (lf 128106595131529)) (node (lf 1013431976714764496) (lf 954873077803106376) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 117108525703317) (lf 3408159) (lf 9002686722688942260232) (lf 117108525703317)) (node (lf 1499191) (lf 12214362166) (lf 8707745999584586399782) (lf 1499191)) (node (lf 5436465225) (lf 639006) (lf 5436465225) (lf 5436465225)) (node (lf 16040911015) (lf 138553498501216) (lf 16040911015) (lf 16040911015))) (node (node (lf 101715094446217) (lf 3359055) (lf 9076861008551869251592) (lf 101715094446217)) (node (lf 2056383) (lf 1080987066810892384) (lf 9003056050843736145988) (lf 2056383)) (node (lf 65426915254343) (lf 8855256906177794457646) (lf 65426915254343) (lf 65426915254343)) (node (lf 140203907735727) (lf 1130494775464869902) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 11074183301) (lf 113039213249465437307715638) (lf 1130533259983028262) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 819744752580083736) (lf 8560117990604973473806) (lf 8486322024707295297670)) (node (lf 98530627489893313900199942) (lf 117657945423896) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1810525) (lf 1135007169977630774) (lf 1810525) (lf 1810525))) (node (node (lf 918828892453707908) (lf 141304359002337) (lf 1130533264412213352) (lf 918828892453707908)) (node (lf 131404458745999) (lf 116561319460894) (lf 7305793441184017317910) (lf 131404458745999)) (node (lf 1053954476615417994) (lf 1008900880973791262) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1925351) (lf 9372081006510169096264) (lf 1925351) (lf 1925351))) (node (node (lf 47830836371475) (lf 3326247) (lf 7969741112153366380552) (lf 47830836371475)) (node (lf 135802102669463) (lf 1135012667535679552) (lf 8560262118987189125158) (lf 135802102669463)) (node (lf 132506252353741) (lf 17046683678) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175145161) (lf 1130484879457419272) (lf 16175145161) (lf 16175145161))) (node (node (lf 1269899) (lf 3211609) (lf 6789149493632830849036) (lf 1269899)) (node (lf 8389107757) (lf 17046683715) (lf 8781623065464292442182) (lf 8389107757)) (node (lf 135804250415255) (lf 1008901980485697582) (lf 135804250415255) (lf 135804250415255)) (node (lf 70926084186217) (lf 1071934784895041550) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 11208302727) (lf 2072827) (lf 891820488761327684) (lf 11208302727)) (node (lf 15637880969) (lf 13087473688) (lf 8781541969884674048014) (lf 15637880969)) (node (lf 57729796874311) (lf 10469228572) (lf 57729796874311) (lf 57729796874311)) (node (lf 14832803997) (lf 109964048269376) (lf 14832803997) (lf 14832803997))) (node (node (lf 5435940877) (lf 3187075) (lf 1130538762373087342) (lf 5435940877)) (node (lf 12282405043) (lf 783720904101576748) (lf 9445777883324803252246) (lf 12282405043)) (node (lf 130305886871693) (lf 1080962874132037662) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315693605) (lf 1080980466318344270) (lf 7315693605) (lf 7315693605))) (node (node (lf 963853893275631750) (lf 3211577) (lf 8560172030501967134728) (lf 963853893275631750)) (node (lf 1405158271937331252) (lf 963882476215304259) (lf 9076734934150581715000) (lf 1405158271937331252)) (node (lf 1744981) (lf 7822284272944942678060) (lf 1744981) (lf 1744981)) (node (lf 68727060930605) (lf 1130522262853320712) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 4362330141) (lf 3309923) (lf 8707754992490189996044) (lf 4362330141)) (node (lf 8523358271) (lf 864774695634059288) (lf 8707836094666878156880) (lf 8523358271)) (node (lf 48934106603545) (lf 9372080992216517935150) (lf 48934106603545) (lf 48934106603545)) (node (lf 16175194321) (lf 1130531059751780372) (lf 16175194321) (lf 16175194321))))) (node (node (node (node (lf 1597573) (lf 9224480056519836713138) (lf 1130538756467507222) (lf 1597573)) (node (lf 352291) (lf 3162487) (lf 6789077437138304417806) (lf 352291)) (node (lf 1153027620231151800) (lf 9371729699350954491928) (lf 8781695132953935151192) (lf 1153027620231151800)) (node (lf 1008925627905638600) (lf 1008905279020580916) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 13490135177) (lf 70927023792239) (lf 1130531063107223622) (lf 13490135177)) (node (lf 95119232770189) (lf 1008895937198424092) (lf 9076861011850404134926) (lf 95119232770189)) (node (lf 110514274869385) (lf 8265006121918684200988) (lf 110514274869385) (lf 110514274869385)) (node (lf 70925010280529) (lf 8855446067257749012544) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 46732801155093) (lf 3522833) (lf 9002650693891923230728) (lf 46732801155093)) (node (lf 103916265447573) (lf 1144009973803499566) (lf 9002947946860493013028) (lf 103916265447573)) (node (lf 100949364644900102929465414) (lf 963880277192015902) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986864231) (lf 9372026969911710318676) (lf 7986864231) (lf 7986864231))) (node (node (lf 48929945329673) (lf 3260743) (lf 9445669789237164769288) (lf 48929945329673)) (node (lf 516139) (lf 963886881576763476) (lf 8707800059272789360708) (lf 516139)) (node (lf 119311307415701) (lf 123156845821996) (lf 119311307415701) (lf 119311307415701)) (node (lf 1957999) (lf 936833944040112140) (lf 1957999) (lf 1957999)))) (node (node (node (lf 2483134469) (lf 1135041812513849524) (lf 1130534359360454692) (lf 2483134469)) (node (lf 30239724199943) (lf 3408255) (lf 6789149494732342476814) (lf 30239724199943)) (node (lf 112713432342661) (lf 7822338305145354944536) (lf 112713432342661) (lf 112713432342661)) (node (lf 2056413) (lf 7822320307239519846454) (lf 2056413) (lf 2056413))) (node (node (lf 42334217805837) (lf 70927023841393) (lf 1130538760359821392) (lf 42334217805837)) (node (lf 11142328850567594852366) (lf 107214061027358) (lf 8560226080294565445652) (lf 11142328850567594852366)) (node (lf 128107668906121) (lf 117658213859356) (lf 128107668906121) (lf 128107668906121)) (node (lf 1153045214430691536) (lf 1135017065582280776) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 99516339626117) (lf 3522847) (lf 7231862342004387381256) (lf 99516339626117)) (node (lf 65424767508519) (lf 918839882200670272) (lf 7674737338654227218470) (lf 65424767508519)) (node (lf 53331750395977) (lf 1080980466318344222) (lf 53331750395977) (lf 53331750395977)) (node (lf 9076870068535266164902) (lf 139654083887216) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 828746454143238280) (lf 3539279) (lf 9445831918823750402056) (lf 828746454143238280)) (node (lf 1400987) (lf 1144037461594194016) (lf 9076870048736472842308) (lf 1400987)) (node (lf 65426780905495) (lf 864786791201767470) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372026984762366017710) (lf 1130511268139532302) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 1006706695) (lf 140204310192311) (lf 1153059504457252902) (lf 1006706695)) (node (lf 1515687) (lf 900827138058944536) (lf 9445561706144642564110) (lf 1515687)) (node (lf 118210990497927) (lf 9371954879332323426328) (lf 118210990497927) (lf 118210990497927)) (node (lf 6241820749) (lf 8855401025763917086774) (lf 6241820749) (lf 6241820749))) (node (node (lf 3154370575) (lf 141304358772929) (lf 1153049058358591592) (lf 3154370575)) (node (lf 16174669997) (lf 131952334995486) (lf 8707745990788493377558) (lf 16174669997)) (node (lf 59928820162629) (lf 819750793317302302) (lf 59928820162629) (lf 59928820162629)) (node (lf 1990891) (lf 8265096220299510841420) (lf 1990891) (lf 1990891))) (node (node (lf 84022336846697872777953286) (lf 3457325) (lf 9445480638052814864392) (lf 84022336846697872777953286)) (node (lf 7010591510958326464662) (lf 918844288233209928) (lf 7969876246530466807864) (lf 7010591510958326464662)) (node (lf 131956429430988) (lf 7527082324569524437036) (lf 131956429430988) (lf 131956429430988)) (node (lf 7449960491) (lf 1130493675550572552) (lf 7449960491) (lf 7449960491))) (node (node (lf 103914386137229) (lf 3391835) (lf 8707610877302113878028) (lf 103914386137229)) (node (lf 12953559197) (lf 702645106767003672) (lf 8707908146763358076998) (lf 12953559197)) (node (lf 135804653068487) (lf 1144009971320078382) (lf 135804653068487) (lf 135804653068487)) (node (lf 13577380161132323242088) (lf 1153006726288506894) (lf 13577380161132323242088) (lf 13577380161132323242088)))) (node (node (node (lf 13355835527) (lf 2072701) (lf 972885282054144068) (lf 13355835527)) (node (lf 7181017131) (lf 107212852936732) (lf 7969930266636251168782) (lf 7181017131)) (node (lf 57729259986953) (lf 8855211860285916020764) (lf 57729259986953) (lf 57729259986953)) (node (lf 1826911) (lf 8855355995265201438784) (lf 1826911) (lf 1826911))) (node (node (lf 106505) (lf 3293443) (lf 1153059509691744372) (lf 106505)) (node (lf 16308953267) (lf 1080958476085649452) (lf 7305658340891777351716) (lf 16308953267)) (node (lf 130306155323533) (lf 100060793061406) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906709733) (lf 1080987063388209230) (lf 15906709733) (lf 15906709733))) (node (node (lf 963870385950048390) (lf 3391803) (lf 9076680864566774104072) (lf 963870385950048390)) (node (lf 106115288719541) (lf 13691805772) (lf 8781695115361749106744) (lf 106115288719541)) (node (lf 48933972254741) (lf 9371810775139363586092) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104396091627) (lf 1130533257969762312) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 6509813785) (lf 3260777) (lf 8707800028486463782924) (lf 6509813785)) (node (lf 4228243487) (lf 1080947480969068568) (lf 9445705857616602398800) (lf 4228243487)) (node (lf 48933972287513) (lf 8855256909476329340980) (lf 48933972287513) (lf 48933972287513)) (node (lf 141303419347153) (lf 1130537656821645332) (lf 141303419347153) (lf 141303419347153))))) (node (node (node (node (lf 1597575) (lf 68727329169461) (lf 882795697320525860) (lf 1597575)) (node (lf 1466531) (lf 3449251) (lf 9445408583757311688718) (lf 1466531)) (node (lf 614467) (lf 98966247473176) (lf 8781713147352444665944) (lf 614467)) (node (lf 778333) (lf 116560312827956) (lf 778333) (lf 778333))) (node (node (lf 9597722763) (lf 115457138711704186634616894) (lf 1130537660177088582) (lf 9597722763)) (node (lf 12684992653) (lf 1080971123422527516) (lf 9445804900524521013262) (lf 12684992653)) (node (lf 128107668906183) (lf 7896107269240841109532) (lf 128107668906183) (lf 128107668906183)) (node (lf 123710025179345) (lf 131954281152576) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 86321931657363) (lf 3326229) (lf 7969660047360073564168) (lf 86321931657363)) (node (lf 134702859460757) (lf 1080962877555081268) (lf 8781713118765142343716) (lf 134702859460757)) (node (lf 100949364644900102929432590) (lf 963882476215304222) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986798631) (lf 123159664394326) (lf 7986798631) (lf 7986798631))) (node (node (lf 5973155865) (lf 3408201) (lf 9002983960264349253640) (lf 5973155865)) (node (lf 1564861) (lf 14228676692) (lf 9445669822222513602628) (lf 1564861)) (node (lf 134704470204565) (lf 138550008840236) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826572574767) (lf 1130531059214909452) (lf 69826572574767) (lf 69826572574767)))) (node (node (node (lf 4630814725) (lf 2023543) (lf 1130504672680280102) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 3244417) (lf 8781397854696597929998) (lf 10847144912192639614982)) (node (lf 8412670172896167502018) (lf 1008889885857792024) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2056415) (lf 9298059833138968330294) (lf 2056415) (lf 2056415))) (node (node (lf 95118293049477) (lf 70927023743041) (lf 1062968269717995608) (lf 95118293049477)) (node (lf 16040452267) (lf 105557613084702) (lf 9445471638550141501462) (lf 16040452267)) (node (lf 8560262138234951729288) (lf 9372026939125384740892) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 942183) (lf 8855401035659521736776) (lf 942183) (lf 942183))) (node (node (lf 7822230220957885309074) (lf 3260709) (lf 8707601867903835865096) (lf 7822230220957885309074)) (node (lf 65425170161703) (lf 954868679756505152) (lf 9445624769733565399078) (lf 65425170161703)) (node (lf 6510223437) (lf 1080987063388209182) (lf 6510223437) (lf 6510223437)) (node (lf 13282160193960349040712) (lf 85221278965768) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 972878684850667656) (lf 3473749) (lf 7231763265011608305676) (lf 972878684850667656)) (node (lf 1548349) (lf 1135039055815114819) (lf 8560226107782356140102) (lf 1548349)) (node (lf 103367511432038389123694614) (lf 105564793733166) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1144045712696983726) (lf 1130517865209397262) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 1543626759) (lf 1144050111280234678) (lf 1130522266074546232) (lf 1543626759)) (node (lf 15637880999) (lf 107212584894488) (lf 8560172033800502018062) (lf 15637880999)) (node (lf 8486466154191170060422) (lf 138548666662936) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6241755165) (lf 9298167919530025418806) (lf 6241755165) (lf 6241755165))) (node (node (lf 95667109314694) (lf 141303419248833) (lf 1099008061853302892) (lf 95667109314694)) (node (lf 1581229) (lf 548894) (lf 8560181045397803286550) (lf 1581229)) (node (lf 100344237589254090412032012) (lf 1008901980485435422) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1990819) (lf 8855446073854818779212) (lf 1990819) (lf 1990819))) (node (node (lf 84023517546408279848181766) (lf 3408175) (lf 7969822176946659196936) (lf 84023517546408279848181766)) (node (lf 9076653869361651826838) (lf 13422362691) (lf 7969885253729721565240) (lf 9076653869361651826838)) (node (lf 5839167571) (lf 9297969755648862617644) (lf 5839167571) (lf 5839167571)) (node (lf 16040943819) (lf 1130504670667014152) (lf 16040943819) (lf 16040943819))) (node (node (lf 990895282651873428) (lf 3539291) (lf 8560117989505461846028) (lf 990895282651873428)) (node (lf 16980091061) (lf 702645109988229144) (lf 9445777909713082318918) (lf 16980091061)) (node (lf 8191327264458147414166) (lf 9371909855430677545006) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132507192107241) (lf 1130485979774369812) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 7305658333200028598407) (lf 114852675792889672658288700) (lf 1062957274601717828) (lf 7305658333200028598407)) (node (lf 11611234443) (lf 819740898585133084) (lf 9002947934765865107470) (lf 11611234443)) (node (lf 57730333745221) (lf 8264925057125391384604) (lf 57730333745221) (lf 57730333745221)) (node (lf 6510338079) (lf 954868679756595264) (lf 6510338079) (lf 6510338079))) (node (node (lf 1225023080049508360) (lf 3449251) (lf 8781280757807751200776) (lf 1225023080049508360)) (node (lf 31339638579221) (lf 1135014320024813612) (lf 7674728330355460833316) (lf 31339638579221)) (node (lf 8707854109071898132676) (lf 1135007169977434142) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443613413) (lf 16107044942) (lf 16443613413) (lf 16443613413))) (node (node (lf 31337759301653) (lf 3350935) (lf 8560181037701221892104) (lf 31337759301653)) (node (lf 106115288719513) (lf 1144026468625399884) (lf 9445795916415010439224) (lf 106115288719513)) (node (lf 102762974726248130400632900) (lf 7822338316140471222316) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057823949) (lf 1130537656016338952) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 237593) (lf 3162479) (lf 9002983962463372509196) (lf 237593)) (node (lf 12953575599) (lf 7822194189957278826520) (lf 9076843033735778336848) (lf 12953575599)) (node (lf 12691792317210438467608) (lf 8265006135112823734324) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17248952553) (lf 1130493676490096662) (lf 17248952553) (lf 17248952553)))))) (node (node (node (node (node (lf 155655) (lf 111830139851395719213236274) (lf 1130517865746268182) (lf 155655)) (node (lf 6510092317) (lf 3482023) (lf 9076861010750892507148) (lf 6510092317)) (node (lf 1581121) (lf 9371720692151699734552) (lf 9445795929609149972560) (lf 1581121)) (node (lf 123709622509769) (lf 8265042163909842763828) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 9740205143286557491204) (lf 141304224653501) (lf 1130538759554515012) (lf 9740205143286557491204)) (node (lf 24741897609229) (lf 918820090991370268) (lf 8781623034677966864398) (lf 24741897609229)) (node (lf 57729796874249) (lf 8264952078723155656732) (lf 57729796874249) (lf 57729796874249)) (node (lf 6375989279) (lf 1144019866924728384) (lf 6375989279) (lf 6375989279))) (node (node (lf 12013707411) (lf 3211529) (lf 6124958618387998687240) (lf 12013707411)) (node (lf 64324987297813) (lf 95668451000366) (lf 7969885242734605287460) (lf 64324987297813)) (node (lf 8707854109071898083468) (lf 954868679756480542) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15369543845) (lf 1144052852273938510) (lf 15369543845) (lf 15369543845))) (node (node (lf 31337759301641) (lf 3178821) (lf 9445624753240890982408) (lf 31337759301641)) (node (lf 12953526425) (lf 1335374) (lf 8707755023276515573828) (lf 12953526425)) (node (lf 102762974726248130400518164) (lf 954857684640317484) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104127393965) (lf 698136016963354636) (lf 139104127393965) (lf 139104127393965)))) (node (node (node (lf 7158066364012550996100) (lf 13724936101521842143284) (lf 936838892849070116) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 3416479) (lf 7674584203072756809742) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 8265006119719660945432) (lf 9003083094431732973676) (lf 1728707)) (node (lf 778315) (lf 9298167918430513791028) (lf 778315) (lf 778315))) (node (node (lf 7453250302387237781643) (lf 141304358887647) (lf 1130522267685158992) (lf 7453250302387237781643)) (node (lf 1433647) (lf 1134992876326379548) (lf 7969822183543728963604) (lf 1433647)) (node (lf 114912455598217) (lf 112160655638556) (lf 114912455598217) (lf 114912455598217)) (node (lf 141302345474257) (lf 9372081002112122585152) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 117110136283283) (lf 3375389) (lf 7674521149379438624776) (lf 117110136283283)) (node (lf 9002839869819446395028) (lf 1135006070465912884) (lf 7305793449980110340134) (lf 9002839869819446395028)) (node (lf 62127843434573) (lf 117653516173342) (lf 62127843434573) (lf 62127843434573)) (node (lf 15638257831) (lf 131956428636256) (lf 15638257831) (lf 15638257831))) (node (node (lf 101715094462601) (lf 3457357) (lf 9445777875628221857800) (lf 101715094462601)) (node (lf 1564851) (lf 14362894422) (lf 9076770969544670511172) (lf 1564851)) (node (lf 9003002017000365523092) (lf 819750794927980590) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 110621361578709332567834670) (lf 1130538755796418572) (lf 110621361578709332567834670) (lf 110621361578709332567834670)))) (node (node (node (lf 10000375941) (lf 13798732086116386258998) (lf 1130522264866586662) (lf 10000375941)) (node (lf 15503646887) (lf 107212584501272) (lf 7305739393590442262542) (lf 15503646887)) (node (lf 1630279) (lf 8855392002071987912728) (lf 1630279) (lf 1630279)) (node (lf 2056395) (lf 963870381587415094) (lf 2056395) (lf 2056395))) (node (node (lf 918828891447050372) (lf 70926084087873) (lf 1153040262265569368) (lf 918828891447050372)) (node (lf 16040583343) (lf 10939383838) (lf 7674674279463350894614) (lf 16040583343)) (node (lf 15772262603) (lf 918828887084204062) (lf 15772262603) (lf 15772262603)) (node (lf 1990885) (lf 9372026963314640552008) (lf 1990885) (lf 1990885))) (node (node (lf 47830433718291) (lf 3227943) (lf 7231871349203642138632) (lf 47830433718291)) (node (lf 135802505339063) (lf 12886237248) (lf 9002947947960004640806) (lf 135802505339063)) (node (lf 7584096337) (lf 1135039055815114782) (lf 7584096337) (lf 7584096337)) (node (lf 15638257865) (lf 698136016694919176) (lf 15638257865) (lf 15638257865))) (node (node (lf 221203) (lf 3490135) (lf 7969669056758351577100) (lf 221203)) (node (lf 4094074925) (lf 16912449603) (lf 9445669823322025230406) (lf 4094074925)) (node (lf 122610110881943) (lf 9371846805035894243374) (lf 122610110881943) (lf 122610110881943)) (node (lf 70926084202601) (lf 1130533258372415502) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 4765048839) (lf 1024123) (lf 1130537659237564472) (lf 4765048839)) (node (lf 1515657) (lf 1080971123154092056) (lf 7674737325460087685134) (lf 1515657)) (node (lf 57729259987013) (lf 85767141703708) (lf 57729259987013) (lf 57729259987013)) (node (lf 15101304989) (lf 138550679928886) (lf 15101304989) (lf 15101304989))) (node (node (lf 95667109314694) (lf 1157564758318907584) (lf 1130538762238869612) (lf 95667109314694)) (node (lf 1466419) (lf 139648916504606) (lf 9076734915458884042774) (lf 1466419)) (node (lf 114912724082829) (lf 819754091852234782) (lf 114912724082829) (lf 114912724082829)) (node (lf 7047258181) (lf 138552156323916) (lf 7047258181) (lf 7047258181))) (node (node (lf 118209782161559) (lf 3391797) (lf 7305793433487435923464) (lf 118209782161559)) (node (lf 35737953558553) (lf 112155421147203) (lf 8707800052675719594040) (lf 35737953558553)) (node (lf 16309215443) (lf 9297978762848117375020) (lf 16309215443) (lf 16309215443)) (node (lf 62129722712141) (lf 936833943771676680) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 86441664369572064459407374) (lf 3514795) (lf 7674737324360576057356) (lf 86441664369572064459407374)) (node (lf 4362592311) (lf 774702701744472088) (lf 9445831952908610863174) (lf 4362592311)) (node (lf 1777753) (lf 131953073193006) (lf 1777753) (lf 1777753)) (node (lf 132507192074449) (lf 1130512368053829652) (lf 132507192074449) (lf 132507192074449))))) (node (node (node (node (lf 1138821) (lf 16577880275) (lf 1130533258909286422) (lf 1138821)) (node (lf 794689) (lf 3195253) (lf 8781316789903305113614) (lf 794689)) (node (lf 17248559295) (lf 8855220865286147522584) (lf 9445831958406169002064) (lf 17248559295)) (node (lf 123709622493337) (lf 112162266251316) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 10268778629) (lf 9445872513899808129212) (lf 972886381565771846) (lf 10268778629)) (node (lf 11068532865973856059428) (lf 954848888547205148) (lf 8781695092272004923406) (lf 11068532865973856059428)) (node (lf 114912455614661) (lf 8264961085922410414108) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114587351) (lf 9298113881832055013440) (lf 17114587351) (lf 17114587351))) (node (node (lf 1220629) (lf 3375377) (lf 7969633025762309292040) (lf 1220629)) (node (lf 101716973740181) (lf 1080971124630487086) (lf 8560226089090658467876) (lf 101716973740181)) (node (lf 61028197556295) (lf 1135012667535654942) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986815079) (lf 9371954912317672259668) (lf 7986815079) (lf 7986815079))) (node (node (lf 3825410069) (lf 3342661) (lf 8781587002582412951560) (lf 3825410069)) (node (lf 499739) (lf 139648916504654) (lf 9445624786226239815748) (lf 499739)) (node (lf 117112149942421) (lf 8265096202707324796972) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298240007368015970476) (lf 1130504670935449612) (lf 9298240007368015970476) (lf 9298240007368015970476)))) (node (node (node (lf 2483101701) (lf 134705544077493) (lf 1130531060825522212) (lf 2483101701)) (node (lf 15369412773) (lf 3539325) (lf 9002749776382260445198) (lf 15369412773)) (node (lf 97926681115941660810297348) (lf 900803493592891416) (lf 9445840980998586548332) (lf 97926681115941660810297348)) (node (lf 1827037) (lf 138550545711156) (lf 1827037) (lf 1827037))) (node (node (lf 3020136461) (lf 9445881521099197104318) (lf 1130533262801600592) (lf 3020136461)) (node (lf 11142112669538808283150) (lf 1144021518205829148) (lf 7969885233938512265236) (lf 11142112669538808283150)) (node (lf 128107668971721) (lf 1144000075715428380) (lf 128107668971721) (lf 128107668971721)) (node (lf 1153045214564942040) (lf 963880277192065096) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 99516071190661) (lf 3440927) (lf 9076473698983914684424) (lf 99516071190661)) (node (lf 31339772796967) (lf 13087719478) (lf 9002893904764476096550) (lf 31339772796967)) (node (lf 62128917192783) (lf 138546787237918) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577781959) (lf 139653010145376) (lf 16577781959) (lf 16577781959))) (node (node (lf 119307280490633) (lf 3408207) (lf 9445795890026731372552) (lf 119307280490633)) (node (lf 1466539) (lf 15033720928) (lf 9445777908613570691140) (lf 1466539)) (node (lf 48934106488855) (lf 100067235512366) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203773485231) (lf 1130504671069667342) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 13221666949) (lf 140204310421687) (lf 1130534359494672422) (lf 13221666949)) (node (lf 1368229) (lf 819738699561877528) (lf 8707691943194918322190) (lf 1368229)) (node (lf 98531217785703672605851654) (lf 8855446045267516456984) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510321749) (lf 1144014369366589494) (lf 6510321749) (lf 6510321749))) (node (node (lf 1171471) (lf 141304359002305) (lf 1130534363923857512) (lf 1171471)) (node (lf 8781505959233624260750) (lf 117653516083230) (lf 7674728322658879438870) (lf 8781505959233624260750)) (node (lf 1679437) (lf 1080958476085461022) (lf 1679437) (lf 1679437)) (node (lf 1990887) (lf 1008918473160114252) (lf 1990887) (lf 1990887))) (node (node (lf 47832446984211) (lf 3375405) (lf 8707610875103090622472) (lf 47832446984211)) (node (lf 135801968418983) (lf 1135014321366990912) (lf 9076861025044543668262) (lf 135801968418983)) (node (lf 132506252353737) (lf 1144052852273938462) (lf 132506252353737) (lf 132506252353737)) (node (lf 1080992019110461640) (lf 698140414741495816) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1286173) (lf 3277145) (lf 7231871351402665394188) (lf 1286173)) (node (lf 8389107741) (lf 17047249022) (lf 9002983994349209714758) (lf 8389107741)) (node (lf 135804116164807) (lf 1080959575597367342) (lf 135804116164807) (lf 135804116164807)) (node (lf 62129722695761) (lf 1130534357884059662) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 13355786375) (lf 2089211) (lf 1130512371275055172) (lf 13355786375)) (node (lf 1044936279761125512) (lf 1134990677303123992) (lf 9002902898769591320590) (lf 1044936279761125512)) (node (lf 44535120453641) (lf 6641602571436743295004) (lf 44535120453641) (lf 44535120453641)) (node (lf 16980353229) (lf 9371846814931498893376) (lf 16980353229) (lf 16980353229))) (node (node (lf 122889) (lf 3195139) (lf 1153059509289091182) (lf 122889)) (node (lf 12148170899) (lf 900814488306475052) (lf 9076861016248450646038) (lf 12148170899)) (node (lf 121510062301381) (lf 12080021534) (lf 121510062301381) (lf 121510062301381)) (node (lf 7852564549) (lf 1080981565829988430) (lf 7852564549) (lf 7852564549))) (node (node (lf 963870386017198226) (lf 3277113) (lf 8707745983091911983112) (lf 963870386017198226)) (node (lf 1405154423445291032) (lf 1080976068271767619) (lf 9445669815625443835960) (lf 1405154423445291032)) (node (lf 48933972369477) (lf 8265006130714777223212) (lf 48933972369477) (lf 48933972369477)) (node (lf 62129722466349) (lf 1044920334828765192) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 6509813789) (lf 3342691) (lf 9076689873965052117004) (lf 6509813789)) (node (lf 4228309039) (lf 918817891967811608) (lf 8781623070961850581072) (lf 4228309039)) (node (lf 53332287348809) (lf 7379517383576880857140) (lf 53332287348809) (lf 53332287348809)) (node (lf 141303419347177) (lf 1062934734143586324) (lf 141303419347177) (lf 141303419347177))))) (node (node (node (node (lf 1138823) (lf 2007157) (lf 1153059503383511062) (lf 1138823)) (node (lf 1351843) (lf 3252619) (lf 7674521152677973508110) (lf 1351843)) (node (lf 1597507) (lf 6715425574329711493144) (lf 9003056061838852423768) (lf 1597507)) (node (lf 1008925627905638552) (lf 12080234548) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 900803497552822404) (lf 69826975227967) (lf 1062958374113345606) (lf 900803497552822404)) (node (lf 130303739125901) (lf 1008913529384468508) (lf 9445795893325266255886) (lf 130303739125901)) (node (lf 119311039013063) (lf 105563585773596) (lf 119311039013063) (lf 119311039013063)) (node (lf 6510288977) (lf 123158187999296) (lf 6510288977) (lf 6510288977))) (node (node (lf 46732801187861) (lf 3522835) (lf 9076437670186895654920) (lf 46732801187861)) (node (lf 101716973625493) (lf 1144021519413788718) (lf 9076734923155465437220) (lf 101716973625493)) (node (lf 100948774286038799349235726) (lf 13422362654) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449927751) (lf 138552693194836) (lf 7449927751) (lf 7449927751))) (node (node (lf 48932092846101) (lf 3293511) (lf 8560262102494514708488) (lf 48932092846101)) (node (lf 417835) (lf 1008922877850550356) (lf 8781587035567761784900) (lf 417835)) (node (lf 134704738771093) (lf 9298167914032467279916) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856929839) (lf 1130517865075179532) (lf 62129856929839) (lf 62129856929839)))) (node (node (node (lf 4630618117) (lf 1103514964915290292) (lf 1130537657895387172) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 3473791) (lf 7231871352502177021966) (lf 10846928735012479320070)) (node (lf 125908377215173) (lf 8265060162915189489688) (lf 125908377215173) (lf 125908377215173)) (node (lf 1810587) (lf 7896107283534492270646) (lf 1810587) (lf 1810587))) (node (node (lf 95118293049483) (lf 70927023841377) (lf 1153059507275825232) (lf 95118293049483)) (node (lf 11142328850567594819598) (lf 98960543219742) (lf 9076861015148939018260) (lf 11142328850567594819598)) (node (lf 8560262142083443769540) (lf 123155772080156) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 843877) (lf 1144024264971239496) (lf 843877) (lf 843877))) (node (node (lf 117110136348821) (lf 3178789) (lf 7305649318299359805448) (lf 117110136348821)) (node (lf 65424767508503) (lf 918841539252813888) (lf 7969885243834116915238) (lf 65424767508503)) (node (lf 62127843418185) (lf 14227767326) (lf 62127843418185) (lf 62127843418185)) (node (lf 1908841) (lf 9372081028500401651824) (lf 1908841) (lf 1908841))) (node (node (lf 972861642219094152) (lf 3375445) (lf 9445840926023005159432) (lf 972861642219094152)) (node (lf 2056363) (lf 16107462768) (lf 9445831951809099235396) (lf 2056363)) (node (lf 103367511432038939215151174) (lf 7822284274044454305838) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1080995317913796782) (lf 1130512367651176462) (lf 1080995317913796782) (lf 1080995317913796782)))) (node (node (node (lf 1543577607) (lf 135805189939383) (lf 1130511270958104632) (lf 1543577607)) (node (lf 1368201) (lf 918817891968114712) (lf 7305793436785970806798) (lf 1368201)) (node (lf 1035945575462789314) (lf 131951596797976) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8389369941) (lf 9298122883533751631926) (lf 8389369941) (lf 8389369941))) (node (node (lf 5301854223) (lf 141304224686305) (lf 1153059508886437992) (lf 5301854223)) (node (lf 1581231) (lf 131948912074782) (lf 9445615753738217619478) (lf 1581231)) (node (lf 44535388872717) (lf 864786790262095902) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925315) (lf 9298113888429124780108) (lf 1925315) (lf 1925315))) (node (node (lf 84023517438318590189256710) (lf 3506477) (lf 7231952413996934955016) (lf 84023517438318590189256710)) (node (lf 9076653869361651925158) (lf 109956397858883) (lf 8560172056890246201400) (lf 9076653869361651925158)) (node (lf 131956429430984) (lf 8264952087519248678956) (lf 131956429430984) (lf 131956429430984)) (node (lf 16040960235) (lf 747682759421771784) (lf 16040960235) (lf 16040960235))) (node (node (lf 121506572181645) (lf 3440987) (lf 7305739392490930634764) (lf 121506572181645)) (node (lf 16980123837) (lf 6346382606463792283672) (lf 8781695123058330501190) (lf 16980123837)) (node (lf 122609976533143) (lf 8855392014166615818286) (lf 122609976533143) (lf 122609976533143)) (node (lf 13577380161132323242064) (lf 1152999578523361294) (lf 13577380161132323242064) (lf 13577380161132323242064)))) (node (node (node (lf 11208417415) (lf 70926889558125) (lf 1130522266879852612) (lf 11208417415)) (node (lf 3154468875) (lf 774708756574732316) (lf 8560226076996030562318) (lf 3154468875)) (node (lf 48933703852101) (lf 94568469331996) (lf 48933703852101) (lf 48933703852101)) (node (lf 6510338135) (lf 112163071557696) (lf 6510338135) (lf 6510338135))) (node (node (lf 5435924489) (lf 3326211) (lf 1153059509825962102) (lf 5435924489)) (node (lf 8929043885775664726162) (lf 1080971124496269356) (lf 7674593222366639472676) (lf 8929043885775664726162)) (node (lf 130306960629957) (lf 1008906378532012062) (lf 130306960629957) (lf 130306960629957)) (node (lf 16443580645) (lf 15033172046) (lf 16443580645) (lf 16443580645))) (node (node (lf 1253401) (lf 3473723) (lf 9445615746041636225032) (lf 1253401)) (node (lf 12416639157) (lf 1135019264605519939) (lf 9445777902016500924472) (lf 12416639157)) (node (lf 64327403610133) (lf 7527172396562072010796) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507057873101) (lf 1071941932593037320) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 532511) (lf 3309929) (lf 9076734909961325903884) (lf 532511)) (node (lf 8523341871) (lf 10200793112) (lf 8707908152260916215888) (lf 8523341871)) (node (lf 53332287234073) (lf 100067638165556) (lf 53332287234073) (lf 53332287234073)) (node (lf 17248952557) (lf 1130538756333289492) (lf 17248952557) (lf 17248952557))))) (node (node (node (node (lf 1204363) (lf 13724936101522781798484) (lf 1130511269615927332) (lf 1204363)) (node (lf 1351717) (lf 3187075) (lf 6125057700878335901710) (lf 1351717)) (node (lf 680003) (lf 7379517368183718068248) (lf 9076861052532334362712) (lf 680003)) (node (lf 761939) (lf 9371900851529957670964) (lf 761939) (lf 761939))) (node (node (lf 11476770955) (lf 115457138711704186097745982) (lf 1130538759688732742) (lf 11476770955)) (node (lf 15906218125) (lf 10940022812) (lf 9076897040647423164430) (lf 15906218125)) (node (lf 119310502125705) (lf 8855337961075482624028) (lf 119310502125705) (lf 119310502125705)) (node (lf 141302345490649) (lf 9298239982621621616704) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 99516071190675) (lf 3162391) (lf 9076464691784659927048) (lf 99516071190675)) (node (lf 134702322458773) (lf 1080962874132160564) (lf 9076861023945032040484) (lf 134702322458773)) (node (lf 100949364644899552838074382) (lf 1008918473160097822) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 6912794663) (lf 131955757547606) (lf 6912794663) (lf 6912794663))) (node (node (lf 48932092846089) (lf 3457353) (lf 9076770936559321677832) (lf 48932092846089)) (node (lf 1548467) (lf 1135023662652096579) (lf 8560262135479863541828) (lf 1548467)) (node (lf 9003002018649834406084) (lf 139649520484396) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856700463) (lf 1062934733606715404) (lf 62129856700463) (lf 62129856700463)))) (node (node (node (lf 9463472261) (lf 69826975260727) (lf 882796796832153638) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 702645109250031640) (lf 9002758783581515202574) (lf 88859811120685952352403462)) (node (lf 7822338331541218279556) (lf 1080947480969461784) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1826971) (lf 7822338321638029361206) (lf 1826971) (lf 1826971))) (node (node (lf 112710479093893) (lf 70927023611969) (lf 1130533263338471512) (lf 112710479093893)) (node (lf 12819226791) (lf 107215269134366) (lf 7231871356900223533078) (lf 12819226791)) (node (lf 8560262142083443769480) (lf 138548935098396) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 843843) (lf 117661166649416) (lf 843843) (lf 843843))) (node (node (lf 7822230218758660702340) (lf 3309861) (lf 9002749773083725561864) (lf 7822230218758660702340)) (node (lf 65424633159703) (lf 954870336271843392) (lf 7969930279830390702118) (lf 65424633159703)) (node (lf 7583965261) (lf 15033171998) (lf 7583965261) (lf 7583965261)) (node (lf 1621353597059760200) (lf 138004682096667) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 972878684850651272) (lf 3359063) (lf 7969633027961332547596) (lf 972878684850651272)) (node (lf 4362575925) (lf 1135039060579942512) (lf 8707800060372300988486) (lf 4362575925)) (node (lf 119311441748167) (lf 9298023799943902789678) (lf 119311441748167) (lf 119311441748167)) (node (lf 1974385) (lf 972862741193359374) (lf 1974385) (lf 1974385)))) (node (node (node (lf 2617368583) (lf 1112522164304265398) (lf 1130531062167699512) (lf 2617368583)) (node (lf 15637733513) (lf 954846689523949592) (lf 8707745986390446866446) (lf 15637733513)) (node (lf 1035945575395639430) (lf 139648178307096) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389369885) (lf 9371954895824997842998) (lf 8389369885) (lf 8389369885))) (node (node (lf 9597698182) (lf 1157564759124345056) (lf 1130537662727225452) (lf 9597698182)) (node (lf 1974445) (lf 1597470) (lf 9445624760937472376854) (lf 1974445)) (node (lf 100344827885064449117683724) (lf 1080959575597105182) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8929278100447367282850) (lf 123158993305676) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 100615582834835) (lf 3457327) (lf 8707691939896383438856) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 13423370312) (lf 8560181064089500958776) (lf 9076653868811560468630)) (node (lf 7718232147) (lf 9371756731943835041836) (lf 7718232147) (lf 7718232147)) (node (lf 16040943787) (lf 882790748243132424) (lf 16040943787) (lf 16040943787))) (node (node (lf 990895282651873420) (lf 3318163) (lf 8707691942095406694412) (lf 990895282651873420)) (node (lf 12684992669) (lf 8264843990133075312664) (lf 8781713137456840015942) (lf 12684992669)) (node (lf 9076798002144061571222) (lf 8855446057362144362542) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303419363565) (lf 1130493676355878932) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 1122313) (lf 114852675792889672121417788) (lf 1130533261996294212) (lf 1122313)) (node (lf 11745452171) (lf 864776894858919964) (lf 9076734911060837531662) (lf 11745452171)) (node (lf 48933166948361) (lf 8855220867485170778140) (lf 48933166948361) (lf 48933166948361)) (node (lf 6376054863) (lf 1008911876090347584) (lf 6376054863) (lf 6376054863))) (node (node (lf 1204243) (lf 3482023) (lf 9002641686692668473352) (lf 1204243)) (node (lf 64324987412517) (lf 1144008874291871788) (lf 7969876235535350530084) (lf 64324987412517)) (node (lf 8117504253868195217548) (lf 1144014369366392862) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676933) (lf 1135039055815114830) (lf 15906676933) (lf 15906676933))) (node (node (lf 48929945346069) (lf 3375425) (lf 8707754990291166740488) (lf 48929945346069)) (node (lf 12416639129) (lf 116553870327875) (lf 9445804923614265196600) (lf 12416639129)) (node (lf 102762089264516544363790356) (lf 7896125292435443646508) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104396091597) (lf 1107970729612066824) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 4362313753) (lf 3285391) (lf 9076770938758344933388) (lf 4362313753)) (node (lf 17114341567) (lf 8264916047727113371672) (lf 9445777915210640457808) (lf 17114341567)) (node (lf 12691792317210304249880) (lf 105565196386356) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16175145169) (lf 1130494776001740822) (lf 16175145169) (lf 16175145169)))))))
set_option maxRecDepth 524288 in
private def p39422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x55fe0fe8209192d31960e481de97b70ff43da4bd597b608240fb820317a92f6e6328bdb03d62fb2632c1f103fa31925efcbdf2afb083c1028c96aaf7548c65b81fd18a155e604e80c4aaef07340e480c4941f28845075575813a037aab9c0b7286e041c013557191461ecaab7c21b04fa009aab6c335047955ae15387b6aad3006c36f55678e3e22a620d844e858f0b1c45487b4a3ef03ec8fb55658836019c2285563927a28464ff8a10aac30bb41dd555f91aa0392aaec7b91209556e08585c30ad5556649c95579442241aaaac7b913e1554e4c88a1f1209554600c801f01bd553e243846d1ec9553683383011fe926ee50e89baa89b219ca26554b884212acaa4c0450885551e36f8871101e192aaa2c211293e089aaa1c3e9081555063298878aa7f1064216444b8836112aa9eca1f132154ee1088222aa73080c0fe8c2890f7219c43d4fdb80d6025a43cc86710f105e67ed8f4f02f23d2a7edc18d03023f6aa9bc867079221eaa9ac7210e9d54c64389530aa6710643738479085954c6405864aaa5f0c043748039044954b6373847d0e7d54ae1098063066608ec066c36f1286287c4b540c98192003c066552990de1a3c42a88acaa4b0f343b8887e911f21bc1ff868d11aa22b439483d70cca223c3ab81428c431a34a9244df89be188427155278cb61daca26552590de2354497c3ff115d23f647e892e9a870ffc6a188b51a79548e1059521840a07e45ea551f989e314c45a8c54984f309c74d8e95116a3a62613cc271e5622e47944c27917a230c7984bdfaa3e2f7c1018c26aa3f07f41048c94aa3b19bc447414390da223444788090dfa1b7a09ec13d0022050aa8dc04f087d23c648388ef801623c4477475d8eba1332a8cc0a109ce031aa8ac0792a29545ea2289e0a93b0024000949caa2b108c2ec872f08bd544e20288b0aa231ba411154d188465342a87c8010aad54363f680e4aa17172422e55098b1a166432555078ada110a479c70d0f8e1d02476c96b12de23b44798a1513ea541642486b90e7d533e0048001299d540e17a83baaa030bb41ab54ff809e167409f54fda9ba25b2a7dc305262953e600f816ca9ef22543e38f34a9eb287c4f854e7800e0004a73836ea87350e465380b318ed53ce0828170916321bc45854f193fe25baa6cc42329b153be210821700a2009aa73c11b29ce25b2a76c56d0bf553ae37f84f7088953a6a70873ea9cf288448c49fd943e27f2a72c5d10c95538e7e78fcb0c955386a6e89f2a9bf1c1c0288440931b277c4c654dd944224e2a6dc80910bd0e2617c8388a9b3172c24b8458a9af1a4c2fe54d58932534e39294c6a9a3172c24b845c9283041c1dd48f9809a0c7c09f42bf91f22502053c1cd014d0ae615f82b90775533e373873f293210baa4ec5fb293a10baa66c9ff139d532e05180dea993108c22c54c78846116aa62c423298924c628b88ff126151861eb8ca2936351844d854c58e66116aa61c21904995306082816aa97f1524356543d8cce50f2a5ec3df03b952ee0928026a9730484098802683bb19b40ee54b78cd21682a5ac42308bd52ce21194b18e66117aa51c1c9294552be10c87330499528646588d31d31285e0e494a0935b28cc4d6491b93fe246a4fdca1713f552b63328667195152ae4048830947b285c51e54a990da223aa53ca21131126fe51989be92cb25944df48ff91fe26c2a52ca2712a1271e4f389c691fb23f44e1549583925252a51c67129430f540ef549f931a277c49f549d931228844e6543f8ce250faa4ac6732929526e00480010dce10b439f9499931228844f95497839a037aa4ac3e303bd524e3ab878aa92328c43eb548f92d22874514496594662592a46c7230e9d522e37b88330d9e1d3aa44c833290f1b0c42d54858d9e1b543d954838d861b143d954818e52216a44cc79b11321f64518ca3114662802a3fc3cb0eda28aca20c7d7140b23fc50243cb87965102689c1eb1a2551f6a228a22913321a4342879b11310ebe1d782cea8f702fc0ef5479843608741dd54778992192a481c903081551d64c08967944e259aa39c425084e192aa38c55d0b75512ea2587da9a333ad406b8d18a8df1db414854418cbe1db443f4903a892260247dc867079a1db43eb8a011406240c47d89ad144a21fc30e9440a8db0f6c0959436a8d7077c0ed83db027d51a61bf81bca8cf04cc0df54658dee1d3aa31c70308851eee49b87b9943e250a072c7b90d9a1eea071c0e3002e03924c1ca3b08162406480898292c724044b149e991da27a43605457a8ae227aa30ca07146d517e1bf945d8112516e0b181bca8b30ad4a2bca3712bf281c4af43c38a9a152429083c2a8ab39b40fb8d16a89f10141fe88e087870f0c7628eb30cc622cca278d170d0e07ac0fb8ca11cda50fc46a88db1af23b2c764876d10d21e6c1fc9443113d514e15a8a0112b728cc4ad5451820a009aa27c0d71a2d51363eb887f2897280ca24ca27144924ae519892aa88f28e4499c9e7126551165198a30a88728c451b890311fe288c4d8887f2883188428d43c38cc6510c6bc943f19420f3c1e19440a8870f341e094419d92236c736543f83920304a1ec3df03bd50ee33c867d1a5950e605780b11b0507760e4812d03b950de0e481dca86b02540df453b8a7650ce77185251df914ee297853b1da5) (ReplayFast.packedGroup 6 0x479c02d95a593ee021cad1c9df12150d76397806f08b90d6e1ad83a706b9568601f94baaa5f0844a97559f8426557aacec213066a08f4aaa8740ab37172c22e5599802200340b55597842608ecac3d55d010d557e38980630479547e2118456a8af084c080817d066608f40ad93ed92924d064ff8920865701d422d432786560e7c19352778cc2493e34586aca49b04b433685a2a403172422b4173894a1be43a7416f82e600640b751fb820a04e241dc81d196120d641d86c710691e4e00f80b928d51e3e3c986c50f1d47ce433865b016654943b8829123a728ac4aaca0712a9077e04a84a70956077c8e986b3082230da8f6c6ad0d1a238435951d3a3a6561a4acc98512b1479e388873ea3bf27c450f91dd9286264411d80d92acd476e13982b4a3af1c1c11851d58b1e192a8e9c3d52af547463cd91cd8a6623ea512c2730f3a0ad45128a2712b9472e04e80c29d9f20246a1c7031065347e1a383430775245621087070462048c09b8027017211120efc4a70956077c04a8915186d313e200835498771b740134c37ab0a30d65fb81f718552fce082816c922b0b5c17180e30d66557c48a8bf303e231045f58c1097e733846968beb8a663b3a48acd4503e2315a271c6ff09f61e4a163d36526d21f049b341df858e12ac24a84ad094e0234049809500fe099c13182572af6077c23084e28ebf268c51389ae89c710a4ac382d705c655bc614875f081e138cac383ff07f60eb461484fb09f25474a1b94c1122a2faca8f81f911762fea5f5c1f10416350c6a04915922a07c41058c4f1a821db49be819d284124568e58c3526964ba49b79281066603545f5475f985255bc21484e309f21d7ca1b44e3a39602a468f8c3509c607e406a8c4f186e03f43b7891509be26144d544e39a3e2fbc5f98be70ca21dbc61d84e29a3f07c41058d1f189e14fc3b784df1877268c513891101fa036461d51cb981a07c41058cdc981b30348e3c1f917d13b3e06c879f24f530ee61d820b03f22fc261dd1cb18792ff629985470a7e3b3a3afcc290392108427d80b917fa1d7c61d91c70a66151c61a91cb83e234a28e3d3ef27d61f049f64c3b833a30d461d91c7239a1f049de91cb268147369df93432397144c1568c0aa38f4d149e093f9262642c438980670dd251e439f802713e203fc0828a1f25ca247c2d7833302b51d7e3af886f01c91d7ea3c875e987749e493b8fbd0f8251e493d875f8ebe009a61ac5330a8e30f2616c2b510d2515a5fecbfd01e649343e7924e97fb416c9b2936728f21f0401393690ebf041c1dd875f0505077e230957b0392077a4a8c97d13f10886616895083bf10840ec81df0cda19cc33894eb2b1a1114370822101f230d45fe91df23ae476c8e687cf08361c4434b80670e8627c450f8991089e14a476f4bfd81f22ff48ea91fb23da1c4c0338697033a1cfc61b89f10a52287c4c888a897fb1f3c5fe91cb23a647a4108871300ce106c3a189f1143e250c4c8823d08a20cb419985ab29e6471a61ad1dd23f248045fec19d0d2e2ffc6298771186d088611093fb23e64fac987936527ee088ca7e8bfc844324e439f89f1143e250c4c882212392479c8ec91d10422106c033823d08a20cb419985ab29e64712110c9f513fe25bc11093ed28062ff49b349398e221c4c99a422193e627d451089ff127225bc110822325f22ff498a4223842200d4145822297fb06745fe80b3186e30ecacb8c3497fb2ffc5fe8c052b2f083c40e837284434fc49b1933f261a0c0c109828b04415606082813eaae704dc192556f813a0372a5dc09d018d238e437886d11c52186404883690bb21743678860989f2ffc0f88ccc858f0b741634c2d944e28d2614cc29189e07e45fa4c2983e2082c69e4c258e620932604d5810416560a5f6cbed17c207ac5fb4bed83e207f463642c7812a0b1c1ef8bd4858f129c25595970d6622cc1638421011a024c04a959b0c5e18f431f868d17aa077caba943f2b1a55bc60494792ae62fb2604c093011a025425384ab058e565cacd862f17aa18fc0ef956f287e5634aba868d0c7a1acc45983a717db0b4416f829f04ce2244191959917da07c46748d031a1e335c6888d052976342a5f6cbed185230946048c2d0f3a14fc06a927aab3308240fb8bf917d22fec5fa8bef10ce0f14acc559b8d5a199c5ea55998f3a14fca935597812a561aacac20f041630aaa5dc8670a521e941e49526858f12ac2538421011a024c04a82c70db21b1416e959517be0724a1f83df088a19b40ef9437016e52eaacac4212b261ab45ea863f287e0f7ca1e80b7286e52ec2225593884219843318444aadf02dcab742c7858e129c25586b3012a0b74ac346b58416082474b46b38d6a18bc35942c785ba0b1aac8ca3b12f70e6c4c2897aab1f1ca4451885aab1b108438184450cda1674a1b5581ab0607c469f556f8e0e1084a1f84452b1619b4a1b42c78842023404980952b022f540e4943f07be50dc0ef80b72ade0b4416f958d2ae6009c09284450d860b1c3da886f0775563636982c70f6a21bca3c558b88421c1ca778125088955be5ea83df0392077c05b9437287e10841db956f04f6049408484450d86562c45387bcab1713343255581812a5602ac4c34d0bb9561eac1958583e20824686558397ee07e4628558185be2f54333867311d1)) (q (ReplayFast.packedGroup 6 0x592e0c3819f2576582498643478ea61dca1a1c343068e0a4ab24c5ab10b913e627c961780b2096497b55b581ea4722430c71d04260cfc11e8943143e241404381872c2d13e643093052aae13e498b825925ee1c7410995b525765824986819b010e242c4ef894b047a0cd4b0bc26925f156d638e8213067e08f44a18a1f120a56d2b04c72508465822aabc725084600c4aab5609893a566aa7cc6d10da6009a430c05b09f24c5c12c92f710064aecaea84f9262e016c12c92f710064aec109871b01de03d491391c9013a57b4043817710c253e44cb55ed8426242ca7cc9df129608ec4f5c2a701c1218620d84510b5653e406f480388360cfcad4960d0d7f57b44cb44f984b24bdc13492f910064c1427c86be9007218413492f904b24bdc02c880313d61136001960b2baa113498649eb80b25822401c907121a242c510897d13be27ac4cc894b1006559ab09c4230dea012c24995fd89f61102430d31104b24bdc02c95fd260a542c98684f90d7e4be40cd9617010d13e621187232056409c01480312b5a4bf437c849308ba11042e785d509d713e4275864a8d7f542c9868059033e021c483890b1442277c4c4894b12e2584c0cf805904261c8c11e836f0d7e1c6417c931310c21fa497e96238df2588ab23c5cf0c955916043802d2549113622692baac8717340b855fd84b24bdc02c931104d24be4afe9643261a067c0438003089a575495d444d833e1c7c02c83330b5e056cad5892113fe1132b21d31104b24bdc02c95fd04d24be4b0596098332021aafec90b2bfa277c1969608aa17108c391849d2a1559060b381bcac7f1bbc98a563d89d2192a1a8c05b12710d3e1a78351077558ee3ee961eac7316ac22f563792fa286ab1ac8951cd158ce51089eb0d8158c63cf8f34942b287c50a562f83364c32b16c59d063220dab15c18d254958a634c9318ac4f084c02c956d8e3a55b2b12c7570f19588e249874eac431064018842eac3f1d5c3db560992965832a79c1a329e5200e38f821304760a9c20d8802ac0f1084b0448038e46581c36a88030d821e8c98987dd0f6d5746ae88788ac3b2024b0cc8831061585e4838a2113125864a69849325fa1064018842f085a573c2ba96170ada136498a92a5262e472418c833f008e4aec0d19580ac2f1064b0b561b8bae192ab0cc0590426241c4858a2113be26244a5823d0d7e1c7498b94d309264bf4b0bc031085e573c2ba8861262a0c649525613865a0cccb0996158bb24aeab09c7250846117442f849310124bf4b089314aaaf4bf4249845a9097555c4c4484790961af442356118062573a430c031085e573c2b693150dee2182b07c1e3244d58260279608ac1b084c38f823cac1700a4018802d254a4bf42ca84210df258262548442abfb1c8c38f82130836241c486890b2bfa28844be89df0fd227ac4cc894b2626581c3a988030d81581e20d82130e3e08f4228832d0b56217aafec71f0426106c483890d121628844be89df13d626644a58451047616ac15395fcac0b265caf6823aabfb217c36a88030f6e1b043a993129273106c38d85ad08a10a7614e89392bfa44e4037930508e24c3413392f92c0756e498a806d25ee01ac95d800d00320ccc0c195fb2b3e4a944a181af0b2a287c09f896b2c030be41b755fd81de11d49138075260924e602995fd227201bc0368069260a4bdc49c922723ba287c4f8873eabfb4c4402980ef244e01cc03a92f7127257f450f89f10e7a1f0498995ff8592038aafec213128608ec15380e2a3bb084c8ee55b1ab622532afdc333060a57e6066959ea3bf003400e87030ecf164c221429da622014c97e91df227200c424080ef244e01cc03a807125ee24e498292bb0ece0604ad24293853a0a4c1dd55f7a94e264a8efd1df00a601b4037893900d64aec97b800300d2489c0f193ed2beb099c97c55f3801a0064af8c597063204fa9f6c21303060ccc0aa93ed0479477e97e806f260a01a4913806d25ee01ac95d89392622014c8ef55ef90ba217c3948620abdb277c4a555eb8c7613f28efc21308ce477c3b3c21308ce106439e87bf0f821f3498993192bd625144a68a2112fa27ac4c48999085a1144ad487670b564c5c36087291146200c42c55eb842608f4ad9823b065a4c5c15387291146563caf4c6d50f69579e14f80c7099e13ec97e80310859578e00680170dc6578aaf2d5e10e7e578e98886e7053e4bf427d80c6abc31b8c39f55df80e257760779226abb71ca443186d50f79171e2e385c30c95576639f95d7aa7a27c2aeac02d254a041401892fd084256b4014902b204e03bc913809d004e087410d95d507760b14ab755d5853a07548e555d38f16574636a8830ab9f10643778573085d5736182811a889b106c4ca8909089a021c06b95ad2aea489aaa4c423092a5522ae5c70f10920dbc40185e385f220da2f0c5e10c72178aae4c04f0369571e03d94c4ab8b1814ae1c5610bbd570640487030dbd56f60bb84190dce11f4a9689f313ee28844ef8989121656f40d092a5007656fe2ba842eab7b44e401880870582015491355bb83064be2adcc7030b26552aa31c42128c556de02b815b0006021aadac181010d56ce19f959eab6325f44fc873aab5f1184248873f0dce4bf2ad6c02f00564722ad5c41b08a2055c9a08994ab531c6c2da8450ab4f) (q (ReplayFast.packedGroup 6 0x580489c92bb04aa4bdcb4281812d3b084c89c805b01021c4420d8087005200c401695ad25fa4a942ca963f13e627c45108a1f1312250c8ee95e70476489cb4dc2a72add5a16109913900b60204388890d121625f44ef89f91296567c11d832d2d361ca4a6d968523cd5a6e1539313055a5a6ab49ca1f23b959e610980810e22106c486890b12fa277c4cc89f91296113c11d82a72bc21d0498887bf0f3e4c4c394961eac33228c42c5601a5f244e402d80810e22106c39b826f2c0216ac2288991143e2414b0c92bb00ee59e2b0cc0810e22106c89c805b08a2264450f8905132e277c4fb8187010e00a4018802d2b5a4bf495285952c7d5806040873704de4be489c805b2c0201dcb0c897d121a59e60cc805b2d25586603b821901021c4420d899913f2286c227969f06a64c5cb4391e72bc21d0498a86b90dc21b9c98892fd0b2659e412686cf0e5a4c4c3e39619263159e63df832d048e2114b0f879b26250d4e03b821906a63092b00c0810e6e09bc97c913900b6106c95d81872c02021c0148003006200b4ad692fd254a59e4b4e93172b52575cb1f569da272061c10c805b08361cc4b4e963f13e627c45108a1f13122644af3824d2d3f0b0416192272cca4c4aaf3d1390102005caf195e705395a76040871108360cb4120963f13e2287c48f899102aa113c06b969b81c6489ab1fc42101021c448f395e10dc258fc9885601a2724be495d818701021cdc137805b08362434485897d13be26644fc89712b524c5c39891e70dc21b94373931525fa20242c9885f106e0cb4b0056998dfa5872b4bc713042608f44a6897d2a0b27e450d95049213243449295b682ff015cb4a890902fd53fea96873f25fa1b9498a831929fd5a560168195010d5a4eaea8086ad131cbc2119688ad2316bc228568f80f21172a58c05300b252c497b568d80f21162b45c08100f6477c97b95fb26295a2603d845e9387270c50e89d6ad0f1b948f3562d90121c0cb1656858dca4c52ab8c7572ae15a0e3ac864aad034a94016967f831a021ab3ed49923cd59ee38795ae92a325444865679810211d420d856d0b2a594c97e8031085e212c043417f820205fc0ad56478baa591ab3ac461298d582603c96088b17162c3255651884601e42ec845ca9f7018ca2b530f884659d2040d4fb261e1c94040846108465944b3ac06f08b559ae2ce8442aca344e4a7d966b2ca116a602c871d0b515946a7d808108c2534c987564f884601ec22d54fbac9e53ec029930501021184987847308d24c3497e91df2aba4c5495296750e4e1c8c97b93172cee594497c567783260c14b395675a60a020423492fd261e1be4230874f2ca253ec00e800d261e4c14040846925fa1be42308443088219a4239930d2aba4a948ef931520564be419383050fe61ff4988888b263221dc7175673866a0334ab654fba9f65946134930eac1706acb2855dd803e039aa7dd30501024c3ca7d930d08e65772a7dd30f29f657761359138a9f74c14040930f08d24bf4aae94fb2bb957362c98618aabb1be4aae54fba60a573497b930f010211a497e86f925f2582c0338461254a064cb3986d30e464c5cab6894514422464ada84210096027422180270ada164c07f94fb023559ce982930f010211a497e86f908c21d3c16c9671aade56d2b37d56d100a284e4a6882512fa284a430c06710c159b646896078d1a1ac2ae6c259261d55762ca960692e728cc4b9839a921324844ff8908923b0cdc2c9955d262a2474402897d14362122aaec56d0b2a164c952931502025732040c0812aba01bc89c966b80ea5772b11c7252c4559a6b29954b25f9599e0ca85770bf55576987808104d25572b30c80910b1557613592f9260a014c89c955d261a096497b95572bbe4aeaaabc5af2aad557697c80532aba01dc03892f7244e582c0cc871f0836565c04382a7055a2434485931312fa277c3f487211332252c228956d2c1a16ac98b832d0f6e1b5442f555dac164be402992bb2aba598497b555d830e5572b32c7170a2622a2b31c6d50f6d555e20d9556aabb021caae965eacc301ccaee55578e3e555cb2fc3332c1959760d7965b8082025a040c0812c9f44e4135930eac6f250c50f896b06e116a6ab68805109258dc4a645a58b4a18c42d4564b80ce593ab21d2a525f24c541938305183158be0c892a48233074408c56178842110aac3c18f2549555e35f845090c35834ab6832d2c864c5a35dc66d03b513e636287b6889b55bc9134081a61e113427c808125765824b174081889a13e4b2592f904ba4bdc35d93170102555c43046bbac964be40bb950b261a06540c492a5257604142ec834d02e113e613492f909f21134aab961704b2021c97b890b13be252cb2b956d25764c5caab872508461aec35b85d908ba124c97e86ef262a202442f832d06a64bdc02c95870479596619b8848acaf1aec35b9655866608f2b1fc4fb088957f6210804b2bf91136226962f02ee13e4370819925f203d40c0818d23924aec95281052ca6011cb03813f25fa0c64b1f56538b2a165cb1f92fcaca317341a6816eabdb0c642cb8836889b11349824315862a0c3c1dd444d89f21adc12c826925ee4be422695ecac9f24e435f956cabdb016c0438905143e477491395ed013a56d2ab6c2132ad9593607491c8ac2b0cd41999615262d) (ReplayFast.packedGroup 6 0x27c44fb8a1f13be250c48595b5010e3ac497b51d581021cdc612c21904dd0d1697c8951057a4c3489c819f01020d042d592a52d2a2434485897d13be27444fc8a1b1296599c2fe93150d2630942ec85d700f24c5c387956d068a1cfcaf0874125ee0cb435c93110f7e0864399824d1086475416b951311764c6444188e4984b0d042d582bd261a44e497c819f01024a94b4a8905143e247c48589df1296254495d87672b6a05fc080931725ee0cb40ab821900f63094160960e92a30af49869139033e02041a085ab0e6e4c1425f841b0e22016c22894e7132e264497e89df143e27dc482873f2bc2021c37093112bfa56b21a0c2bd261a44e404083412aae254498b870f2a0a068c08295af00f20954a7992f7065a084c02c823d129a25f44fc94feab5f02044a89317057a4c3439b9305097e16b475f5505868244e412a92f700b2555c89c82bd261a254498b92a52a0a4c1403c8423032a0204387969529ce243497e897d13f21cfcaf087410dc21b9498887bf262a117c22c86cf0d9a1cac98988f32632220c3c484331061138e040829f09f6138c3c688830eae569698c88f32625541602d89392aa65a524a8d557068244e41a68951254a577ca7949518682555c1a682bd261a44e40409505260a1cbca6d8255262a4bdc372871300b21cfc4a89694aa0b0654016808100b6569cb4a86e52cf24c54a8292f6aaaf0af4986913901024aec02b95a525ee555c98b85b1067e5a5aaabd2bb2b5e44e415e930d03120d0402b95a525ee555c04395ad00520014b4a92a501021c4ca7392fd0e5e56f44f98a211312579c04092bb2b5e1cbcad292f70e2644e415e930d00ae0624a7392fd0842117aadec421010257940108908ab5f0af498680810e6e4c1425f85af1d7d555e0408713121a242c4be89df13f2252c39f95b30dca4c5caab9314ab4b09541a055578102541497b8713121a242c4be89df1332252cacf832d29b61cbc982950788365a42a82c7310696536aa73c0312b4a54b2a59d02b204e15b4a7383052a124c528eac21905861d5c12687b5065a224c42244e3853e138a1a0c0810e6e0d0413747678b621d9a758d5ad227203bc91382c12add0d061a08eaf80f652ca6e1c1090c952d6eaf488588b37166c8ea4909809e020439f95e10dc21b94988931510121674ae084450ef220c21a0c2bd261a44e497c819f01021cdc98284bf00b60d0495d8b5b262e242497b9679185f021caef95d496b7016c0408711033e24e42d6899713222d6c4ef8a1f13ee24144e5873f2a5a021c2fd86e125fa00a4a834909a2724c1402d80810e220af439b84bf261a4be40cf83532d460b64160969f2626489c4cb851313be30bc75889f72b7a1f0439f964d25fa4c4437095fc868344e4982805b057a020439b84bf261a067caab85af25ee58046e182c10586489c98985131d5d0af689c8081057a0d042d585c90b964c5c95d876725f252c41a2897d121a249448454b1867e5a12484c1812b6d1d9e19b8187068a25f448443458e1e54121a0d13906820d1402c9684868b0d0415e913901020d1495d876729624c5c38795af2d01578e10982ad047556be03c81ab010253cc196834925ee084c11e894d12fa27e439f95af2ca61862a58c767057a0d1495d8079068244e4397834d2c56578a3b3c2bd068a4aec03c83410356108c040890d121652c44be89df25ee27e44a582130e2608f4196817100221cfcad786e10dca1b9c98a876725f9573620c842e868b0d0415e9139010259541a2968925ee1c4cb3d93172b6625344be89f90e7e56bc37286e7262a573497e567ba272595415e872f2cf55a2689c9655057a1cccb3dc1812bc5595615e8081121a242c4be89df13f2252ca5892f70e2656ccacf9317065a1cbca6d93152c8b1b9439f54b184aa0d0615e8423227252c404092f9057a1cdc1a0960b8e6609ba1a0c34122720664af1c2bd084644e40408087006200b4ad692fd254a12442ca951b08ba13ecaf1829c86830af42119139010224341a0897d00a6016402b805513f24bdc95d92270e660b0422e83532c150d0615e842301022434485897d13be27e44a5834100f2591498b870f2ada56bc97b873308b95916040872f2ca256bc386871326265a8c97b563f842608f21a0c90b13be252c486897d13f20af42118081257656d497b807b0e660d0422e960bacf64c5aadac2130e2659521a0d689057b44e4040930508361c4402d82bd0b5611444cb89df13ee479c37286e7262a4bf42c983412b69580615380810e22106c89c805b08a2264450f8905132628844c480870052000cad695ab089b579c06a844c868b05dc0d89644857b4c14b00913900b6582c98b96a525765a9c97b96a9057a5804b4e913900b6020438896a1244e59341a2969313e10d16040968723ce4c5437392fd0b260d06025963e857b0204388841b2056409c1968345068258344a6897d133227e450d844f2d0e479c3a093150d721b8437387bf108a4bf4449879b0b264c4c0729485057a20c441b83dd07755aa6b5392f704264c14b0096a5257606ac89c805b01021c4448589df129608f4196816ead4f4c1412a9600ad4b582c98b93052c0244e402d88032d0b095497b560ba60a582cb4256a385860d4ab05d60b2c015a86038962ba9e658aab02c2132cca0ab4b025685a60a)))) (q (q (ReplayFast.packedGroup 6 0x186e04084710e22479cb4395e112121b8498a93110e521674b0e95a48b1b084c20d8943132208f4228832d0b5605c21a2c34502ad056e14e815703be01040d793050b1a1184040846725fa1654aa5861b08ae4bdc30c868b0b561084a8d86630d96166495d902b204e4be419995b5184625241ad89ff0b822484b01864b02b6132407f80268b3301047ed458d88ae4bdc2b88579853a4be22b8c57102ae06bc04087110e7e27c450f89432b6a4aec035810510c110b601b80b3085915c60ab80810dc21b9cb3444e38e525862221d5550e79077e0ef829d84ce055a0efd2a501024c1438892f9053a4c3422b92f709c6020497c930d08e2592c98b87110836077c22889971322277c50f89f713961cfcb4395e10bf617f43709315262215b434c961d2631077e2d581df02ae01ac04092f9261a11c4b259317254a50d422193152d0e0c142bb89f513fe25bc4e78373041e17fa221c15701021c44952930d08e2113497e804508421c0c221856d0b1a16642bc95fd262257844f88571143e0cb44a1960c8af34a9481391c90d76074465045718426020423887112056409c4f889f5143e27fc4a189cf047617fc1538699263221748ee88a5244e192c05180e083bf4c3497c92a501021c4422b92f703be138e95d85af28ad077e98680810e224a94238845725ee113497e9027089e287c4f8873f2d0e1d04af086e1262a1efc98884e3239207440ef86bb17c1077e0ef8156889f084c04087110836250c4c8823d08a20cb42d5816e889b00eca96949912a1077e21080450886077c0ab429da5f24a94040930502ae0a7423392fd2b724c5422681a92576115cafd92f6889b4a9497c815701024c1423392fd2b724c54182832718390a762f392f9254a0204982871102ae40a4812829d257606a422692fd0dce115c97b884323ce10be01d841b13e627c45108a1f13122644216842f08a2113c2bc85710cfe131431689c30b75210eab68793aaaa1cfa22bc25702ad11360ab95b90956590a14ed2a525f24c140ab829d068b095c97b4341abae1cf214ec08102ae56d4afd894d262a25f4adc89f925fa1b9c8f3424d8ce21e4a0abd1390102055c230848108ea122497e9305261a1084126805300b2015c97b92bb0e66566a126d1390102055c24092fd084212249868475260a1184126829d0b2a013c22186c30e064c5422b85ab0b92172c98b92bb0e1e52c44028849143227fc4a4959f2d090a7689c808102ae120497e8489261a11d49828461053a172c210968c853b44e4952824d0102055c244930d08ea4c1423092bb020205ec14e85ab0b924c5ca58815b124227fc4a4959f2b8e4bda14ec0812272055c244930d08ea4c1424092fd08c20d0403a91df244e4c54372829c8683020489c815708ea4c14230848125fa108422c42bd8e5e480214ec29d01d21bfcafe91c8849b44e4040815709024bf42108489261a11d49828461049a165402784430d860af495d85cb2d1d0af689c808102ae120497e842109124c34126859508c2013c2218703262a1b0c23a930525f20af42d585c9262e0cdc2d4964f25ed0af689c808102ae120497e842109124c34126859508c2013c22186ff0d861b8423a9305053a1172126c15708c244e4040848125fa11d49828489261a108412685cb2d19093697c9139254a064c01681570102120497e8475260a122498692bb020209342d585c9262e1c3c19b891d02b62494491897d13be286c4b88849100a4c5438195ca849b055c2308081227211d498292f9254a064c24092fd09124c3495d968b08421cdcb05845c82ff289c4dc4157a272246497b80590102246497b8713068a108c1a082bd261a44e40bf92a502ae4aec2e885d7049a4bf475889f713be242c0cd8c2e849b02040cd94e682af05fc9529139057a4c34126891925ee0204389818929ce4bf40ab873f0e82578437086e50f7e4c4498a84e32b5a021c48589df129656ccb16931682af05fc952808122720af4986834112324bdc389818929ce4bf402782130b5627cc4f889f71442287c4ef8989123e250c485823b010e0a9c00280032b5a11340ab417fa2720af49868341049a0d1448c92f701021c4c2d581952d2a24344be89d113f2286c2fe873f0e821a4c35c87bf02fe4aec2ec93171086224c45d93190826239a0bfd139057a4c341a0891925ee02040ca9695121a25f42d589d12cce4c5448589df129617f4ad9931702fe58a248cc255049905fe0c48809010200b4b4a817f0202241c486832d144225f4ac78989123227e4989870d12a24bf48ea93110dc61f0439e51d58e065874441856d1d9e0be408d495188321b9cadf4345868216ac15e930d2272020439b9305097e106c388805b08a2265c4c889df143e27dc48296872d2a4c5495291e72a5a1b8497e8421009e59aa126d139049a014c02c805525ee489c1609670849b4be44a88423057a4c3489c819f01020d041a2824d0ba217642eb93170e1e539c97e8eb113ee277c4858c2e9d63013c040902b204e1cfcaf086e10dca4c4498a859d088a53acb1e424da5f225440408737049a1d9e03d826e849b0d0404082bd261a4be44a8913925761d9c98b91d50e5e0d14211819f1d6253cc35b870d0e261d0c98992f70f7e0b0c126885501c953ce04094e712124bf2758c08122720af498692bb033e) (q (ReplayFast.packedGroup 6 0x54f4a6689f10bfe479c2b686e12c2d3ac64339442985f0194ad54b5b8e264fb2519c7132b39289e02c9596944311d4ad34915842e245250fc8672a4d2876433947e885b106421648438e26210a50cc72916b5283638b9604940f0164b3949ff879a47ca4f7c0512b1527b61e6946e82b710840ad49e7836257c24f2c4712d0d16a619a85a893bf0164b3b49dd80c6595a401c0671005276e20d95a893b3019cb2f49d7842254424eac8672a49223e447862093a72344a5049858ce251ea440c8671101089e1088226844b084411241d38386074a218c4190861079e0e281e6847f084c11f4237842608da228c41b08a108ee109823a8473084c11c489b90d2226a450c86911412276434889c8797219c1e5487d90ce21f243fc86710fd227e434889e914b11f44524103930a040a49ac985126925d64f389749367279c4f249a993ce26ca4bec9e7135123de4be88f6921b25f448648f593be23d24cbc9df132d269e50389a6933f281c4cf4913940e244a403ca1d100d25a650e8968922f289c48b48eb944e23aa4d1ca27134525de519897693a327fc50c400b943e002a403ca0d100d1b064f786c0939f27b4360462d93ba18b24e6c9d70c59272e4ec862c92ef274c316497593b618b248bc9d50c590e6e4bb839a91d725d41cd4103922e040a005c8eb001523d647a800a91ef23dc00549c391061bf4ae949b98daa1e2a4c8c71f00ce142c45446bb83921aea4c4c0612cc925e60d895f292e3180493b496f80ce58321aec42306b90d4623983508657108c1954951842e475a111c6ed04452536213955a9287019cab3475d884a1d72497c86d2a392496210951a924721bc497491f80f2536248ec42129d5246603c94d092130724a1e48ed8cc652b2086c1cb0219205643888148507086c14148ab90de22aa456c86f115922be43788ae899b109426641d9839207620edc1c903b507860e481e08463085c118443f884210fa222c42108891d8e4398762911b21b4446488b90da222a22ec42308b90bde10e82f68ad7109c2b5489190da2242220c421088110f6210843c8af31cbcb28445f880654a222dc07b295d116621094de868b0184033921e82b713cc220408181024c140ad80670689055e2b085da82ab0be48fd408182ae0554afa8157093e4c340ce808082ab0204211815702aa01ac22c85cb261a06742bc408188be055c0aa806b298a15e40aa845f0846055c03584590b964c3404092f70e26242448c92f708be108c0ab815500d61164b0a80810b964c34476815502ae0684952845f084601ac22c816108b61b0c36985d7008a55242208027099252ca48cd2f708be108c0ab815500d61164b0a808108b61cac98985cb261a1b0c2d59515262e1c4cab69697129a250c23e897d143e4bf44e889f9143625acaa48849108e0dc42b686b91126225420385f90e764c6434987bf11cd242604b804500824bf4952844d88fa1132476d2fd08fa247222fc15702aa127c986891925ee096c97c8909034204140208733123e020424a92fd0dce1184211806b2a2a117c98b85ab0e1e1cfc47689f506de27fc17c89cf29da04fa484c157093e4c3448c92f70e66020424a92fd08c2108c0aa806b254a15d4452898914422734484491981021c4c48f8157092a4bf4373849f261a11840aa891d2a2a4c5c48c8041020a248c49285ab293a15b42b9813f262a0be418c92f911da0dba492c155020a055c020891f0102125497e86e708c201ac0b8873f299e27d42b689ff027e25bc17c837706de4be2491c08112431b9c11ec71304261e4c11e491988c202040ab849525fa1c4c24f89192619247e0408157092a4bf424f930d08c20554035832d012a545498b870f089a5304952491d81021c4c0aa81570342246622692a482ab055c12b81549217179c08781b882ab055c133815490c318b41cd886113b517ee23e895088af1cbca63444f884616ac22c4155a5764bdc031815b01024be4227833308c2567c4a18949143e27fc4b5892102aa4c340c5837108ae07dc0ae44578846242c0ab4155a5764bdc97c83330102567c4a489ff1242250c50f896b00c6056c0ab829d06b656ec1b88457035e4a9408081f702a9115e97b92f90666308a227c44f261a4aec0ad842302ae020497c818b08ae4bdc10987130666557c4a6897d13a227e4a96873f25fa1b8424a95490ada17ec485c5ab0b620d7498b4909ac7217ea452c03b12a1113e0ab8267089d1a6603785998e56531a227c08102ae056c14e93170e1e127c227806f25f2210ca6292f6853b127c21185c906b9056e0ad829d261a58bc0ab8599257602040ad8177204e010408286990dc21b9437186e7262a4c4497e859d084204ec22294eb09f651aa34cc599257604140ab806b01024c1414e930d08e20d140ad81770b1b1c442c694f523cd166614e930d030a056a2b8c6ff2bf90a7614e815b25f215c4230958702ae4be40bb85990d3115c61a292f902b64c142b8958690c3279c4bc469983064aea30dc2f9027d113e0ab80810dca1b9c98a95b925f9077e4be894c82b7077c04093050e22106c0ab815b261a11c422781ad03424be495d85af08a2265c4ef894b08ae56d497b444f81024c140ad930d08e2077c39b8345186612dc14e8a6914da020423892f92c964c5c30d89f1143e250cada844f2575) (ReplayFast.packedGroup 6 0x53344fb8d15094e4ec4373953f099e10b4a6b8554885b1efc39c411981265014005929503c60174020849b04d6095c133826328464d3c9bd931f2b6a0ccc5ad86e9128a000c11e94dd08fa08949d88303261a50b2049c00b01e64a52005c06904d6095c1339423269e4dec08c84952762024c005847908fa119ca02941f27c2597495b94c9123e16aca7d92ee8017024c24a93b104c64c7c135942328fe481c01a86e904ce4dec12b800b28ae10b402094050f7e4adca97893f131a54fc2678552812712549d884610126002a24ac263263e09aca1186e90232099c9bd8257269e01a42778461012a12549f0946f00ce08f44f8833313d64bbc00f858c89df0114131931f04d6508ca3f9207006a1ba4133937b04ae4d3c034809709de4adc98681a1285a4bbc1818063044a1eecada44ef84ce4dec135942300d2095c9a7891b283e011404b817704c64c7c374811921ce438c180952f127a5374a7889f306de51bc39d8333090611c43df92ef280a4f842a98557299213bc272868b29c9246e022809702ee56e4b2e81a92941229648d893c8017002c056c26b2845002ea59841928fe1b9c90380370016507c0d781b303524adc9bd92ef0202095c9a7821300c656d44a294a711de02b4a9f41198e2603fe12b934e8017002ca3f9207006e52cc0bb80ff295a4adc45285751316246c08c54ada96606b49bd8257295a4d3aa59c069012e09ac12b9423269e51fc0058713240e007ca3789f313e2529c4f584d727c2126ca02400ba8fe481c12b934f0e26002ca0284d7294e27cca37502b8b2e04fa005d47f240e095c1338263263e00d4374934f26f601a4a59849b012a4f84033902b0016163497754b38dd21c4c04b94ad256e53a4a9754b193e61cfaa57c6a9285d52b60d092ef00c60ccc490442d806a1ba49a78713254a27cca5394dd085a54eaa50d2ef256e57eca16549d82560f6c3389436a0571b9c815547f80d255d2a3dc2c901c151be131931f0dd21cfaa35c2c92add515e0218041007e4c7c95b920709ae263c15f952f04ce4dea30dc03d2b9a08942b6861aa87b4a5407994048bff1c4c11d450780b25a52280c5010c66141a0a7c7b913d625bc00f85fe80171c7c033821308361ee4a9e89eb12de114404c814f001527ae38f80670f7227ac11d42cb85961cb4a6152f9a5f2135a2c8c71113e627c4a53953d2a6614a4454458b8b22162a98ac0652a0d48c614b875b24410e6e4aa839aa45f0bb4190522b8b3a1112913c6cd0f11097e12b825ea443027c141521f8ce24fb226ac4d52a6524e620183ba8bfb24e42d685fc9117199444552118dfe1e22906c0632b6947ce39594b484bf09ac12f43458cc2168212fc08104be03cc915425f868a099c12f8461262a487c91080630e2656d4199894b132e08f423086e50dce48bc91195b9092a48a4a839224868b099c12f8081262a484490f922b24424834912834504ce48849069225012a11840b78713065a58fc8f987b913e214cc35b520d8e26023404a809308c2127c24a922924461134a96920d13ea0414a788171065a2484a67856d027e0be40ce836ea4031c4445486e72bb146e6196823ca05727c48f345ff865a05c212fc25704bd135e01b84d686bb1bbcae6425f84d64c5491585ff04be0204908921f06ba4894133922103061c4c0318267244256d44a5899708a216bc914931b0f7227c4a1e920d008214cc952873d24461b8447bc5952c2d0d76031806f06ba49dc918922d0f9228cc133922084bf020498a88f7243e01b4814825f244d23de2ff93152422020447b902b24024c048dc955d241a56e491792250e3e09b4910832702fa0c14a7d844918354806913922b240201bc1ae92770e2656e4918922d245e0cfc3e486e52b62567aa21c39d06bd47ee02286f9088140ae982808104d640aa47bc8f7262a4c142ff91fb04ae484490f808102ee48940d7920d03664884a1e826b245550f638f80652b6a57ec98d89450f7248bca5389f12b72488c01d92a50a4e54ca9f6c3d5286d23de135930523f605dc2ff8081262a484491588f7245117f64ca94cd0bf94c6e19991f2a3f702048fd930501e646e298cc7e50e9d47ee2ff8081262a48448fd826b244d47ee0bb806f204e40a48fd922b243e06bc0d995b9241a4884afd922ea62f1c8cb30531581e60202989c67103b54c462d0864109fd27e631d86ac91ef489403285af0e2211444ca94cd0d2e17f23a1c441087e1c0c2d1474191ee27e235bc7430d6e1d02986c59d28c54c1603794c8a60301bc81352fd8992029a810d0212046192a8dcd22508c6488a2ffc0810bfe00fc8dc52f9a9324a928ebd1d7261211e497d52f7a54a1b9c01d89f3294e573295dc71111514a96373873ca4ef1cac22e5227a45611b49125201a45611e491151fba452120c91551f39286477635f896e89af135ca9951d788da118c9805139a272250a8e4c6ff088117fe12b85fea04b520ca9a45ff84d6472403594c90102025c0bb81a90342475c1a280f3243e48a4906922b0e3e1a5c2269223204a14cc3a089f5299a17fc2b685772c2e1c0c91751d7810203cc91251d58cce076a8dcc0f301f246e28e4c26b00d65324040902b0352025a815d02b260e11b498d51399332077c11d502b890611ac98450298e661172813c72508b9409638888a9132a))) (q (ReplayFast.packedGroup 6 0x53b48d655df93de01d4056872b296a000c8d6819f030e507c2e592eeabb31c4c02c85ff2c7e0ba41f795caabaf27bc03a80ad000646b4aeac0f72ba751ac90355cb91d6257415a55c1ab4627dc8f355678a6614fcab355bf8d1a22b2425c0750b3117ee0169695109617ea1aec57b06b956f647f89caab77000c8d695a3132e021c98a80310056507c9d892072b5f1c1c251815aab5b568c4fb95ab8e261cfaad4c2a72a19569e389952cab4b16aca8f559d8daa20daacdc2dd0461565e62b8c5d116a317aac7c973129e0a42ac5c2f9036204f2ac3c6cf2cc5559ea9f95f71285051e3838146aabf11bc234940527621f9c0b95559aab2089230dc6f30c35556e230874e901b203417b5557a9e20dbaaa4c9c10b6d54a6025843e91ef124447b55278dca00b4a92c1931441175e2eb94b4a52b1c1c028844493df27bc94a55078062021aa62c7bf0d6d52be36a86c5106d171637495268b7f5914a16414780a2585a055c41b0422015c01589f313e227dca6e953d2b46275c2288087028e02ac47740ad815a53a2217c5c50b7e192a056c0ad2846000c8d6842f08c2121c23a8489090250149f0941f2762012c279851108b210fc37086c30e064c7c2b68595123250b401792b725de0c1c0bd81010237046c112542f81f65012a14c26126f510be21793e1261b27bc94a80752ae927be00180ef2359245615685fe8c2f24540614511891e056a217c003235a016ca1480ad28461c3487090e50a2200a40258049008e4ec498f92b70dce185c39e92f713ee15d4ad1842f131f05ec0434617800646b402d86172b4659fa30bc0ad284650a43e3942f0f7e1b9c4a5893f2942275c9bd828508260b9412a82a70bfe4d3a288c003235a5314a1480ad28461c3400191ad013a5344a0295250a2200bc018802d263e4ec495b870709e6056cabc84a313de507c038931525dd1446a148003235a016c05694230e1a549445485110a1e1144a689405015243848728617256e06340438907294e5374a8393b109e655e4a5d828507be275ca1b931f0cda1c1c2224617a85202b4a11870d000646b402d952508a216ac45485110a1e5344a02809d0152438487295292a92507c2cb930d2762541c4c794a7121a27cc04392a502ee1f1ca578616a61b128c98655078dce541aaa4c003235a016ca1480ad28461c340cd9315010e4bbc482807101c227ac160934eaa5350a400191ad00b602b4a11870d2a4a22a4288850f08a25344a1686e52a52507c0cd8a20aa5302b4a11942d0dca501405490e121ca54a44f994a72a0e4ec427984a32a6b16544925529815a508ca1686e52852549e386873eaa4b5344a02809d000646b402d9429015a508c3868999132e24344fb9525010e06640c0818d0412082c0cd937b25de4adca0f8071020a279ca1686e50e7a1f1ca1786a908262d045a18026aa4b02b4a118003235a00bc018802d263e4ec495b870709e6056c22284a30b3a507c4f2942caa3b0984a6c937a86831c343e485090681546e37c84a502b55446027930c82b7012c0ad5507ab9a54fc32a855d2a0b1384a7fc9a7139553ce18194f2a9fb01e4a6954f58de654faa79c6f1044953b60cd8086a9d703d490340ad815a53a6a679206a9cf0bb41ac54e5a9fa0dbaa6fc003235a0164452c259269d046e452811a815b09a49bd94d9285209649a78719000646b402c8265263e09a49bd80ad047651bc15382ad25de537c94a40ad800646b4017894b2b46021c23080ad29ca4f82056c003235a02b4234804b2761539600191ad0e4a0caca6254df80e255baa6cc003033246b2a6bc2a72271534600180fb2359533e00180f5235902b600191ad08c211bc23480aca98b03bc94a54b3800606048d654ad83523f6a1a0c3411151528601d8301044951be03183332c7d515e2e59304a87b1aa42ab5319937627325adc03d08ce2d6c112442d885a27ca68ac62f0bbd30be0b0810c983f53744f9873c96b753744f991e6923718e43564739931e0afc11244efa9e20dca24ac5752b9904662e8961a81ff0c04a9794fd06e502b6a0293b10df2056a005c7212631000e07f800b00064adc135826704c6508c9bd931f0e2654bca70946e81271ba4a74400b80164a5402f8003256e024ca02849504ce4dec05693b10076098c98f86f30602089449b87b904d6508c38995b508ce08ec97793e1055a24643959428815b1184049940500164a54056931f08b213cc08c40ad80064adc230849504ce4decadc942d060a002c94a805f00721bc411289370f7202b448d95b500d64bba24ac46100164a5402f8003256e507c135942308e21c4c9f0806f04ce098c9bd931f2a5e24dc3dc823b055a1664a14411981d6481a001c003283e04649f0806f093e597208cc003283e06bc0208257269e0464b2e826700d609ac131937b06b64bbca11931f13b21ba44a294dd092a11b4233940527624c342ca942d087e0c0c2798225006a481a24ac3330306307a08cc003283e12ac9d884b5284612c4a02800b252a0184230850b2401000e020800b252a000c977806b0342041408c93e100c2025c230826b04ae098ca11934f263e1ba42c6411980d60462216d4dd044904660058097093650f2001c0ad02324f842d785e7028a1784049940500164a540f1818508e21c4498a8c2f132626544cb8003294e) (q (ReplayFast.packedGroup 6 0x58e6407856aac5f0f4420a544782a62284a2381e6986730cc0f88d16ac0f2354b03562d8f4a4a42b15c54d0cc659b28d6c661235958a61ea8414ac3b1c143808890ac3709cc14856198ee2196c440561587c652a2b07c65b13a958361f181dcac070f04b01898108160e541c98291061625a44a95603a94a259cb01534f903a4d3ab05c4c509c157f645e95fcac0b1a2c358560385220e5c18556018dfa5892afec3ed0f3657de342942cabeb26ec2c055f38496313a754c6851d5121f61e4881d10f90c3e1878d16a84750b43eb86272846280a516c3e1145957c634383f91d5157a61148320abcf1e7444f55e58dfe585aaefc90310f957763328ca2abaf449426d55d38cce574aaeac68d119a1abaae9c909286e011c05b811d004d56ee0d886aea69f0f249a7887caabf18243594a2d8cca28b2aa9c70308810c3e18781f71cd953ae2b2810c945b235c5164ea98f36227a187cec11d52523c1e981c9121a199c18794369d533aa476554e9870e02240de4879a89621e2a72c3d3119e537ea4a8673053e52a2a6cc12b06493aa67548ec0a9a315842ee4ec183f23b02a67c68b0c121aba754cea9291d52ce262851aa92327e4281548f83d63282a17c79d28593aa633383d3121a50fc17082d3053e50bca548ec51d9222d475454518aa61acaa17cec511b622cc7648ea98d120fe46e280d50f3a227c51b895f056a0e3475483438a7e287a187c3d310de0ffc34688d5052622b420a8811020e0c3c1a182f6945b1e04a5449b3945a26cc34d542da922227aa14cf7d0302404aa11c9a309c14bbe434884105d24bbaa0fc72f2a3d16ce06d868710d21e9428d89af136a23fc48b8935146e079c2d988a0a80b26c428a53e18f4a227a498c68702a6112449881e6a763210478f537b8d9a1d3a9a7d48f06154c7e44f89b10a354c36af787292cc54c0609b943699771dc465d497592ea28e2977d59111414b063428449108217ac2ae85b6a56f199c9f6489d908222728d6c68b2359481ea7f84daa35b1804357496392c626d24e3c9c714714526397930ea24b25f451650e7899a192a872ca2b134e1382870c5a30b3e40ae02791c89da31b543c449ef8b2e20d24cccccf016a31aa4cac8ff0a2d24363338a1691f3362c76880b5195522963338c648fd301e4a6445bf87f60df420a44a1894216fc0338065224116fe250914900c64492250c05700b2016c960433180b211cc38f80872aa61142166c1a117e50b2e2509300854353cc18194e484a304140d280472055075e01e94f3293e573a056c047028207240eb864a800702b44f78251059a212c9f080030e3e2292001c00325de02b44f782cd10964f84128825904d20b2c9a7937b120a1ee44ec4003800616fc48680ad13de0b3442593e105420944067879521c2439403882cb120e2414a6e87b92a7608941e3825904d251ac9a7937b240e25bc11d82fb050e0cc4ae5400380064adc2df82cd0de61bc49d8951128590b2e47c890d04a209a4165937a80070944001826926f5000e47c85bf121a02b416682a104a2000c8d683010326021c48394dd044a1b8439087e90e9d23e605689ef059a212c9f082510e42000caaf91ac8b7f23e412844a980e25142166c251059a12a4a0f8461054216fcaf2890d84a2000c8d6802f11f3099498f474d8e3e08ea2dfc9050f72094416684a5280a124c9f089ef015a000c8d6825904d24d3c9bd89d925de01c4aea42cd84a21d343a58461015a1c844f78003235a4ec401882c904d209949bd931f0de61edc36a82cb120e529ca6e95cd29e608942b685e328590b2e1508003235a536404342a1a9be094600191ad29664c7c128805929d5094612893e1015a1cac4f780752cea52cc98f8003235a4c34903802b0542568c04395df28510a86a1182a127621b9c12893e1015a1cac4f780752cea52cc98f89f70e7e1c4ca7542a184a24f8405689ef1096123caeb9404852b041c17b4251a846000c8d6871108ea533c0148031005a00ac9d892b7240e0a54a118711000646b423a94cf0056481c12882a713de0274a59931f13ee53a4a6880e1280a01c4add92ee852b52cc98f870728465914a16831f053208c2128c9ef000646b4a67802b240e027401893b1084200b495b8029284611d438894b3263e085c056829508a226544cc934103be24342ff934f00e60944165802726f60cb408292ef030e56da14ac9ef000646b4a67802b240e02b4a358295000646b4a67802d256e00c49d8942308ea1c44a59931f13de00640398071269e4bbc2ff85af0f72507c4f8859511f216fa14ac003235a533c0159207005a4adc01893b10052508c23a871129664c7c4f780ad21ce438c0bb829500e601c49a792ef0bfe252cadd942e852b02743838421042e009c083811f04620a8414a83bb059a0382165c0730595533ea59931f299e53ae127934ea99f508c00191ad08ea52cc98f94cf120a53ac3dc89d9285153aea7592eeaa3b01c4aee8174a9d727bc0388003235a02b4a3594eaa9d352cca8e931ea99f000c8d6951d010d52cea1189ef019e02b43ca8003235a4384872802f299e4f8402d847529d201cc9a795d32966021aae9c6e9005e241c48294dd0f72275c11285ff078e09ccaec54b393de01c4a5992eea9d353a44f7946b0159533e4f780ad00ea533cae955e58006) (ReplayFast.packedGroup 6 0x3dcc24084690062432c84b87252dbe01e4825900d04ca40c43ff826928ca418486e818706660a82b77d4d500de425c233826b21955356a6a8f9f292e03ac7e256c5a92e3f12a6ad4d52196535c85696eb20fa5b1401f8f732ddb120418756c5a9aa432ca6b90ad2dda425c2cc90d90e1a108cb75907d0dce072c0e481cd29f2030cb6f802706560a1482582171f8a40c402f82ad007a5b12b76d4d521965bb418756eb80965baab76d4d7215a11d42338f7320fa00fcb75c4f32aed5356a6b90ad29aa09ac84b8f732dd609ac7b98f9f292e03a47e256ebaa3641f4b74c469061d535ea6b80f31f895b7e0e581cd043201ec01354d7adbe535ab62d6c52a75535ea4b8073209657fc84b871f00ce525c0348f7308de436428494d701c55b7eb6f8f9f0a425ba40e6807505a20372b74c649039218dc0e680c90186012c27e56e78392073414c80c2adbf5b7c07b8f72adc30b04b7056df81da5b7c7e256e58c261824a8f56e38dc61cf2b70c1cd00e6039ab6fc069292d5b767b380f91e815b6e32f83cf10fd3ee63d294469f2b3ee47ca80e901da3d9a7cacf4101e23e527dccf471f0e03dc7dc56d99ec611b423896bf1ece5aac7b556d7ad7e3dba198c1890b5e0cc2b69d6d72da6119c23e908eadaf41b483c847120e95b4eb699092ad531bfc02284a72d512e562d78b94adab15cc5ce56d388ca42e260fc6e9183d5b460e581cd084201140134a6394c62a5c0f48ad2ad9f3e0c4418f7aad9b064c1808c18ad7b128cb5e56cb8f36538ab64c7250e9d4dee37a937b0f195b1e3f886f509e21e343668172ad8b1eec11d56c3ad8611cc2349074ad8741b423f908ead030134b4056c18e421ecab5fcf6308ce3d7a838d6bf0902121c83856bf9ece11e47af56b98dfe5ae2b5ec59308795aee45687b2ad7313c4b1256b780b61142b5ac1cb0392013409d56b3863e0502b58d5711f055abe37f96a8ad5b1c3c39f4c3b8396073436d8c3aad571bfc25196a989e21102b53c05b2d4b067c04354f983960734a7c56a38d9a1e42acec4cf0ada0be4ace42bf857e1b02b50c6f50fe212bc3a7569f9c5e22e4718569d83960eac1d8816d02ea06ac1ab56938b5a0cc2b48c7c10e755a3e1c28320a9c35384111568d89b21204a9f501da03a01440228f52a03b3d7c021901c8efb039c7a347778eee1df436f568b884e108c2ee56898dfe1bf42cf5687a92a011c6e256858ac2180c2d05681863e3afab3fc421084a13f2b3dc6512c1520ae414882b0dbd59c613980d92ce159e636786c3106d59de26084b90e4a52d2b3ac517138b23fc4e2567187ee1e94616566b8172009ab32c7032a22585c05f81e0acab1814759564da726462c23493bcac4b1f84b1251a788f611e48d35615a73a45dc24393aeabbb1d64266548f87c62232a30c5c10c9551662ae85ed0b01439632d90e52c31515633996149b8b19cc6e24ec982560c9a760c6fd0f161b5441c4ebf8e0a08c2702c6731c091aee09686ba9d770f6cb2a430f861e5152755c24106b51eb646887ad1d553ad642a96649d6704b42d04eb182ca06f2755c405115d38d6333946c9c0b04ac6e24def8cca1a3446686b09b8b0f8ca1b4da587c6525427a892e9af31e9415a4d1981521382689c255059d328e34586090d5932761ff88d52cd130ce332964c86771e94a2c88a0861f0c3c19d49ff8d161aba476c27313fd0cee1718ec4821b04742b4810c861f345c7608c331a2e0c3cadd948e861f3b2c1878d17186635e419d88ed116a32741ea81dd121a02a41e6876d1d76195c43f8a2b12aa586c16b8dc4993b345c619833b11da0c3c6bc83cd0eda345c64e89d5916a1a241fc80d70a663ac2476cc8d11da2752646c3d711b616fa4eac1eb194523b61ea85bf11b63b2219dcd1707f20c3c6198d790f7e0cec0f58c8d07aa0774333890d286e38d4054812b1bde0f1c4ea8e3d11b632643b288ed07fa3694139879d19430354b0d82b512b6253a476c8db19321054b2881b111d927561e3876d116a195c43f8a2b12aa586c16b8da48677275419d4c9d9a26326a4eac79b1d6523b627a86b286770c3c68b8c331af20cec4ea88ed116622d40f580d71c0a34641eb8c99193a371465083fd286e06c420a4e058cce577264ec7bf28a21acc27a9495193532661eb94a891db35e434483f903d6035c079942d0eca1db43b788ed19320f54a304c99ac9a3ad24eac1eb288e1a241fc89d5146a24b445081e7107a051475f868b0c12177c3188e0493ab512464e868b0c12381432686670cc619946518c99116a2752702c68907f21abc35688b311b61484b31942d146e1db45028eaa993b511c75f433b9a2e1a241fc8869061e30cc6bc81c504e659acb389447056a25744b0895f03d624cc51b8c9d03ce22841ea8667286e0cec09588eb078e3812b38c0d51a2d59ae139860901aa1a2c34483f9056a25844af8933146e079cb3188a1028a22cc41e86af0c62177aa23c68907f22104a2355bb8cce0f54a1b83ff11aa1a34add8414acd30f441c18414abeb57d451456678f3a598ab32c16706b1598e1fc8689113d3aae459852107861f5c3b78eaaacbf1a34357565787fe233c20a4eb18f363ac4754565582560762b29c0db12c70ad44b1851aaca3236c44694a92c9f1bf4aced59d0f19593646d94a8ac87196c43f563d8212))))) (q (q (q (ReplayFast.packedGroup 6 0x41c4b5887f38fa63b12253c3330479124eab880aa862f10847b183a30c6e5b6423680131ece050c278878882e702ac37a87f302e61c84aad831701561fcc0b987210eae124c7b182591eae019cab590ca862f02ac0b987210fe6587c16884931ec605cc05587f30e42587c1648f470a163d9c12c8f5700ce0a9c3a6894504ca3d4c3ab86f52d8e3d7caad84a682e73ddcab483170e46124c7b182591eae019c05587f30dea07343a7846104d23d6c0b98f670a12432c98d82a71e9e075e03880e682e702ac37a87f30e4609a47ad82651ea61d3c23084930c7e0ec432281cd2d4205cc06f80e31ed63d7c03881d72be61774a6d8f7a862f55a47bb82591eae124c7b180ab0fe618fc1d583b10c8a07347bf88b1062e037c0388f4f06be179419f85b51caa1e6c72c431784b2124c18b8f7f1eae3d8c31f83ab076219147a7835f0bca0cfc2da8e46aad33ddc2498f6304b23d5c1da83ab1e8e0b3c15685131ba1124e12c80ab0926126437a87250fe61d3a85ec333093b078c66a44939eae1c9405587f30dea3d9c85e96131e8e017c28695691eee0a9c3ab82652d923d4c24e8f6b2c76124c4a295c11ebd42f685e961380ea525a85ecf671eae02ac3f986f5076a0eac7a3805f2c263ddc1678719055a08ec6e7826504d225143e58f531eb6529ca6e8f832d92118424e84931ed63d7c379803d03ae438cae68f7b050a15b485e56139e8e017c39280ab0fe61bd43ab961f04ca0a9c7a996c9093a3dacb09963b847608dc38e8f7f2a2a3d3c19982691eb5584e7b380ab128a57047af96131f29570623b84a7807a529ca6e94f521c6133c14284a6aad31434b1d8f76a1b31bcc86c54d786b2116aa6ac1c9039a0a8c06154a180ce432a86cc03d21b128360338a0c8e730d741838738a2731c7c03387b92ad608ea871c03d0de654ea3c1c1c9039a030c3c180c4a1bb0074ab450d9aa7e527ca9d50cb8e3e44e285ec7ef138542b637994a0871305dc1c450978dce54fa849c48f2d5d41f62479060a0f31d5c39587e10f6d41862788458a097220c818c41311c1403650888249fdf5b847a34fc58e5a0b0cb0f4f8781de03d47c341558c2205527cfcf4101d63d1a7b9d09308d241e25a1c16703712a5e5a181ed03f62a5a5a1ca8103de2d0a5d7c1c917292b4e55f8a75040e2b4a5cacb95157e080c53a4b9583d607dc5404a9583922a540f58ad08bf72ebc54f81ef15b5129e3f986f50f1912561d186370f1e1e3437e888c832b072c0e686d70db2009a0aac1c92af5046e39487b68157046ca6b90ad032a3dcc24d90970966432c055907d02aa40c437984612cfa046ca6b90ad032a3dcc24d90970966432c25890bd015641f40aa90310de600f423081cb0392573424a856d1fde01040a082f916b506560ca909700b602ac83e8155206200f408d8461094e021c0bb81c917d9129e0aa90310236535c85684a7217a12bc8658195212e02ac83e86f308c25702253c195212e016c055907d02aa40c401e811b08c218fc32285e7094e40342ee8189010e046c03f81950156179c25e909720fa055481886f3007a11841d18637120e2414a53953d2c2257341a8931521ba15b487187170dee202498b90d91062228ca5444a781de3f1418bc071292d0656055907d02aa40c401e811b08c2535c8568497217a0654a7683171fde055481894d7215a046c24c90cb015641f4379803d08c20ee432481cb039218fc32289072b46529ca6e89f72b9a54fc11289d72d5a15b417c90e3028202b40068f9f016a525c7e281c92a2a40340f18c6c862f535c856811b0932432c24b90bd015641f423085fb032b014c02a96c482ab05540218f73009203d47cf415582aa09948654155842e02ac83e811b29ae42b40e5863f0c6e19140e681551ee612c424d90bd212e065486e859f0ae60c5cb5a808b0342009c806968b17290c5ea6b90ad023605547b984b1217a065486e80ab20fa15cc32286370b3e126c84b87110dce085c23081cb039a3fbc01d8495130e54f498a900d00d62e7401341958236535c85681551ee6126c84b8711096242f4055907d032a11347f741958396072418f80950271055607a96e71f3d02aea6b90ad2de6535c856811b094e3dcc25190bd02aa3fbc0ca80ab206207340e594ef0056123c84b805b094a432c3888461010e24143dc953d2d6e4c542d5900d00ee412c4b7832d04c206fc0b74155815640c402894d7215a046c2538f730056123c84b805b094642f425290cb08c2072c0e48155010e568c4fb89e521ba1674b59415580a2535c856811b094e3dcc25190bd039607240bb819f02720c5c83040aba9ae42b408d84a71ee600aca6a8fef009e535c856811b094e3dcc01594d51fde129486586e9091e425c38884a3217a11840e496eb21ba27944f980ab14425374806817702aa0892b75d4d51fde535c856811b094e3dcc25290cb0dd2123c84b81cb0392167409d817714415356a6b90ad0236129c7b984a521961ba42479097094642f40ca8a208237535c85694d5001a5bbc83e830f2dd63f1403a806900e2425c7b9900d08ea11cc86590bd2a361be4aae91df1f3e585c7f790dd04ca00ac2b6810102f640c4378830702355baeb77907d29ae42b4b7580eb1f3d5bceb758f9eaddf5bbc18756f185f20502b77d4d5001a0074a6b90ad2dde) (ReplayFast.packedGroup 6 0xa6c4a881c184c20c920cacf4b2dbe3d5c40b81cb07460ec40e68f5306520c1c58e8225004e24dc02980750f72124a05ac1731ede024c7bb870d0156072c0e481cd016a3d9c3e484d302aa3dec372873d13e653741758f5f08421bfc18b8f53092a2eb4013819515322bcc0e0878c8adf05cc7b7870d039a08ec15382ad0ef912563e4870d0e7a27c43dc800d00a60d047b196df00ea3d5c249d5e31e8d0c5e0b98f6f0f921c3439e89f10f72072c0e694ef04c2093c0298f5b1eae0d04a378f6300f23d3a175c1731ede1f2438686e50e7a27cca5380ab062e4be47a98f4105d653520aac1731ede3ddc3868f670f92134c0aa8f5f25f24a947a089f3294e537424a84931ea512560e481cd2d0201247a580cb0076133ca99449382e63dbc37380ab0dfa00f4a9995cd2b3a08920aac15501561bf40b98f6f1eee1c347b387c909a6164c249849489a705cc7b780ab05361fcc60f8f52892b164c0e583a303920ec40e6951123be327c75c8f4b29de045c0898e092d1e30c2249cf671eee07242488f630a12362c65581c10392111447c849282ab3ddc0b98f6f1ece1f2431f86371ed605547c186ab0d2a3c9a249c04b1e81070627d80af1e8105560558f7702e63dbc7b387c90d6e27cca6e87f311061e3c76289c30866130205ac0931eee02ac05a829b0fe63d4ca6e81731ede27cc2e240b58126070405581731ede3ddc0aa94a709ae1e3c38680b513e21cfc47986e52d9d02d63dc80ab02e63dbc7bb8155294e135c3c7887509261c3405a84951ebe128c187449582e63dbc7bd86e5141e529c1d183b1062e3d4c175823104c2093c17c8f5b064a3d5c413946f0ada3d3c0d296b485d700a40268792816b02ac7bb849302e63dbc0aa94a709ae1e3436a878f29ba1c340e481cd11065af47c18f5f0f8e12547a996811e9600ec97b909705d6134c65c8d99045a02d40658f4089a707241188d591912012405a8f40892b05cc7b786e7007a573411282eb8ada178a0e0c0ab01263ddc24981731ede0554a5384d70f1a1d443c78875141e53743868f3d077219240e581c1039218fc1d586451ed612544f8953d0e72220c7c188af0f8e1d0420c86e7089a3d2cb408f53042200f48719633212e573411283c705d619542b6856f05f202b47a08287016a26642698cbd0d120fe4430474182e63dbc7b580ab01263ddc0aa94a709ae1e3ca6e8a0f09261e3443a849513e254f439c88831f061f1c3868f5f102a003480e804f1e9654bc7ad87411ec6123c7624741aa7a07344c48f4704aa27ac7ab473982e63dbc7bd86e51ed602ac26b870d0e823d7c39c8815175b00a40278225103f0c1c7a54815832a424c7b1931513123d3c0388f468e833dec3728f6b0396072431b8645085215cc22695cf0b3e209c7a580292de11ce67af8f53203a254494a82f90ada209a26bc4f11cb112567b581731ede1c3424a80aa82ab05cc7b7870d015627cc0aa8f6b092b23cc7c196452a5a3dec7af888309e21e3a0aac9f302e63dbc38680ab2c8a3dec4798f830d52270c0aa830e892705cc7b7870d01561b8437f87010dfa3d7c7a98f7b29620c5e01e87391e960724a5394dd2b9e5734a7982251ed615b4ac58f5a812705cc7b780ab03921d5c18b8f7f0e1e124c24a809309ae3dec37288050e7e27cca5394dd141e1fccb5c8f5f1c8e1e3cb1288750e02207c4108f530ada15cc2bd82f906063dac7a5813d03623d6a26bc0ab0dfa220c3c58789050a0a6c26784f11ea643647af4093892a124c0b98f6f062e3dfc38780ab0eae135c37e88830f160a6c3f980931ea5135e24a81731ede0c5c7bf870f01561d5c0e581c9076219140e68f7b102a1b94402873f13e6537450787f30e82135c21086ff21ba1b7c3c6878b29de004c21988751ea6208417c830702823d2a26bcf6f1efe1c3c372873f13e21ee44f994a71ece3d7c25d84c109ae108c7a08bad2dbe3d5cad98f4f00f23f162e5969c975b00a4023879386ba3d2a3a0c30f092b0c5c055875702e63dbc230849510961d0483885711f291d0605581731ede1d5c18b849508c23dfc38790790b320a9c16187b32a3e014c03c8f57112616ac11d8f4f12920cfc4e88846892b0ec43228f632d7e5b64236847108421bfc0098f671ed61b7c27896bd1029124e18b80ab0eae18fc1d596ba862f02ac3ab81731ede0e8c31f8637062e118424a84230e821bfc248848f1ed63d9c2498f830d561f4c34a86b7175a27cc0a194dd0fe61e2a3a0c495062e05cc7b78f5f0dce1d0426085c91ece11840558fc52c3e55c4a5a8f57054e3e0c02987130fa6110e221823a8e83125418b846102e63dbc0559079054e0b0c1648f571e8e1c4c02f87930475125618b846101561d5c0b98f6f1ec6124c7e2961f1eae0b243a091391e8e142c49b89871ece1fccb5c84951cb33d7c723c4cf09ea425c01b8f408fe705cc7b780ab050a0a7c14d8f411ea600d44eb4741854e0b0ca508f56862f02acab8874101561d5c0b98f6f061e0c5c2118599057a00347b5909308fa3d7a18bd6bf0dfe0c5a3a0c1731ede3d9c2498f830fe63d9c0b98f6f09263e0c3e98e4701561d5c8388317090615c42bc884b1ed63d047a78f470b92026c02e9277001a01ec8ef88f71eae3dec7a582130e261b9401981010e762ee43a04e479ece05cc7b780ab0dfe)) (q (ReplayFast.packedGroup 6 0x529ca9e95cd0bda5ada1c7c391071e272a1a6c67f0aba59d42dc4317805e1ba451042eb820e2032123c0590bfd06aea5394dd0c350656027922a82e74c5435f946e82ab05240a58cfa82731cac3d941018dfa5742073c6a911bd024e23a848120d901761838224806702ac0e581cd02e63dbc02e87f91ece024c230907109063dac01986e90dca3d4c7bd91df29dd00ce0b98f6f0156017404984610ff241c47b3846d1ec6120c7b585711e821bfc23c87e31eee1c343df83a307621cec4f994dd0fe600cc7bd80e71ea640744a888f70381039e5d68035044a23dc40f403380ba1efc0b98f6f01561f8c7bb870d012611843fc90711ece120c7b5873b13e653742b88f410dfe072c0e6951123be164c7a594ef087a00cc7a9877f044a032e17c8834812705cc7b780ab00ba1fe404981390f065b72049c1731ede01743df86b713e21ee405587f91ece1f8c7bb83ab0c7e1fdc4578f83039618dc0e680931efe22540658f572b6602d47a78f6300f23f142118f6b0d561a545da8ec3004e130402596dc819702ac02e87e31eee1fdc7c180931efe22543fc8f67075618fc45796e11e8e14347824093812605cc7b7805d0f7e1adc4f8953d01561f8c7bb80cb1eae039c7b189891fdd039e055805d0ff205cc211807b2dbe5b84a6394b50b9213040258f94819705cc7b7805d0f7e1adc4fa94f113e21ee405587e31eee1fe47b380b51ec6108c24a856f015601743fb8f830396018c7a785d902ea05b4196834d02ee3d6c2048370816b019c1a0409382e63dbc02e87bf0d6e27c4a9e80ab0ff23d9c3f18f7701263dfc398872f1eae3d8c2848942812705cc7b780ab00ba1fe47b387e31eee1b4424a87bf0d6e27c4a9e870d0396024c05a87331ec6142422580650b563d3c1238174816b01740e68f5700be3d1c16c80e681271b4424a86b713e21ee41a08f630e663d5c11e95b314660cb47a780b51eb501760b98f6f0156017438586d101263d8c065800d00a65b640aa91e713e627c408087b92a7a3d9c45484950a163ddc7a3872d0e5201c47ab8f7f2b663d3a0aac09302e63dbc05580cb001a5b64029805d0d9a1b0c37386e90dca3d7c7a98f7b053609843c6878b049e3d6c27888831eae3d9c0aa8f830e521f4c5198f7e8197024c7b1805d0d9a1b0c0b98f6f015653e40658139032a1184b5f847108ce013c2788f6b203a3d2c3c68789087a5af43f988750ada3dec49e83071422209a0cac1731ede0174a7c813901961c2c08094b082731b9c374901c8203017436686c302e63dbc05594a729ba135c3f9878c81973d9c0498f6302e63dbc236813900ba53e408080ca8273019c0308fef1ead04060e685090a163ddca3d8f46819700a40498f6300ba1b34361870b02e63dbc05581c91152264ca5394dd0fe61e3426790971ebe4074027843508761ba41128f4b1936045c756409380ba024c3958f77075618fc39788b11efe1ccc7ab83b5076201d403c8f47059e3d3c1af82ad067e36b46d8879b1b4d024e02e872b1eee1cbc3998f570d9a1b0c38581731ede02aca7c80931f8a3daca4b8f47055a017c11d89450f7253744f887f32a5a1e347af901d09e21ba41758f66816b53e40e5959902ea06ac2298f6b0137120c187409380ba1cac1d5872f1efe1ccc1d88f4f06be024ca4b8f4681273d5c19f8f77076a0eac06782ad059e127202ec1731ede02ac31f83ab01263ddc05a8461032a3d7c83896d7083211f41958f6b1e8e24647a784d31ea6084401e8139062e017422e85c91efe22c482594f71f05017602e81731ede1c3405581c9039a003403d89791eae3d2c156810104762514a6e88ef0fe6026c7a084f501950c5e26980b502e60654b6b87671eb604e40ca8f5f09a63d4c01e80b502e65b5c7b7907108fa3dac48c86e708c2024c7bb870d01560eac1d8845d0b920d642e2893713e21fcc85682250e763d2c17c87c70b2e0c5c76045c582e63dbc05a81951ebe11f47b596d708c211742e48f7f20e224647a783370b5604e41958f4700ba024c7bb80ab0f722854ada88471eae2254a618f8305ae220c35488e8827306547af84d31ea600f405a846102e63dbc83896d706563d1c23e8f6b12323d3c02e80931eee1c347bd81391eb653cc49b87b9142a56d47ab807b205216ac2e48f7f100a596209ccf7b032a3d7c2698f53007a02d423081731ede41c4b6b832b1e8e11f47b589191e9e017437380931eee1c340e581c904aa3d5c156823b128a537411282f9060e3d2c0d88139001a531a269c261016a05cc0ca96d71ede41c47af847d1ed624647a7846106563d1c0498f77076a0eac1d88f5b049e3d5c1678355055a42f20cac0b508c205cc7b780ab039607340ca86e90dca3d4c7bd94ef20c2477c7b384831ed5065605a846102e63dbc0ca8f7b09a63d9c23684831ec63dac8ef94c689a702d423080ab032a3dec37f81731ede13c4b5e84411ed6003423894c71ec50c5e4418f82832b02d423080ab0ae23d0437f842901263ddc0b98f6f074618dc1d88645102e065480e804f00a22eb47a5832929ba0c1c4f983171ece13c421e85a309a61f1c7c186a90ab1134e0e4849383a2322218bc70d05d71f2439d4195902e02d423080ab0ae23d0421081731ede024c7bb870d07460ec4b6c95e521263d9c24187c91ed616547a58033032a) (q (ReplayFast.packedGroup 6 0x22d405784d3124d034e60483fb0b7e59a41ea80d319d60ade0f58c8681a730242df83d5065a3c9c3b688b505ae249c1fb82b705f628d44ae8a0301a5249e66e81eb18f90fbe13983ee83a714cc50e40af8eda397c4348c8f1b5602bc32f827303a60ada43dc3812c5d134e3ce88690eda09cc269894f1402586c07c87d6856f22d415b887b26f90a360b280690379074e0e18927051a074a1f9c3df1d6505761f9815cac870efc18541db817e076ab1dc29f05c9034e13980d2aa771bc4a9d5619aae64492aa3c72f2a8d23ae13983c711d5584e258965c9d731e9428d4d29a9ea34a2348c6910c95226e6e29687027d1f561fd837b0829034e3ce907111360ac415a87d70faa034c2a2969685f71db41e6944905f6364e311887e90f7524c3ab95f285f709cc1e68867294a23ac17d828e892b12547708d970ede3ca224ac4950ed63ae224ac87b1b250f861f08494898f1844a1a411b898e046ab08c703106d3ab6010801b01b90abe1cb82e71d5a0abaae2c8552b89204e409856905ed57ee17a835686130ba418454f78da61b643d94ef59cba1e1c728415d8d0253da0acc79d288d001e0ae800702b1146e26285290a350bf66ef82fd1bc9377e77a8ddf2bef1e6c6e64ef58f3a3bd2af9c6c30f69579e1798358abab1c4cb1f55d388c2155a977c80910b54076201901c87371c9436f42fda17a3caa146c30105fa0e6c1464927878e249a72fce5f1b560fcc6f249298e3a08ea2b7c2f30add0fbe1f7879d0d024bba493c927125225cc4aa839705f60a3215bc8b50f3a4dfa159c2b7072a0acaae8c6c31065570637b8832ab6b126c2ee5301884e10842cf436ba9e20daa413c3dd26021052411c8270d72208a8ecd1d922b603a4924559d87da3aa20e0c1c106511cb639687b2ab331ba4112558b87820a4293ac00d027547c693a91f101d246227cdc3f329e93b765fe8f9b1db955ce00b800d018d55c60118015018555ae1ee882d0cd622426c0cd811db921ee3b88edc85130a2443d55698eda2202ab3c433296d556e37e878aa9f31c043c554f790822282a7ac79b0a6657daa77c6cd0f15537e0238049064d4c06980862ca9b33cb479788b91d2d53564049487106152c62b4864aa94302cc3b7865525f13ab61198354849b1d441ed81c90ce2527435f824d1d5a2612a47c3210e0a0c9276ac3f701b21e943428529098a258a440c3cd0522474c44049c3826e3b5419382f113850cee342833a901b20341d396688ecf09cc3b35471808204ea269c3f712b6134aa17c04b2395508e1ff88d32cd135e61fb80d91af11d9e1e6876723a625f29f0c72f10b5397e1f783f71cbd4c7e398885a91e323c4043531b81ee442289cc72122714c0618c8dc4a5f314fc1fb879d28454bde342931ea46b058caf9522b8da21b5c3d95213a46a0cdc909520188ce45e21ecc2ed06a904d61ec8135017a07628fdc831064544e639188b0a24b00fc04b50d98e46216a865c56b0c953bd63d28ef4a17b1e7c77d431186220eea849c06b02e141e61ff8414a0e31a0443550618bda51c2825d563104940a617781050641407642a88b09fdf04cc1934fc586f22d0a7cdc5291de93e660958dc51e593e56a3981429ef70ea4152492f8efe24ba7b1c68527c13d7e0b284550bc13d6e21584de9eaf18c4320850489a7134c158428f8eda09cc1474eb381823aca7a9c6050ac249327a7d60f224a2eb27a5d56f001a52ea7a3c83106493d060918135004d3cf63348c329dab0f6cab94bad8cb61dc45d64e598046037a27cc6c309f136064ed8d81183e3962761c7b904713b0603085fc9d731db46c04eb58ea23a22759c67103c13ab609180269cb33b54b078d8e9c8f131c26482829c1350dc6328047018d36c66329437008e52ea42fc6c70d86217a6d6c77313f624ea64fc04b0889326e00f817099131eec1124c4f901e1b7a619c43309f9307e32b876d10fd2eb60598b5b8a52582a4bec77112f92c763088eb28ea30f6c3a84af38ed614fca2589db8ed6590a4e1c22f0dbd25f6059829092af25f44ab499982560f6c0f0498587b650da498c3f1126125461fb942e92431514ab3459188c6164230bc0510c2d0e46233839082e71c7c0b940b588da02d248cc7f72095245638996e291f30164b5248f788e65a9a1a0c46d068123ce3798b5a91df11e497c489d88fa248243ec46724010936007824c89ef1c0c27b486b87ee579a430c6e52d590176378805c908f100c75a481f8ac25952292c5252cf5205634296708127024cb5f480d87b65362403c3e129bd141e2448506838f016448a4103838e040a3f9c86b100d05f60be95fa8a1b0fcc2864793807a53d23a6c0670e991e1e32b887c8f070f5cb2b477d88fe58421aec03b06b9175e39585d6859b01ac1664767879a58623a8c66d26011d0633295d48e73013c47b42bd88460af2032c06513b51afe0e4898486270f540ee42a38e020a8a175c31305d5065638181948c930f5c619462d8ce6523a30dc4ad23f517fe03d90288bc701444a845c598ca5a1c063456f8482313a286c681113913de21e86712cc913a61ef95d289af3e6c7cc864a89a7511444f889b0c520ce44b9449d898a195431644958f0e24ba151c049054608c2225c4e909ee192a1dac07b09221724814439180621b9c51087110dce479c01889f313e2) (ReplayFast.packedGroup 6 0x252c9a095a3132e5b7c2d585dd2e2242548028f6529f6061c7f395b708c21204b86906eae23098c22884612e1e11d480596bd29f6051c2ca8fecae1f11841318f711ea2119ca7d8f611e9a5c362ca8146ad231b8cb48570ba17611d47b65709866a5c12b83d08b08d23e12b82c86d10de38cc73388b91cd15c0e7c0909f08d2421ab80c335067e4002b7fcf59208611a482056fda07a400482c880320d15bee1999014adf35bdc7b6909108d241dab7bd6f71ec211cc83756f788ca11fc7b250d990e221bc86c56f3ade641dc23c90a6adeb417423890589caf165c4184a139fee05f4878481bad8e206c7ff90431fc2414419b85b5060a37c240dc3351036404c7ee90050dca0c144028a1312dd206e906894913a2206c2da909d02fa3f9a40dc33510da53ec72b8df11092206c7fa56f388fa120c83956f18e0e1ce2b77c1f72dd707ac64b42fbaafa0beab73c5cb0fd15b8eb71846d08f241bab71d08d08ce41cab70d6e108ce11c483b56e1a12211f483756df90de2172b6ec85b20a55b6639785d910c5515e24f9456adaf1b0c42c56cf8e521ef2b64c87310e2085c21087070dbd5b1e388871320855b1683196a920b55af684a907b08d23dc2b44c3d72d115aeeb5d846708e2478ab5dd1e108fa47a2aa2c6e708ce479a0ecc3d503b127762b986ef1049110e389844292db1bccaa2496bad765af48c346bd86660dbc4b586bd0f72277235ec96d12d6283c3dc86bc819b03344b756bf865a25ba95cc30106064ae2b5ed38f08fe4f4ab5dd6bb234211a49d456bb88ca11cc8bb56b98f762762b5ac069012d559638f95648d7b209435e946e904700f42b98303104653caab1d56304491c5e38b89e8ad630c0c9cc56af807a089ab53d14310ee44fab52c68b29a15a8e334859eaa8b5514218536f8102503c181936ea4eb006493a549f807a53cca4f8430ad430f44b008414ad3b46648d088772339208eab18822abd7198caf586aaad13236c4465683ad121e244399682ad2f0f5c46c892ead1f0d8c205568b8e4a547aac8c86904e6564443555f58f0e2074afa567d87f2079a406c38310192c763368b1c91ef00bc47b4cdd87e23372269c37f09a53d8e1fb8f6280bb00e402e45d780f2175ab28c02f01011636033858c8b671994b28414f80e2053a100c3f90b6507d60fa8a750402291a0fac1ef03ea290222ec5cb08b959ee8b58479232d59d61ce835899e733cc2868d10887b047c21e56718b260c9288bc0fb01e6445ab32d19301de49fa5f9c07717e5117603c845cacb3005c00680c2acaf1ccc36f4c9f89f6327a140c2810ec55956617948fa2d6523c8cb562f87ba2242b00c3a7073a0c8aae5c01f0022031aa6fc6731121536e24093909e833d04a1b4c2f985e4e7c23493c8a94330bc8b5948f88ce45ea617c47509024e0a22cd4df297510f62b48c2e864f116421e89250e060c9a8fdc673292a02742e250e58dee1bec19150cb8df2585a7cac8411d253d1e1fd83fd08b53bd669b85e91a750bc617783b305e2432a76ec67109f920be2d085a3105e1102612c2171849131e1c28133098d22061398880985f0bbc6174ed78d865a8a75cd3bb27d611d48c44eb3832a0c8a72fc6ff0879327e37f8c9e909f100c42795fa9aef13646bb493990de0bb449c4e5180c6129a6efc8ed1a4536ae36786c31061360610b821d0dba1b2c8fd4d518ca619443278ed69a7b0c944048d29a91e3d1a64dc017193533de3b883cd21c933ae00c800d02813376341815303cd333636d86c9106d0886b0d822110d53286316960128a93256435947d13b5323ea3e887e990f07dc675424b82c6092c1ad4c73839231ca63ec1dd106d31ce3398f94815f309c0578c69870e3022627c7051065309e0698e96944b202441986c329b5207e336881e815f02bc493898387aa41e2408cead10221b7a4aec6df002a08c24a9d28f0f9a4a424a7c0bd0252076247dc00f001a037a450d473189e192a408d0dd0046037217bc2f7077518a664382031bf90c2e40882f6815f02bc79742b18d0a036475c40af81a63a5c05782b1100e249a158c2d7015e0f5c60485bf1cbe249ca4a80a91b8a043ca2a87650c5a205c7028f2712ba38946ca8de1078e0ba4434879d04e6586c47d894f12a618a4a22895b12d222841588335061525766b08dab1be633dc3ce8273078e3282493ccb703d634fa47dc27305d20f1cae580eb2b1d15be1c3841481a707dc69f40af815e034c74c81f71a810ad637e883881a7034c16880d3015e309c2b7820301ca377c15a8cb68adf02bc74b42b5a87e3b742aa940c81a702bc61380d3056a07dc1f68ccd0eda34a20edc6710252076a269c15f0add0bee17d820303ee31a217dcc9503d6342215bc9830a190ad66b78e7f056a1db43cd8533072a1f5c47d8a0301d652944f642b59ade39fc3b694f481a702bc74a81f71a7902be16e8c09070e3cb46048f27116a02bc66681eb07f21a2463983d5062610546c783fd1aa21e7406a886b146a28dca24895f0f0e0ad46ab838d293a0d0c6c040af98123c9c06980af05f60ff4b34841519d60f5415b42fb879a22d417d831312ba37cc6d58e51293a528472042fb879a22d449384d3191e07ac67b40af81a63c9c1e688b518120b5c72f80af06260bec4aec4d31bc10bee67b8dab1dea035451240af879a)))) (q (q (ReplayFast.packedGroup 6 0x41a438e8423090208bc395906509aa200e95286b98f7e1f04b63906289ab01644fb95a32a0e066c07d905d123e416a117c6e70e3a098c7ae803108320164109887310e221bc10b86df0e021c14117906320ce1ae440289f313e258cca5387b90ea6135411d906520b60a9c3f687b48b5321c4437844f8bb20cc639788588273098c43883ad10de0ecc1aa8265089e3d7481e905f20020164389813920d2200c19890570b5227dc42295a320b2541c397818910c6172482e45a990e221bc95287bf2d8e52042d49062908b1c4c02c89f113ee1ee4a9e95a312de11440a595068663098c7ae826520be200c389805910e6191c1dc863d0c6a085c21087072d92551c394905920ca0cc44f8953d262a4aec82e850901ea416cad78f8e86635b2439490650c7a085c210863510e6191c1dc87072a8e416402882631eba099482f880310e221b44229067066208a462748458e261b944f280b50e7a417482d87c12d56418a198c5e30c7a085c210863510e6191c1dc87072a8e41641d2886d07665a047f1802d066241742c98d3c9007120423a905720b21cbcb64413984c6113c7ae903d00b24004132905f074a0eccad9894b0f72568c4f8813910061184244848108ea417482b90592de2178cb3881469007218483396811fc600b44c746b990e221b42408861189e419a09cc265089e417c81e90012b661ee44f8871304c63d7416f829b20c61ae423a905902725a4483246b98dc640f480095b30f7227c441e87132dfa1cf409c85a98f824192250c02b0dc65a32227c26504c6128440186b92092402c02c871d2c4e061c4a595a312ba41ec018808708c25af450382f9089e211475f823121a21b0cad285a8889f00340268fed089e53ea4aec2652092061c42285e305f2281a44ac593106121161328299103703d47ce46b989420ecc1d6835510361ae4b6388451ffe413419b87c11cc1211635c96c70e1e200c02c962712961ee4ad189f12d22403c0c38a0705f22114a83907e908b5b1c2f1829901ea3e8235cc70f10061efc16f895d0d6e1cec2308487090211d435c86e32dfe0cd4b13894913a2211444a970320e620048455703828e178c17c8a07030e5c42b7fd0452082410c83e904c92bb27c44fa89f70f7253c4ad196271ffe015c19b818706de541c17c85e32081206e250880307660eb41aa96ff05be0b8c40d8fff209e0cdc3f5970520a9206eb7f97030e1e0164b138a330f7211842438489090211d44f88a130e761b8440d82f9140e061c80887ed200d206e4398871042e206c2f1895d0e564202b7fd7032d8e5c34371900f2dfe4132b86c70f0e7627c43dc970d2c4e5c3c827570dae1a0164421570d9ffe0cdc73057038e1e1efcb639703209a3ffc82786e32e1e1cfc4f8953d00ca5c32b87c4752e1b04e482157038f7e5b1c38780592ada1ee44f896ff2022403caf0847502724012b63c87310da5b1ab7fc0592ada1ee44f8894b2b461c3c0c38a0705f25bfc421808701ea5784370802904620a6c14c8fa0adff061c50382f900b255b44a595a32a0e118424484751426206c09c9081028e5bc42c98ff302fa43aa09cc87310de04e240dc83d0c7a190c2f2906f028e15b42ca85931035284e848907721821cacb64480384ca098c7b88f591ea21c4c50996ff2dbe3de43958f65100616d4b8784711ed95bfead987b913e225244e88063066a1c4c1318a330e76118435c86e70dca21247b08f7d0b62051c2c98f6cadbf21cc43687bf0f823dd4b63c29b29f1284ead987b913e21c4c131887310e221bc10b96c91ec21b9caa2873b1eca1efc21186df0e023dd43e087b31ef1128613283b3075a0d54131887110de128450993e11f01284e21188730c8e21c41dc863d0c6a21bc10b8a1320923ffc8298057030e1cbcaa396c910c61c1482085c920a2541c82396df120d284e02c96c70e161cbc8699015241a061c4a587b92b4627c4a8390872e1a11842448147218a16542c98a12aa0f1204a8356c780b2108c439887110de085cb6486df0dc21c14b6396ff2e26218c2e49702ae27129c80a570390e218f4437864310b6177ab7fd6c710e221bc80590d320f643440c388630062021c2e4890721765b7ea53877cad8f21c443796c721a641ec431847f0b9242eab63c87110de1224240908720ee56de2e48862894309941d983ad06aa098c438886f2dbe5b2425097032dfe5af4b7c88632d8e16acadb96dd88ea120483755b784c65c3c7b244a1894221c443795b710b63e02adbd7132b6e5b72b89c87110de216c80a55b78666061cadb89d9241a4252adbc87110de25244a593412b4656dc04385ab0062218c84356dd90e221bcb6e56df84c6128413283b3075a0d54437870b2dbe41247ac8fff2086414c23a8729209e5c4c482953d2c921142b89c18708ea03d40438f8d006200b414c90411fc25a0482886e52c8a0d044f890452a7a56bc98a9046adbf1c2c13184a104ca5b7c39490d31f02405484f8475241a061c4a587b92b4627c4b86c0f5010e59147d3802d21e20a64b408ff6adbf098c250826507660eb41aa886f0e6a5b7c1998f5120165c3442e5711833e064c80485951fb95c3680284750d861c2c438863d10da190c2d585dd08a2264c4cb94a713ee591480988310b2615b480186e72c415b7e385826504c618f4321963f1292) (q (ReplayFast.packedGroup 6 0x288414d86e52d024142016c47500b601448238fe1005a5a540a781c1ab465b1c4fb94c480a3070423a805b088e5b24385873704c621bc02884bf0a0e28840438a270dc62414ad182a72a7a27dc4a186b70f7e1e7c07284928a0f11d401685a91fd63fa42b8964b1fe23fdc3718729016a3fca028c1c108ea5b2438580510a0e00b42d48feb053213ccb2594bb1fee3eac3948a0d1fe5141e23a805b10de28840438a270dc62414ad1953d13ee250c35b879f054e1efca868493ad8e436a248c70710e221b441841c1833e064c7f5414fa08e41340cf86e3144103de1c883f308ea016c383822f027221c443680f7029e070444a905083835b2439490530e161c1c02886470c6a21bc3729645100a27cc4f88a0f2a7a22a40e08445028e128c822850b1f5a0b24038956f01ca1f8c28141c18ada165441283051fc1053e02d8707209e124c82886e50682411425195af028e3e342ca802b2a4a3f8207bc3f307225b24383822f027221c443684910e52173444a96c90e160e941d985070382178c16f829b0532164c2d4869502ee064c0a780f71f151a5623a805b010e289c48295a32a7a27dc4a196450f3e245486f45a9805600b47c54593a1d6549c7f9414f88ea28342c9964513e2053c07a8f888b2742cc7fa90df0946064c3e08c308a0f11d4b64870b0e0e014408281a50b2a11140a384a30a0e42c48598a0d0dca3ef4038858c8a0f11d428389f12c8a43ac3e480f7122a3e9427d90de8a0f1ee4a9e896f12862644196850902e201c47e7449187220fcc23a805b088e5b243858737045e04e41d2886f07661cd4248850721e259144f887b92a7a08ec22882a70b56543407290b505be26442f18fd3064a06940a745078e0e124e438886d1129124623a805b10de210c51986e30dca1efcb6380e521be0b442f1968105f23fc40c98a0687e70e443838263045e21c44368f590922225403396c90e0e014413183a507663df43728507028e11042b685951e9a070418285e305be0a641f98f43092659bc7c044938e523de4b6f84928a0f019c23084a310863da47c080b50e523de2248c06704c65b24385886f1eda11c4b258f810e523de4b6f86b713e21ee4a9e896f08a20cb4b244391ad921c2c383842104c608bc4398647077218f41d6863510de0ecc10b83911eb23d9410995470e560d5c7c08f79066a5b7c28384911eda14442c996c71cca3dd4b4889f10f7208e43d28e488b275b24385826305be1fdc2f196811eea0be47a69691032e555c4fa45119f0221bc7be86e5100a39845968e690e760b644f98daf0f4258ca248c263074a0eccb7884911e9a051c2c98f7d03820c142f182df1be9141eb64872b1ef218f43838217084218d443986470772551c7c0886f2c6a3e121c8d6c910da141c1c8909905365b1c76b87f909f6423407b8f928723141c11783912d921c1c214842110e6191c1dc863d0c6a21b443782172a8e14442d4829b2d8e41f42f18ed705c61fdc17c84fb0d561f3435c90c521ee42d434a94d88f9b5bfc07b8f8c8d7301645038085146516a68268003217e01642448a328a2318f43838217084218d443986470772551c1d283b32de212440a385930382178c14d904d0b52000a283c22f072204e43e6807910065b24395863d0e0e085c210863510e6191c1dc954700f21b8c38585070d7203d47c685110c2f03ec82245078dc65b24385905321da431402c84892bc2110c4fb82ad2b463f4c28380f51fee185c7d347cd8dc608bc1c896c90e1604e482180590d72427c394909b0f9a27c44fb87b92b4658fc0e3832d1f6e01c442290910a0e03d47f38f930c2f0a6404e8616908b21bc2e6885c8f9b5b2438586e30d72427c394969121351ae6ad8962687235b2421487bf2d8e0e44821909900b21b8c3e0909b0e52427c42184610912051c50985950b263f9c4ef909c87235b24383842110e6191c1dc863d0c6a085caa3872b072243b43e0800287235b2439584290722436c82786e300b2210c2308489028e284cb7885931fe6277c87543918e0e10a43e087c92dfe42bcb138511091e252c7d081472b4600ac1c890bf2de2164c2d4cff113be437a1c8c48911f108be09c82631eba40f411790572d920e4482c87250e56417c83286b92d921cac832872520be01e40288421042e1f344f889f70f72568c0e38faf108a41742838fe3020a009c04e85a8908b01e4401c5cb092253223e6d6c90e564194392905f0e161adc243905b20fa5a4483143918722099482f4391845e415cb64870b04c63d7481e8059027211d41c887cd20b61adc4f887b92a7a08ec4c882a71f5e01c4ab780f71f1d1f3623a887310da1f3448a906305361fe4a7c47cd88ea016443789f10f7208ec153950d20ca28347d780712ade16a607a8f8e87231c2c43787bf2d8e418c3e087cf20ca416caf089f10f7256a411d422fa07a098c7ae8139045e416438f846904ca417c1c89065141a3ebc401807108d21c7c02c89f113ee1ee4a9e89eb2b4625bc228801f2a0e0cb42d5817702e10e4637382631eba11a438f803100b221bc1c8873d088627cc4f882a7294e54f484b92bb0a52543482d439184c63d741c8905d10da21bc3df96c720c61f343e7906b20b61aa447284d585ae0392117c87310e2085c211822f20be1bec1cd422fa07a04e41318f5d0b52) (ReplayFast.packedGroup 6 0x52848cb89e508c21b4436487ff0e9d2796211842113ca45ac8bd846323112796211842113ca11bc23d938293cb108c210939108d24eea4efc42308425b0c7b548438846108442149dd8ed62dd24c7c01d1cb12626331967e92bb109421386a10d4e192a48fc1b3012d1eee3dd94f291f31fec3a748ef88c2211636886c90e9d1dce3b9842308422112430c48124012116422916708d645a2422c47708ca45e23b9c47f0ee5210e9b0935908ce4dda412c65f2bae5b6a40dc6692601200e352869f28e51fce2948b848f9b21bc34694728ee7108c210848508e64e0239ac833026652da398c2ad16111cb62bd84308e571b0c366878c8e231bc401e956313b91c0602b87008e0b1ba439e4701805e061c04346c1879a1db4329887e8d730c0401c8225215a1bb49c296a927a91ade0cb836e8d2b34ec2f58d368b531684aa985a28b3b4b6c0f192688b2719843564571952e2b4a2afc68d0aad14463ab95f30f11143e01e95cc8a0f1994b4444fb87861aba250c63d0c86176c7ac8f811eca3db419a85ad1c6d1276a198f268927067c503449190da21bc400903088b3573ca4c952c88a31dac3b68d82889f15ec5ce43f38aba4c64a2c43418fda0d021cdc80101cd0e460fc8bf8869721c443787310696216a1aec83f2c650d06439886f0e59039e436886f01cd0cc6354886d10de1fec46f432f865e3d94846848521210cbe1978f6908d63db2197c46f08e6429a14dd6dd1eca119c7b04261aa9e3da423a908c847b425483d8463215508be241846b212908ae402900c84531d4c3e087728383084c402833f0d82077c11f419390e621bc39587ed0f65053e438886f0e5e56da09cc87310e2108cb2b402b849e00aa081c87110de1cc442c402b84c200aa04cc87110de026207bc87110de4f8204cc72f0b92216202ac6e709025882028c48120e500ae1328051005608bc09c887310e221bc10b80f72d9241ec20c805508461b7c37087010e0a08ac86690d10132176442c4099a092084c1d6886d07660d5c869871d066a589c40281df1cce35943b486c080ab099401580f72d92412413190952d7a0264438886f10b2216c2d5832d00a903de028802b04ca412409c86d10d86026439787291036433c84a826300920a6411880f71f862834230846f2d7a056c85540f7853201241d28635042e01c404e8f412395026601582652092014411783ad07660d5c869833501320b8cb8490d7100203ec8554099ad8e4334436886f1cc239a4733876d116a359486b82dd11c101568ee956480a300ac13182651ee100de2e68858805b21cc4388423073500ae117813904c60eb41d9802b005a3d647b087130dce00dc7b280510002017c7a4951506ae3e0419a80552b561cec23096df10963de202ac2631f021b9c389821310e221b44f989f1294e1ee450a8239054e01542d585cb10923db4402847d089a3df4ae68f4d0e0a053a02ac0790dce098c1d28635296a1cac7bc96df00aa3da43f4891f2ade319407084610a22003c00f8c9b2b9a06fc2b696b280ab098c47795331e86133c02482992975014613180371eca1c4c438886f00a227c43dc956d2c7e3e0419696d880a3098c01b8f6500f21b9c38995a71eda172c0288f8110861cec23096df24ee3de2028c87110de0cc201bc2632a8a1b9c233806710863e0420c871304263cec0a2886510de27cc4f889f7294e1ee4a9e823b2c7e114495d82a7065a0cbc2d5867f2bb63de4506850f0f463d24b1980712ade27ac2af8f43013200dc47a95cd2a7e195424e89cd02060d743f9402d805608bc09c802d00a200c437381991441014623a805b0e224104028908701ee015435b40f788ea016c388886f13e21ee4a9e823b2c7e1144153832d0b56576c8408a0d1f6a01c4ab780f51f210146b13955501ed00b6015822f0272085c028904120de016401696270f7227c407b8487091241cc48f907681ef1c4c5198055abc21efcb63907e805b41bc438886f210e00b42ec872f0af21b8443184612371014609c822f00a2015424086e70326568c4fb95ab01ed064e09c822f00a2015407b80590332541a07bc87110de410c227905280ab120437383ad076620f438783570e7e27cc4f894a70f72589c821905100f21df41ae90471fc2172c08281a502e1014624086e7006221cc438886d0e0a0144387873f13e627c44fb94a70f72568cb10953f2c4e15b42678839045a08a418f87911fc241340c984a1010e3e3402a94bb1f59014638284810dce21cc3238871077218f431a886d042e03dc21186df2a8e1c2c39f89f313ee529cad1962100a2053e2b6831f107103de24086e710e221b482195ab13e6529cb10856d106101468298ff700b2064ca83402d90e6191c1dc863d0c6a421c83784232a8d00ae117839107e603dc11e8139005a041423a8051029e00ac14d86e30dca430c86f81c111f10a6e0158475144205dc0cf858d01d201c47e0423d805a1674248414f829e5b2443686e30dca3e9486f829909f63b5a0a7c22f0e6e0e441f980f7005a014423a805b088e5b24385813910de210c11e95ab065a27c43dc953d047611444a180d90b56217439a8fa71fa601c4a35405188ea016cb64904700a200ac7c682990bc65a0482886e513ca27c4a9e835120a61ca4827898906823eb482284f308b10146823819f029e))) (q (ReplayFast.packedGroup 6 0x18629086d70d921e24368801d00461ecc06f806117761fee011801d01be109421387c7158a2da45be80d72d951f1e3b58b8d17a62b94262879b07f2035c97b4061884610847e3909920fe433486d80610a2621f239ac4b716bd1ae635c84d88e6302c490446b98846108413384bc8b3b1a2c2ee44d996be04de00e801508c204dc04b813704d61cc421084232da6167426c846508e241ec35c801d00460b7416b87350d1651cc06e866724ba55c407591e48e6b167426c8465084211c409b8731174e17ac2d792d30342277c5ce47318d72118447782e30aad136650887310b3a04dc2308423003a005421084d9270a025c0bb826704c6095c47c92fb264e03fc95481a1259a483419996368d731cc45a544d9826e118400e8015012e108c2ce847d09b2208498444d98846167423e86b926be04dc26c825726711ae639883871695136601e86f30b3a1cc409b84230d7224f449f94f1131a1cd421884cf0846167423e909508425b4c4778461002a008c3fd93d509b247ac06382df0f8d1fee4b688ee8e6b05dc23e857506e24ac419981a125b91ae601e86f30846167423e88ef0e6204dc36b90e30d7253cc112828525624f6417c81a125ba0ccc39a91eb04464f543fc955b110622245a585bf165d1cd600a8023018604b466647318b3a283c398896b100225ac21084230ff65b4c507859d0e6a11c483d895d2ba51fee230881b12d51cd639a896b100211844b58a0f0842108c836906f0ff61cd2508c26b026d1cd639a8a0f8b3a11dc23e846512d604dc2308423084209acb699095277a2574a87496b826e099c2ce8137084225ac1358a0f08ca11c49d74a0f884610849c7847d27b927ae10181f714e9279633386ae93bf1084213834492d7167409b840904d623e621088f908ca11c49ab48f9884610849af847d26a123be2ce813708461cd4232847d08ee09ac9de47358b3a1cc609b826b08461084398938509064e02398c47108d64e4a2cec13708421674398826b0e691cc609b826b0e61206e36886c911f11cc6477881b131e4a0c4b5934d0b3a1fb416c8731282925ae12b813691df16742338421026e206c4c7925b04ae1fb416c932b27461cc628987309037263c4b5842108465b4c40d859d08c223bc233925b27421b5c36884210aae27944ae87b327524e8c3e189de91df263c4b5842108465b4c40d859d08c24a0ca0989eb282a144c4778b8493d7108421196d308c21b5c36887b313cb154c2ab86630f9923be3e187fb2835206e230881b13ca13d447749e593ca04dc00e802301be09ac8fc80eb250527962ce84230842119cb5d8421003a008c06f80eb24b5277e2898b8492db1184477c7f911dd25ae21184212dc242ea477c6d70d921e2443687c6903704dc211842104d65b4a0fac1f514c5167609b84230b3a095c99b47c78ab22574a28459d884604dc3e3859d0f7e108c210938310424c1c379813708c2007400a809704d64f2423c871310364eec40093d2917f1c64a37459d884610849c184610da21b242ce93bb08f21d3c9e4459d931e167240dc17708121cec07f89f1255e1ee40d0920d25b5167621181370b3a1f1e133935c8b3b108c93487c710424c1c09b8461003a00541358097279216740d092af2a5e24dc3dc896a8b3b108c2ce8ad88f8f108c3e388ef27911f1e2119091211e118400e8023117e51ec9e687c7103522fe00a8461003a04dc211809704ce4d74210938310424c1c379803d2122423c36486db004649a445f896b128a53744eb822529e642b414282f9279e4abcab880c7025a13d441c87fb28a925ae02f81770e26108c4109307026e1b5c368920d047655b496d82a7055a4f440d093cd255e1ed407f88a308124f4a45fc42324d203ac8f4482184c604da40dd3d30ff725742ab47358e6a4e4423393ea8e6b11b4231939e86e702141b9431f927a284441041378842108c09b85ef08c21b44364874f026e108421185ef0ffe0c7a2f7cc2f08e6122423f9384826f0c7c50781370ff61cd45194137941e0c7c4ef842108465be44b5813713d61cd43f885ee8ee71a3c32545ef884a109c5d985ef0be62e9c5ce866b295232641d18b4b0c9622fc3478bce8e6b108c2108a270bef1194238916c826f277c5d9831f13be118409b8550863f1dcc4f24137899e283c3648015084a1b6c2108427004617dc8b58a330fe2206c17c8735106215b433494b7026e141418f80c322760a1401e896c90371b2436d88330e6b5a745e445f78d921b6c21084270be617dc5ce8a6d0e6a206a519c4230842523a507c4210846118436886c9141e52843a79196942715ec1838b1a941f1b2436884610846283c2328a12941f1b243688461084245ac211916708e21d3c8b649df93be283c2328473084211c48b684610d921b443a7842113be283c23984650ee611c43ff916c944f459c510c47d22f9283e50789df0ee628842118421091211fc3ff93849443108c21089df0ee6283c8b3847d0ffe45f2507c9df0842108c23086d10d92283c8b38a1388fa1d3c8be4a0f93be108421184610da21b24244847f0e9e4e124efc42108465be44ef89e513d6108c2108a0f185e11843ff895d1426514421184f501ea47a2509c95d08460074212842128a2198c282957501de49a2507c469003a108401180df01de496a4f5c4230842) (q (ReplayFast.packedGroup 6 0x51cc2109089084e089c7fc85a7089d089e2109089084642840e48025002a06bc0a08f830c225ba2032c3b3074a00ac43e8065041a089c015903b0842422c2138ffb0b4e284a113c02b207606c483583031649083619481b106450196210908b00560e941d98025002a01942b6857b1ff604fc191820d10de1b6c368885921ee2f3c5d3884106ee2cba106c5ab074a00ac1d980650ada009400a8421211615ec7fd813f064622a443e86ef0846428c43688ef08c2181c5d98bc914da206410690f70e36089c4c995652d6e415412d8f84844f1084845802b207600f4108886d0dae1b2420b94a729ba58cc3c982270ed2133c142879121d1083643786d10db6216c1ba820d1695019643e8b9d0842422c015903b0dde0e9443783b30da21b6c03282f9064608fc23086030a1e21644c5822b21ed08fe5af84232146108484584672e0e09b486b4065964a00ac81d82110842422c3778423214621bc36b86d1082e009400e86db060641ac47784610c06143c42c8987131a43dc3dc953d0e36201403289cf202e05c41a4832d20aa019c11f8943054e1e8c3de90ee91df2d7c21190a30842007400a80972e0d22a6015903b004a005417c8307027e3fea43ec4212116109c2cf96d521911cc6212842721e643d432544d994ea260c57544b78a622e12259c6d70d92109421084fd09fe0a7c3c543c3aa2e1a6a09bcbcf11722f22062c0c514a607a454040c583e607b4520406195be018426c854f0d6623740fb8b4a80c31cc403084b709662eec09b886d0e6212dc2a483c3002a008c3a080c510f922660f88209157d21164228b9315961e740fb89de90fb008c00e80df0dae1b443d986c9292a1f1c41088450f361e34324896c904323bc54647c78f8e43f407791c28f8f03d40759112818b031c40380c48787007400a895d2aee1f1a100c4c50a52080209bc0610da21b242118421026e1d3c13584b8826f27ac09b851b00c21b5c364801500461e24062855309660f0c3fd898f0f311fee07580ef21f51e6688880f523810f0e09b851b0f320f0c43e47c7a92e3e1c7cf4799826e208428dc1c90cce1f3209bcbbb026e146c4448bd28a3704dc45a8bc8826f1b5c36887b300c21cdc09b87310a42283c3cc8b63171a2f4c5bc84b30d0a1e6c3e3851b1eee3de44ae47c7a366146e07787d90a3626a450447998dae1b2450787890e621b443d980610e6e04dc3fd8b5916d22e4c259876b01561e644ae942b284246bc3ce819b01de2c2452e8af3252e0f141e482c50f8e59a458c47998ed6108c210802b1eea436c84c907f2066016c3cc88a90de62bcc4c983c9079a5374b5747fb8dae1b2450787890e62007401180df0ff62df4575876b01ae02ac94b8fc712b91fee011813700c21b5c36887b30e62283c36487891422007418780df096614843cd8a270d421fec44c80ab28e5289e8d980ef2539284600a80230cce1a9c508879b28561dac5aa84b32366031407a920a9423199c39b8b7d155e0f3c57948998056148439b8137084610843cd909b2102430486d90350ed61e4c135898711323de4a9e8350941f1cc44f5c6d100c21b242a4874e93bf2cec1698b088a1750049ef850b2521277636b86c9131225aea1f878a91df07ac56548458f361e7c4b682d3162d1cd6299927a8e63108c21084b7097209ac03044b7908a01821a1c68b0bb5018626c88ef00c21b5c3648423002a108401184bd096e15244b5878917761cd41a18b37169e1dac05587c710de1f344ae8667018a1cc454047c781562cec36b86d10f662d443cd942b21b625721a1c5490dae1b243c4852113ba277c1a18b8d0f8e57f21a1c2090686025452e4343878a1e6c1a1809514b1277e5e98b7d17260f1432d876b098a276c7a7820314562c0455789a71a3224224eec54910de2ebc3e6895d0cce1ae239ac06111de108c21084bd096e15244b58bbb0dae1b243c486d1003a008c4ee81c90cce1f343d980df12da22d439a49dd93ba2a040fe809514a527764618203155125ae4778bbb0e8201844b5896d117a2d2a4b5c74100c225ac4b6cb5103ee2baa4b5c06112da1e6c4b5496d967607dc565496b91de1b5c2108423096e1b443a087b30cca21b42908061003a10942138023175e192c4ae867501be4a744b58b3b01ae2afa4b5c3ed13d6227ca2a8a370eca5102477c13716be108c210854f096d018617180610cce23ba35cc01d0046037c35c887d95ca07ac55446b9802a008c062887d07871dac56281eb1511018603083c30dae1b2435c86490f1a201c477495395b2035458748f995d6035458b48ef95be07ac55146b980460184357801d0786037c346922b0dae1b243c486b90e6a2eec444c8b5179d1cd65e98ae5177e2e343cd80d712a51ae603086af0d1a0f0c35986b917a62b945df87c7171a0fe4a7a46b98786008c03086af003a1ae406f868d0d161a4c39a487da41203ac94b47358dae1b243c481370da2108c36d88590e6a27745dd4735a6fa4f8ca1092970006067476043c380c21acc2a484d880c304dc211842100c20f0c25b830e80c304dc21184210e6a236c36b86c90f12235445986d10a421a84353806112ba072405587c710360b4c3db87fb10432b640f58a9c8f8f14845df87c716f1018635386a111b6235445980609037206c5b8877115ed206e3b5876d15e1) (ReplayFast.packedGroup 6 0x3720d3c3752a0104de33d886a81c3233c49140dd86ea539a061c3831d91024e1fb959080cb0e1c3c1406193661b02012c1b3034e1782011d1f501ea463200ec29b061d005606186d70d92108c030801511ba236c352869f0d520b743c58989103602aca39909921b642bc284857117090056061842300c2005435186670cc61994310801d00460b8c01282dd05ae07d440d80e127c650ac1039296802b0054032864901ba0092019c46d090e459a012c6d70d920b8c16e85010f19005603286490eca141c1eb886d01ba018436486db0d3a51cc1d584152bda0184012801d002a184c30384b102da12dc0bc8a40802b09a400e8015061e247c21184210066024c7b9406585c604dc06e80c30c42018436886c9003a005436d81f505ee1a7403288310c1a519404b8377150a07f452a43778846108414d94730126435217bc0c30c4207d409b80dd0dae1b2425982f70f121ae217bc4b3018607d436b86c913121e2c41088450a66503209bc0c30c42018436486db0c1e20c40fa80650d3a0b7409b41f583ea2eea09bc0c30c421b4436d80610c12216436b86c90f16262440d8003026e0fec2df837d073e0d640d480610da21b24309874f0e362d7a0fac8891791037636b86c907aa50dc17182f701ba25ac3c440dd86ee030c31080610d921b6c0fa85070d1657b4b1483fb01ba2f0c5c28b0f12a62b645d18fb91655037603081f50d3a007401180dd01861884212850b162e2fac5c9442583ea1a2c00e86c900c21b6c28395ed2c520fec06186210d3a008c06e86d10db6218c0618137281603cc94d437780c21b5c36486db07fa0b4cb14878b2bda141a17bc2d705ee192417180c30c42018400e8425084e008c070837717862e1458789530f4a538c34e89dd24f614a45b843778046007407080c30c420ddc58b8b9311f21e7c2344377803a008c070850b06ee11a406c80d7156911a603080c3084a109ca71929d0d3a1f4493d43778a16008c00e80e101862e345848acb116a035494e42f78c920b8c0e4801d00460ddc16b80e108d20bdc285c79d0f362c2217bc061018650ac86d88b528e62e3434e82f688d3008c00e80e101862e1458789532c590dde17180c30c422f0c16b8b17018600740118b9301c21e7c06c929085ef030c211850b0f361e9458742078a260ddc5654137965e2f3c4208ba681871b5c36880c305ee2ecc3d1851b040e04dc44c8a6c826f0bdc5d987a300c2183c71a8ccd0e62169c3168bc905ee2ecc030860f0f4638d466687310b4e18b428d813708d11cc617b8bb300c2184c5af446985ee2ecc030860f0f4638d466686670b4e11a434e806580ca1cc22d3c7a305ee2ecc33381c900c2030c21184210fca200c1d2829b035e50da234c5a705ee2ecc030860f0f4638d43098ccd08422dd45ce8b2508d210ac40e93988b4f0bdc5d980610c1e1e8c71a8ccd0cce030c2118425084226242d384ff0fbe0a8c46991d7115206cc0d7884325722c9209bc7bd026e2d423dec8b916951e8e06182e3172911a629c8b5e85ef0bdc23447919cae0c8217bc0c305ee1b5c36887bd05b6030a103c2db0f790316647966281870314061852124561e444c48def040d1e4606185710fe62dc22b8c53f16e912de56f81e914d912ce54e8ad903d2299a103c6d70d921e2433184b2818b48ac25b80c3a4561e8c47787dd12da081c4c1886f0da21b2421184210a361a342b880c50c261d3c18780c30cc61a8c40d93bf272a119c9fb40c3802a008c061895c8ae319943e683a32951081e4b687dd11de48ac3d188a70ae21a945d98791040e0814540457190de51cc0e480ab1286206c4668570928707244a1496d8fba23bc36b86c90f1625b44c1c469176525b69158baf0f99257636b86c90f16109421094730a0a02ac40dc81b177e2bf43b78b789287005421284210046030c28247dd8dae1b443ee413b8c5a165c6e240c5818a04ec53a49038c1216fcaf748ef8dae1b4416887b68f9b19943e6471b8e3614e42a28b7091a7108c210939d278e119c9ff48a9a34e585243ec38b13b50a6e14d96bc8f23229c0fa88e888d311a43c845018dae1b2421284212ae213fc280866f0f151f7616b87b68f4701843c9cbb303f22b7a25bcbb305ee151c25b479183f22afa38dc42308421c6cb2684670eff11d48b4471b884610849c088612779169e21284210fce1f7476e44d98892145217bc2f708d307ec56f4207840e2a8a17bcb4b03f2234c36b802305c20b6c141820505ee082c52342f787fe21bc44980250db629d426c81c907aa0e0c1be82f6889f1dfca2a441786ea10521bbc0d516110d2633983e328aa24bc3c085c48653149cb05432591b208fe3c08c9883c30f8c0f041ef87a207ba115c9db0ed628ac4d384de844f0f14aef41ff8792240c3c341f590da0724339947283df0bb41ba832483db0bb41ba83fb06a904ee0628abf03fe291a032c06528e607bc0f684212112108c85081c9003a00540fa813b0c1a0c3c23480971f0504ee21090890392009400a813b1ff215ec5668a9103d229820f7c4212112072421380610b3e431c2b98acd152207bc5cb41ed88420194a399089084642841d181c90756089c0f681af03623e0c20a84690ae2184c18741ed884242241d181c90762109c1928ff90b4e0e0c2bd8a91167e07b4566422780ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ec86b848102e101ee134800680af00b487b863d075a0ecc32185e700ae422c03d90170bbe16c42ff905506be0cfc71b847d08fe435c1658f8480f7015c01690f700f653f486b407b805640ec84586f3007a001c438886d0e1e11f422c844d2a5a43d47fd89f3063204140d194a70356143c023856d056a109a02bc00700ae1c9486b807b091205c61338f8480f700b402b87330e4a41540b880d11f09015e016805700f6001c0688f8502e2095482a4171805640ec87b90d70dd25ab401789f72b460164a7640d184ce001a03dc02d21ee015c86b870f000e12242418f85216e01bc2cc96a9065643bc8748fd92d22096c4f890550f720ab402f823a80af21cc43886f921ba531a016c30f005a435c04c90c90e5e115c439887100de43747c286f908fe422a016c72f005a01569878f84805b15e480b800701324324015903b005e015c0c48489010e24143dc834b01ee415419695d4800f41ac0b88f85000e00b486b805501a200ac03d903a80ab43dc01690d7000e05c47c2906b005640ec02a824921460c5c10c82450272116c86486fd05860b6424490e921de1f047624317805609ba124c6e9005e11d418b91e71c760d9421642458432015401690d7000e05c47c2906b0e6604e422e8703202e422c19b84811c75015601690d7000e41ac015903b02e23e141d283b321ea0c8c1818e0b1bee11d4244833704de428c8648469202d00b6835802b207605c47c283a507660154864819f048a43dc01690f506460c0c4028e0b1642281c388847320aa422c85186f9027100b600a824521ee05c47c2906b00aa43240cf802b207600bc43988710dee092436f802d0e4e428cb4990548493091487b81711f0a41ac02a90c9033e001c015903b0432415419a8a0716520c0423f8ffb2a22422a122c00721b10156003805521b243da02ac01520d6142c0038171005621cc43883a5076614241918e0b1bee2c8419a833720aa405c393845d0dbe428c37c9706800f05c47c2800721ae015410c8245214604e4015903b20d600bc1968249054243d438196ed2115092602a824521461ccc0b88f8520d6061c0cf901708ba4322003c0550432091485181390e66001c835802b207605c47c2802f075a0ecc37b86f921ea422ca79893f131a1df4864950b08ba0d62122c055048a096486b4245805640ec0b88f8520d601ee0cc831680ab0cb4835802b207605c47c2802f075a21bc1d9905506ae0d542bc90a312de25144a594dd2b4653cc47b90f5219212dc2e68225262e1ba486b4007a0d600ac81d81711f0a00bc1d6886f0766001c196805500f641541aa816900f2428c4b7894512965374ad194f311ee43d48649317096e566486b407b848a001a02ac3ad07660d5c03b8358800f41ac0b88f8510e621c431e8643000e01ec03b90a3202e015487b85e5066e16d471b82492e0e11d486e86f921ad0156438886f263d001e00390f700aa034607b90a280ab001c87b905520d621cc437871f00aa252c3a6946f054e405c0388fd9055a5b3c8774055a0aa1c7c00390f720d600ac81d81711f0a00bc438886f2b46263447b90c900aa43d4a7989370f721d34a37901700e217347ec8863055a1ca4877405590da21bca6a91df21b215b4845805521ad001e82a805320d600ac81d81711f0a00bc439886f2ada25144a594dd132e53cc87a800700e201e47ec90a306a228344c890ef216e09bc3f396c0800f41ac015903b02e23e14017905500a655b44a294dd29e643d44a589972b4625249a08335076e0eb480b8701030e0d4485180751fb203c485b80d1032616ac87782cf000e0ab406b8da686a33e141a8970723be4322068d01720aa014c015903b005e08441db83ad00ea3f6407890b7032643bc16782ad160633546d4814d01a223d201bc871075a21bc1d9835706aa1c8c01b4509805621c41d2886d07661422285c02b207621c443682f90606570487a45098dee1e44ae04501866a37da25bc02b207621b417c8303060243d44f78ffa88d31ccc22e4171a0d600ac81d8469096e095c82a826b21ae1c4c2808171219211c423e90a32116166402296a921de025c874969113e627c4a6e87b92a5e48347fd81a1202d05c6280826b21ae095c82a84b720d600ac81d83ad076659747fd952f126e1ee49069017035252b400880452116119c851829d0b960d5c0b8450184d6435c12b9055096e41ac015903b074a0ecc00c800d011201bc03590a3202e119c23889d9211643244a291df29ba0c8ca978ffb0b2a04fa25bc4b70a0209ac86b4501a0d600ac81d86e90e261cfc4f989f129ba1ee4a97920d1ff6405c27fc04100d6068404b44b393e656aa234d06b075a0ecc234826b21ae12cc87b825720aa0d5c19a8e3a896712cc25bc25720a912ce015903b0dd21c4c39f89f313e253743dc952f241a3fec80b810500d615e40d0858d214511a685b825704d64154835802b20760e941d683b321ae11b4241847921464324845829d2b7243dc1ab90f506460cd41818df6884f422c874802b20760edc32383a50c6a3ea41528505051635da212c5610c02167a211c78f0dfe13fa210c86d10de2382201cc9f2c2222421e1c12b2bd1005600a81f715bd0dde4dd89a485ef19ec2a083c310d50a6e34688aa840f18d431e86b083eb100c4574015969600543c940dd87f6) (ReplayFast.packedGroup 6 0x417c0ad8303060243447f69511008241ec12b9049012e010400c806f027e42542cb90bb08ca05ca0adc099000a095c805905f075a0ecc1aa9049016b0ccc0c18c168133001c0028099215600ac817905f074a18f41d68635076602d40d081a906423fb485d86ad06021a5c703822f0af2434c12b904906ae0cd46f940b5800e001404c80b502b642ac0798fc282b742ac03482d92ade03e47ce40b58c7a0c3c0038005013242ac015902f20be0e9431a83b3016a41ec0ad90bb0d5a06e434b95110646434418185451c45056e002800701320c3c05a907b201642ac015902f20be0e9431a83b3035e56e41908fed286e434401c830102b64254015902f04ae4124b5c94f282b7179c805807f20be0eb4436886f0766111c14e848d21a60d644cd899d066e5114a248ce71bf637d46fc8c852cc61f14b6d40b5a01642ac015902f20be0e941d683b3085211dc0b890bb053a06bc869835906423fb419b83010a8a37d204cc02b205e417c1d283b3100202640c990cf287a056c05a8323064254440d0825720f6402c82486f3007a1c64644946e82b7064c867806f005640bc82f8873075a21b41d98303060243447f69511034241ec12b900b06aa4124199871928de2514a6e90e3050a556c86682231f3a039c0f195751f85039e67c876d19f902d685d83a50c6a21bc32180e703423fb4a1b80b520f616842ba8e1b1c3e1e6c70940e782ee417c1d683b32016095c1aa904906661c64a378ce7129207dc1b540999002039c84a802b205e417c1d286350766190c85d809903420c847f69437060202d483d85a108ca15d470140b59fda00ac81783b7074a0114b54807b219a13cc7ce82a503a20a2c6374099a1764254015902f20be0e9431e83ad0766190c80585dd03720c3c2d7846504ae41ec1aa90492a220ccc19190d1060637c2004c0ef01ea3f0c7ce8009065500d602d84730bf90026361815a800b001c2488007005621bc04c80050dd21b8c0bd891920650016004800704aa001404c80b50c2e0164196802b035600d44f989f113ee5374a9e95a3082608d40e39038846b0164015886f01ee21742d595652046071e01782250712021a01ac71310da21bc01a873c8357026412a80050012185c2598235038e026412a80090c2e1c4c10994dd035658ca11ac00704aa001404c8009016a185c19e871306c221b44378b6516c2104c39f8b3313e20f1420587b912fe091ca228f6316ad071e00281c7016906ae00382550356001404c8009016a185c19c833d06c22194436886f046a3b342098e6f078a102c4bf8981289208e46bd82d105be371c76382790f2e3cfc4b9423984ea1da46c98972846b1c4c01588650e7e27c43dc82470f4209e485890351e7e00bc11289d701e20f1caec41c790de20fc76540b580120264002800704aa06ac015886d10de02d481a904f08261c4c02c963f0f7223844f887bf0e0902d60048099000a001c015886d10de1c340e380592c7e02d43dc808113e2104c3e4891511c21fdc81941c784aa411407d8008816b1c34b1f87b913e221b44378705006b1efc818400984ce0264002800704aa06ac01588651ed23d647bc8f551e761c4c3e486e90e0a02d44f989f11eca53743dc89fd038e3d2403a8035015208f40008063044a275c7a885791f020024b4d823880130f1c0048213046a0cf4174824506ba1e9a122c7550ea6563a11ec02b1eaa1c4c38289f329ba00d403a86e92d36110a01ac02b1eaa21cc323863510da3d0c01a822313ae3dd414287f708461e2a0e3c2ad00be110a04cc269013100161348005013342ac13380fb1ee10146028848708f23d82028c0511ed1001612a8005208a121c1338f58800b001c20981ab005621b44378713000a020485886e911c21efc3fb873b215e27cc4f894dd0f72088c7cb826704c23da40e382471f7a0a9c03a956e800b001c134841311c608f4002809904ce0342002c0070826238c11e8487000a099c7c0423d8c7a18d4356400588f2121c002822904ce3d82114c87110da1c0c44a4005800e21bc209886d11c21fdc0d5836102f6099c7be88050e26084c015886510da21bc7bc8f551e763dd43a9969113e627c4a6e96330f7200140048bcd16922f1c4eb82250476225c1e2840b05fe23ac4c041ab88261fac210417b80561ba4372903682e35b8c11e40d184c242ac7b8846f2129032e824904308da411203dc6350c861d0a02ec2250ada032a02bc05700ba37643cd8ddc80bb1e943cf8f2080af3bcc6e5879d1ddd01563918858800f001c03d90d6800f001c85180d11f0a00b623a830e800f005401690f7000e21cc43883ad0766015c864817100aa435c39296090df2557480b825d21ba1b7c7fd826d20aa0d7c81380131f0a0cfcb0b817b0c0a293202ac17100ae4324003830f00aa42dc2438f8500de011448f405582e200ac81d86e900aa3fec02e94dd13e624ec4fd802d21ee064c877822909e606ac7d442298e1e00ac81d86e910e621b439d96910f7e484487441ab805640ec37484cf09e243a4145822880ab00ac81d86e902e2015c86486470c6a1ce42ca86ff124a43a426780551f52140c1458223127627ec114819321dd01560b880572192165449287390d860c3c27990b7090e015202ec02b207600e4438886d044a017417c8d4321e905c6187908b000e)) (q (ReplayFast.packedGroup 6 0xac1d2863510da21bc1d9864300b6021c374809909fe0c8409c81a900f6414c81e8fe10e1e54bc0cb844d127a537407f9041299a27cc20380450e061cfc472961708e21a4c2b6904301a217e203dc09909fe021c09c871302b605f4022807b061e120cb7a905b2d8a064c27990651f1e5384b48415b87660eb4321886d0c6a026427f802b074a0c840d48357010e04e41db815b02f606ac022807b061e120c2388fe91fce5aa40c984f31fe23fcc1528f8b0f820a2c6b141ab8e2621c431a886d0c863f942d0847d113a526c41c8e3d1c721bf43b58ff0835320d476785a082f721c4436886f065a0cd4a448ff6827300ac1d983a510de21b427f832110e241748238feb2a5e0c0449e94f102720cb419a9489218904e682e836f04120db204cc08710e6191c31e83ad0c6a21b41d9864306aa026482e904720120ccc906894529ba54bc7f5951120ee438c142955b217e088c26b830f01ce5b840f1806f2aea3f0204cc087027240f47ff818b01323f84a88817320810266436886f013104e61d98087005621c41d2886d027205ec1908d4302fb00ac1d983a5064218d443686430b4220d20bdd51102e6415a09cc13902b63f74a88900302e711f4187415b90da21bc0cb8099813203fa09cc86d10de062c199920d129253c41b88099880e2382043c02b074a0ecc80d902d2032021c190951109fe407c7fe86e708fa3942043c02b20321c4c80d902d10e221b404c8ffd09fe3f7c226808681a316ac3f44099805621c4436833300c62274043cd43203d016e00480050056191c31e86350c8605ec02d901b205a40643898087003a13fc7fe833300c6483444e84a70f72407c241847113e20204810873b03265aa481a87c12065021e015901b203240b40438ffd03160cccafc4087805640dc81683b3074a0c8c31a864309fe168c7ef85771c39016e01583b3074a0014191805b09fe00747058005076621bc4368635000e016c27f801d0012021c01583a50646120c4708e311c5e38ac16b82dd286e368c6ad8c8b0f3a2872043c8710c6a21bc321905d208e02640438579212223cc83b80451fb605dc0d080cd0b460cb4a439616810f411c82e802b07660e9419183ad06ae1404862405b800a00240038087061e01bc0688521032604e423e805b207a419482b90012d8a1c4c031969113e627c4a6e87b9044608ec7c782a7055a55bc7d7405b875a0ecc1aa821102f600ac1d2832310da016c828904f1ffe4104181819d0e1a5aa482687c12d221d4c7168df5163e33b44f889f513d2054c0fc94cd103217e202dc02b07660e94191871300b6404c808900306060674b54900f0f825a4467689f503ee13ba02dc71303160ccca3789490f7253c44f8836f00b60c0cb5490eb2d22437a09cc3ad07660d5401583a5064621bc82e904720120264860871303060ccca958dfb0f3a37d207bd0b320b6401c0be8fe881a318f431a886d10de1ab446f4087800a002418780378c7a190c2ee83ad07660d5401583a506465bd401b8087208e4244804818306660332043c471033a427482190050d7a0ccc2f58df0806f026423880868013002413580368133417418190c2810f4274181905880bb01740438d550ed63562043c7710eda383202ece111aba1dbc71640378012001c002805d006e3db47ae87fd005621c41d283ad10da0ecc12c80871efa5704a3283210e461c94a8883572dee1282043c0151eb200ac7aa8f5d10e621c41d283ad0766205c181832301323e0439180871c162c8436f86f92df1026641e833506ae37da01bc02b1eaa3d741d283b30a1209641918f7d1eb200dc18190d90a023e0202ec009000e1ff4002805d066210842848407013203ec8594099813200ac1d983a50a120c8c06880fb20b50346017830329e624f470594f106e5026601580fb0101017602e830e810f0eb41d9857906aa436202ec00900ba5be4197951b0c8e18f431a8643010e03d426b408788e603d47c9405d8012001c3fe87252c460cac02e847f01de3ed202ec0ef1f81016e82b830321050076015801d203640dc1828fde803b553418183071fc500260158005000e0264137830f1ee20074068800920f611ec23f815b215500261d683b3001242ac24280f121763f0c1da82c129ad007610c802b205e3dc4017905f04220e941d9801d0af217fc09c85cb21a61b8485d830f08fe121483d90ab0e061bfc1a0832321a24334867830329e6201459187150ea60afa00ec02b205e3dc4017905f10da425402d80d1003a05dc0438907294e5374a7990d101ee41ec379805d2c4103de0158871074a21b41d995110e060c84419401d81a23dc407b801c81a342547b8847301a2056e1cd90ba81ef00ac817905f074a0ecc0ad80f72a220c8c86883031832013c09f819f0b2a42ea07bc02b205e417c1d283b3064203da0adc02b205e417c1d29029020a03deb668fec8133001404c80f704ae00ac817905f20923f6c0088041008a3fb483d8301215a24dc49e87b92a7a53c40ad909302e6434cab6833500ce1adc84a9457217505ce2d585790b9a425485d84652ac9056e82483ad07660cb41ab896f0af2425207bc02b205e001482f83a5075a0ecc805815b05f20c8c190951120f6095c379803d06aa41240318225126e1ee4ab689d921a603dc84a415ba0160264015902f000a) (q (ReplayFast.packedGroup 6 0x6e56d821705fe004c36586d905a61e2c00d80210156087406f821904360afa055c1c9062e02aa10bc2ff09ae004c36c86d30d961b74408821701aa07e414e823f11aa3f5410e423f8db21b4c3da80d503d608fca3c81c906de3f2a11fc23f1f9d0a7606a86dd0d961b643698811152a0874a3c87b5176a1e747e74217842e07e4586421783d607c453d8a4903924adc10b812d076a51e41a5829d1fa10bfe36e86cb0db21b4c1fe881107fe0bfc20784d700260b743c584e915ce2acc558879d0eda50aa274c4e9162a2bb41e6876d13aa2c1a274c0d5253a4a5c3ce876d15fd135e45a8bcb043a07241cd44b78cde2242259c607249d12a603c94b48203220c08044a78daa1e32003c6e7000d1286378802f11ee0c0caac44918142139c3ae448d9b8a0db42cb874088eb0724347856109d6207a234c3e329bd11761be885c889b1a3c22643518cd20d4201dc03b0e59116623985f688af11e4430444d82ce571209bc8bb026d0986465826082f718040bd41a787f6069a212c6610849110e45e959c885b1a24b3e415b89da056a213c49b0d31108e015903a87df2304360439390da31ca157c393055d0ec61eb85b287130f1c1f742f187620bc219dc3cd12f90a3e1e6828e848b0fdc19d40e18d1e0f5c1ff88cf048a03821b9c5650b41087610d821d10de0ffc1dd423f8f3a08fa19ed43f05c90bfe36c86d307fe2f6a11fc79f171d004e11f801306e50ad61b182e92c8508fe0098021056a17ec46c969707ae19cc11f8e08856b004c19e82b507120ff41ff83e50ce60f5c36586dd03f2082c5738ab315aa290c33d879d1176151c0ee8e05285a1d9417f4389881e02ba19ec0130bf50bfe41b889080270084332839b07c6004c51688d7125e1712009c2ff14d2082400942ff87360f8c33283b511221d94009836d07120ad41f28bb7179653d45c340138026236c5a34013968e0e6c31683e3056a24341fe840d07fe0ed417f8013067a2acc0f88a48867b1b6436987b51d5a0cf45f58b86867b0cf453243b58d961b7471a8c7c80271b4c365801300360ed42a4874f012e3092210c68d115d0ede3408950876b1b64365864905ba1e321cdcadb03d62a7a1c4cbcb117a2eda17fc8d705fd0dce1b98abb041e2b421b9c1f903ee2d021b7ca7b15321e7455542178706087410b836e86e31a343d6436f864204cc6c0436d919a18b20f0c67303c10dae45a886a86bf1e941aec0db288d0d462a58c3286972f14590881d17310d063fc86b283230d040c8819b033a446a1a0c34122ba063c88e434183320634953433d83e22b5219cc19903024b22198ca2b145e2554480958b072a102a197c66329210c5e18b81eb15c21db45584317954a1db453b43058ff61e62161c1c50d0e0b0a17fc013004228b449780c68597195410042c3898a5412160c5490d650afea7b82ce856b072443683e328f10a7614e8ab301ae2c1a14ec0d501b22b1a13cc67d0d121a1c77d4275873a0d52130c77504c222bc317863b29520e843b14261873a0ea4a5486330ec5097e29394b284bb151c2988c3e84b717dc8b3424d90ce195c48b424989ba18ac2bf424788921472122c099115908060e28200847b1a3446a83ff115908e634788aa846b199cb2f422fa9e6201449b8a151091071e34680e4835702440458026832f1b9c02c95ad2a0d005604e80470029026639494a90eae02620c9d1172cc905f61fc88b51d5105ee345815682e3012c64f84450e0622420adc7590142133200ac0150951053e00a824c828700544e14139802a13a207bc0152971034600a87768197005441540b5802a223a04cc0150285014600a86de804f0054013403788361c5a004c8df015d001e38f8067124216443824005800e0014004803701320c3c1cd80cb2dce032c1d683b306aa053c0288229016a42d423c9086816b08a405a83ad07660d54436970101ee11e482d80d1200d03deb808229075a0ecc1aa886d20ae400c068c063030659cc61180d105f2183c41a40b5a08a11e4820405181960eb41d98355029e014481e9053208a3ffc24383371eb201bc07b405181960eb41d98355029e1cdc05a805100de03dcb8096fb20d103de01583b3074a0c8c1d683550c6a03dc0d79437003a32140f58ce681ef00ac1d983a506460eb41aa81392cba007205ac02b07660e9419183ad06aa053c07b80b52e0204e400e804f0b2a04fc00c965d04dd04e660b81f119cd02d601583b3074a0c8c8349015027202d207bc02b01ee09ba09cc02b20d240e418190f081ef00ac1d983a5064618d40d79437003a322c0f58cee819700ac1d983a504c21cdc0b895b906460114065863d075a190ca568355027217940ad81af01ee00742368df720b2427c19b900482b700ac1d983a504c21cdc0b895b9064618642ca80f7003a11b460e90590306401209cc87110de034442d885d0d8625c4aa540d190da21bc46f82e311c502660038009006e571c1cd825704c20c3a043c6572be9016e022843e806f0c3c004803700b6571c848873704ae5c2a02dc48908e2571c12b8f64806f002439b8005005609bc00380050012016c187801505c620041d2863d0c6a5bcc02286ad05f63194a1b84ff2a2200dc04b81dd023a585c49286cb2cd500de015863d0c8601bc03485dd006e097a03dd1490bb9016e0048005000e) (ReplayFast.packedGroup 6 0x10642c684e9102e141c5e3458d8da20e3c30485e702fa26dc4de89ad133e163446d8b610c2e29ba2c6c6630d161ac46d28b8b15c6159634385648b071b4433193ed021e50fc1c786090bce106420f86570afe26f44dd899f1452160c2fb861714d5160e32b86d10d1605f429086b1116623742c183cd10fe1db45dc458395ea151457745098cba142228bc6890836107429585168aef106420f841d0cb61b5a2b8c6630a9a1ab22a0c52916ad142620c841f083a070c058858c871f1a2c2b885090cce1abc35686d10db22dcc48680a911aa237429088b30832107c20e854110ce196c26e89a1071e1b6c3088ad6871f107420c865b09ba269c20f822b071e158e2c18adc8a832ef45718bd10ac62e2a284c5710d161a5c0be8419083e10742bb86dd10d2142453f8b33166a070c29c80b109ba26844bb86851671142636e868b0ae215dc0be86d91542070c0f58ac301621424365854115c514264348419083e107428488dd13961acc4d3852109b9150645a85408dbb1a5c36f86e311aa1b743598aa10c421fb436546e3955a07ac57446df94fe07ac55e46dd8d1615c42bb80b511aa1acc2908bc716e62a840e18419083e1074433876b09b626845c489770d0e2b7236dc8dd11aa2f0236cc66511b61aba36bc76b240d1b4e0e18a8a8aef193435786970aee236c53f865d166915de2bb8aa70cba2dda2b8c57115b91b4634b8b488ae31a2c33186af0d5a1b4434b81f10ae22d24459852111aa2e242b288ff146e57c45e646d18a9a2ee2365c1eb15ad171620f841b0b8913ee6f788cd1b4910ee33184fb0d5903de07b802708761682364c0050c951b0642585e08d73267c30b46b7aa3e5324361800d08811a6646882348c3f2344a8f941f0c3d142634485088cfb199433e469783ee2b7233ec8d70d5d19be14e95488c3f1eac14d46178832106c042848a86db2344333966d03921a34437836d28aa5254b3c86fd0eea1f840ad8317053518460e2868912ed17fe5cd8ba50d02224c434817d0832107c20d841d10ba2cb442085b7138205fc48b857f038642140878aa12a5247522fec685170117ee98c857e8bf3205c23445f782fa2d722c8c869083e107434285908a83106420e8ac1158629cc29b8540878b0f1446185270f3e287a2f6c2ed06f2211a2f2c52725ed171614e89c10b71161e32f8419083e15fc0898a6a8a5f07f453545098d0a2b220becadd02fa14bc3a08bcd02fa142446b88b307f210745c480d7177215e63cd853325ed142628485870a922dca2b1c689083610742938517abe21e6ca02450982fa14bc284854f11ae1aca284c4cf0d1221a40be86650a5e071420d841d0af2158c5c48517135e26d44d1829d126a197432a81f103ee171446d89ff0a1117165288b3d2c1a29fa2c6d4ff09b9161e29786b28a1f1a0c0e2841f083a17b4126850e8aeb153c259450f9382143a0bec1f102f9158e06b8b8882fb14bc0fb817d0a9e1acc46e8b4882fb2f1c0fb85750a5e158c16085b30c7619d4346858702fa4adc2c6812d14d505f62a48867038a107c20e8bb90bca05f432f8977144617122f2c867038a28d451b829d11fe197c54585330ac91716b6d87651e7a16320becaad02fa2a2a2c3c52f178e07dc2b185490cc647b22b1c5710ac615e62bc85290a662dba2bccb670a7e2e0a2b1c1c5083e10742e28b3516ce295c2bc85650ac609344d745718d0e160c52d8b392b7615c22bac52f11661acc16085210a9e161c2e28b3516de295c2ba88b52b762dea2e2c867038a106420f841d0cb625dc4d084db09ba1dac0548b45121a15d22d9c663297d169e42a85e08b2325d4754458d9166071420f841d17362d245c488dd11aa1a1c5dc8bcd049a28d4af845878d0e2e222c1c6870d122e422bcc3130aeb15d42bbc65f0cb62a1a2bac867038a107c20e89cb11fe15942b8c1eb1515159620d841d01ae145a2b1c867038a107c20d841d16d62dfc32d868701ae26544e545418ed62092298c8d50d5d14be309851b83e229aa289c4190a0e205c274810f256e2a1cb4b8a9a83e71a0c0f9817f038a106420f829d10ce2e7c5a6857f03d2043c95b8aa68a1f107c20d81490b71142e40b85068a13106432483d70eca137c054890d152628fc66e85bf14f914061e8956089d3160c30f858689af135c06c80d51a55135e6e780d719bd10863c088cb28a90a7620e841f122d034621986110cd204b458e829d262215942b180d1017206ac3a284c0876b1de402843678fb228c4b314365876a0d941b38dfe876b30741b18c2a875f199444843ab9c4a3c3440e8f2c87370f04205439387c647ea1b7c2731da90cee1398bad12ae0cea1a8c3df18c90d2e174934e860f0e9c1d74069807e01a4abc813922490386183904b0449004e00980e0802b004c00a41ab802606aa04cc01301310c5e00988a085ff004c1c9414f8026053a0a1c01302850afe00996d081ef004c07b40d180260342065c013019504e60098138816b004c05a405180260142013c013004d0a761a886412acd08fe2a786b2843b0fdc616421b8cce328a10cc76d0a5e194ca264217875618fc45740218eda5132009c01305c6008206fc65313661e1a00dc68b1946182440086ae80272edc00d8013178900860108b4681571014210401b803600860fb8ada80372d1c00d83d50735)))) (q (q (ReplayFast.packedGroup 6 0xf2c28b86d10a1205f420d841d06b22d945568ae907aa2e4406b8931069a2cc40a485bf14e10d6612685170b1a1b4214ed5bb0c31093608b81ef079614240be85e703e617ac5b28235150507ce08b81ef07960e3c5d582351525045e0f98117071e2e043438ace83e7045c1c786d103de2eac05a8ba90c421e540e185170a12107c20d841d049a26bc28a8b80822f07bc14e86830916045c0f98359029229c21acc6d103de0a7424581170d0607cc0a98b3107f60514284865903860f2c1be85bf191a0e7c5e8866f06b107ce284865903861b4420c841f083616e42e289c110ce05fc5e8850b0af9045e34185090cb2070c368856d0832107c20d80b5047a20f42db85831382219c0bf81f314de15fc64e8117164d122e284817d0bd62d7214ec17d16ba14240f785170da217ac5748621047a1e5441e8587159107be36885090832107c434829d0d02136c0e186590b2226dc24584e90bd6160c2bf857d1082043c08b8817157207bc55b44e982fa2b02245c17d061e136c14e868110d2142432c81c303d216444db899b039e145c3688419083e106c2f5848b0a82160c2bf807f028a054c41e810f022e17fc0da83831645136e55084db0cc613a414e86810796145c368850902fa106420f93ed021e143c56085eb0bee15fc52286b91379143e36884db0cc64fb408784e9053a14240be8419083e07142c889b70a3e15fa26dc4e9053a1a041e585170a1205f4289852f09b62d4c54385eb0cce17dc561850f14ad136e274829d0da214240be8419083e15940e284db134a26ec539866727da2b0408785eb0afd136e28b86d10832107426d84dd0ed6158a2b2c4e9053a1a0443485170da2106420e85910aee268426d84dd0ac71dc4054890d15360b8453c452f8da2106420e8b77154e24340548ae309ba07142c889a08a270a7428b850902fa144c28fc5eb061d144e3688507102e19243b285090832107c20e857d136e26f42c889a7038a136c56144e9853a14bc28486570caa1a04368841b083a13a43df85630aca2ddc16d851315862c144db80db0f4a26b428f45658da2142432a865709d2158c14e86810a2e1074b4b8aa7287e0b6c5718afb16260fe406b87a504e6258a2b1cb8b2d2e2d9a274cb89053a1a0428b841b083a13a44db89ad0a2a1e6c2b28ad689d30a74274852f8a12195c32a83cb02fa179c2f586b316c22a0c6d28b5289d3142432b864d0da210645e38507102e13a408793ed15410a7643483cb0a2e1b44284838f0832158c549852f0cce4fb4567810f053a195432b8b6d175236942838b810d66159440b85e7135e05fc274429d871e2b3c0e28517053a26bc2b28b808ac721a428b86d10a120e3c20d841d038619642b1829d135e2e0428a879b0f4a2e8416d8b0a8ac70e3c2fe43cb871e2e942fd8aa10ac61a0443486d111ba236c4598509038619642c8829d144628d45e38bb906d60f2c58882d315f1158e2b186d08bf71b4446a866727da043c5e6865d0a5e142430b865710ce05f420c841f083a2d7456e85eb038a17ea30bc65f0da1145e36885090a2e195c30b865f91b62f1a30bc5090a2e195c0be861716c214b45c546178da20f5c28b85090caa05f45b9892f0c2d145e28b86d111ba05f430bcb5d0a8a2ee228bc17d16ba148436885172c0e2f3429085170d6219d435985e70da214242b6838f02fa106420f841d10d2197430c85f71542070c4e685830b8a26ec41e8841028a15fc59681170cbd17de36885090832107c20d93ed07aa043c2df857f136e26fc2c885b7038a210455c45178a421acc2f385170bed17fe3688509147e293c08b80dd149517de33386630bee199429086b30bce1b442ff86170cfe148c5bd8b77047a19be433883d0b05185e331853916cd17fe1c78b6d0a462e0228bc6670cc617dc1c785170c2e05145508509083e106420e8869139a26ec2bf81170cba160c41e86d10a1215b41c785ff0cbf0374591465d871e2e9230bc38f0a822e922fbc1c3150e148c3694591883e1074434868112ed142634b8b490a122e6c5e688d50cc21a3435886af0bce0e3c5d285210b1b08f441e86210f2a2e242c3c41f0836107433f8515138a16da2c1c41f083619ba2b1c8d51799146e34e866727da24340e4886f0c4212442c545098da214245cd83130a362b72284c509154114be1c785178d0217f2284c6d10a5e224c434838f02fa106c20e8b5d17362e942b18add0c1e0fe42c186b30a422e2428485170f3622d428a8bc711fe323451b815d165914262908bb90a9a14245b94583838622cc46d88dd178e2ee432f85911711150643486810b89137e29086b086ef13741bb857e871f160c5b985f70a821b441c786090c02179c20c841d0b0e297c30b899d13461634547890d0152137426f865b0eca19245cf458d88321074058865d09b9161e368838f0c12179c20c841f0caa1b2c4de857f021e4adc55085870b191b2e2fb85410da20e3c30485e7083210744cf89a70c2e137405480b1121a28fa2a0c17d0b061b2c2a08b528d97160c29c852d16cd160e1c786010b062e6a308c68b11ba153435845838b060e3c304852e8b1b1964368838f0c12179c20c841f0afe15f408988170a0e29ba2c1caa10cc61b44345817d0b06163429086b111b623745b08545177916362c186d10cc64fb4087838f0bce) (q (ReplayFast.packedGroup 6 0x1f863f084cc8fd71dac3b78c048fcf1dac3b78cd28f271e4c2ed47e598c657c463d47e18ec20eea377ccab18fe1e9465e459f99b21e6c6724475916a32521c6c8b30b3d0c6e45a838c8433230410c406980d2568208bc86f08e9018e031811686230c6c18845878706161a365c4010d950f0e1c283c2879705841e5450187f6140201dc6ef00750cc61e08330822f1c7408b42ff87c60bfa1f4c3e907d633823efc3e907da0fac6724773867635c2265cd9b0ed63682240ce77016635c2140c79d1d0107862658280809308c4026804903c1065e24081968ed31da43b947dd8e4a176a20bc3fb082d1f4633484390b411f3677e8de70f4a3cd23d3c7a70bc11f063ae8dd101ae33823dfc3fb03811ef63cd8c0a8b4f059c2d3477390de1dca3dac18725c11eb6347901c8f571b1ca4347a99eae5a8a3d3c56710b51e8e13e80a68f33011402085a08f270d4c2ee479188aa01f23c5d5c722920d6a3c4c1a90b451dee06a877a8ecf1e2406a87668f1334c406c8ce48f0317bc887845922190c2e1dd87690616177a3bfc1bf032a12f23bec6c3244d191632287688ef7035c6e947798dc606f23bbc1cb12811dd606a80d917e11da6321881307751d9e06b8dd48ebb036406a8d2c88fb122423e91688e7f1d7439f8d048ebb035c06c8cd68eb3155c9fa47558ac2176c03c95c28e8b1c942f0474390aa0d6a372c6e51a951cfe06a8db48e7b39dc0588c968e7701148e44739839652c2398c045009e06da396c07129811ca61ef94368e3f4ff49fd92b5272615ec377880501c111a63bd8369a95e11a21b2c36906ca38ca1b4c36506d11c6e6e980d719c50da661183691bed1c5e6ff8ea3103a3a321a8c0bd06a11c46388881e8e2718c468a41efad0a3b3c0f74711aaa63d4a387c6c30e46111425e431180560c42386d64d08ae1dfc9c04705803e15a487346e382ca1b8a05ec0b701791c060b285dd00de06da37fc64f0ca2346a379c60b1ebd1ba60b294e8826b07e4102813518d91b9e3498c08826b04d4169858c8dcb34dc40e8cee8dc7058401341358b1a04d417088b303f2201c36fcd4b1182351236ecd4d116e352a32fc161023a06e209ac58d0d26197c604813502560e0c21e8ebb0daf02dc0138165011206d232fc693181207e42c6943f0cbe539469181f90dae3382348c60b0d211b5e0fc86d71a99197e0fc8d4b03f250fc691858d062607e469b81f919c207e4677858d05c207e43c38a23135a351432f8d2c8daf142c6964691804e06ac758458d841e14560fc8d0c894f142c68243c387be0f0a151d1492b8501ce2fd82e30a3e171431685fb0ce6326437e8541062651b441b9679142e0a8c1eb8dc5023a129c05a858d2c9e36941c786b9290a184c0d881af0e9e105413783fd00e6145402b86910dad163628f85c5100d129e2c680ae80ab0bd402a42959c12027c1dd82eb052a11a436384a68b8b147c2fd88db0b891a4607d911282b7056c34846db8032003409f46d780ae039493d46d381de466a368c8d706911b2e120837f2bf5001e01e80068d73369435946978a9210cc30684b88bff17fc2344679919a201a2b2c565129502f605e80268ceb02cc3b782908cdf1e7c8ed410b901e042c2b5465f8cf2036412fc79f04bd197679093b11ca9147e28f8f228c2f1b1c4dc459f8cc61a842a486c88b07184c2d9451f8a3e07ac69d451f8b8a15042fd865d0b0632d4add82db287e147c78f8f251de234ec6c880d723a1160e65a85c50bf619742a095bb0cce38d41ea82db0a3e160c1698db08b070c4c41a859105a6185c2cf878f2526160c78f465d8b8a17ec337865d196a15041898e35256e164441a80e30a2a197c2a688dd0d6649f40d780fb222919be2e285fb0cba32d42e285410bf60c4c71a8591106a19bc28f8ddb1db60b843b38d908cdf38d4189859101c6145495088dd0cbf039402b92988cbb13dc65a46179a4e34747a78cca8bf717ec74945938c1e164a26ec42b09b917fe40b85848bfb184c2a945fb83ee34ea2c8c5911c4117de1ef894e8b8b163478e45bda3a627b22dcc38f294516dea3e87868b3f035c7784591903a3c2a28ac51519b60364693458d83f234ea2c3c12b0371160e3b5876d1afd07064389502822f045c0e0457f822e23c22bbc11713d1159608b88f4871703643cf838a8ac722d48e845418a8231321c6c79d07171dac29f8a1f0fae0e341c594528a8307c469d452f879a307a28fcf1f116a3c9228dc4a50b3d145e3b5865b116a2d6c4d089a7288a28ac43e8ea88a2b035406b8dca8a2754a449291d48a1f1e7c06c91cc8a170ac44d88f6284330f3410c4509a4420eea186c10f061913de95b890d0cce0724437868d0c4208f446a9607046a124428d963d0c9513a606e8bf3034d136e3d2829c864b19cc192448b91b6209a21ac4352ced107e4ab961a84c31ea4130441d811e134c0448026883751d415a441991fa16f2126c4f302f907ce1f1824d09ee07cc0f043cb82ca52541c7c0b9017e009a04cc8a301310d6637b86f508d10d36025958c81a3152c068429d84e608720f7c66d0ac207ba126c04f2a22579423441f3993e11a20f7c6030b45045e08b81f915b905f61f1867302e207840278195088a1bfc234411797621b44284856d071e05f40f78117049a2eac549829d03e50936126811703de) (ReplayFast.packedGroup 6 0x1e0466040618a8e0182472c5e901bd1fee1078d0287df16341f786e680430f3401043ef91c604ac0ec80a9293a23940fc82d70ff60b8c66888ed07de3482472c8e303f238146a548e383f216f2413c3ff0f06233c1c188272a45234e30a80950369132e2658d8491a302540de404b8096554a430c2ed246a047c0e688608bdf3aeca4e95cb2ae605d2121c24304dd116602c8c89046d096eb2a825b0bde116451048c788de4f22462d42527ba16d497645278a4e317a45dd2e10b6a4eea45bc243011a01f23acc69308c2150c3ac47478e8e1d2c02847a78f4e177210cc21917cd105e1e88416915b35144638d0c915738142de47938f261e943cf8d488f271e4c69848a7802a06f22dec20518d9086610c8bf087df09cc2de83ee90fb082c5fc47938f3a34aa22dc45b0f25208668688c51a95148e3b683cd0a451fee0fc8ce083f733840fd8dbc8e670de40b3885706b61ccc2f047f1908236ba3f5c6cf2ba11ede3ce829c8f1b0f346ad42818f4a0a023c0c84119211dde1e68c768cb709cc32d47758f3e3a1a3afcc410a1630e23abd43f18822054601465b9082091231fd6311e090c26783879f1e6d09f613e92fc85130ba41e389810512259c18440f78cd203da144c86712fe26044b99449051118deb0f86c3292515e60af95e68a5711f42954541873e510a008c011001a05d223ec54108fa22722a0c477090612148b64537a3163ae423891788a5759ec8c444dd809e11021a6c07902d9085e1a689c702b9026631b863f0132085a18cc1bd063206da26cc3f911a1107e3d685ed089a59e4a5787b6869b1a0443e42f38f4a0d3213ac39f04e90486179812129d50fb61f68199030644aa1f6d16103024b2a1aec35d217a37921aec79d2bed091e295824681330264456404987c619ccb0e8048869b05744d884d8856f0fb415b42b1925a337214bc41f09c104be29b8f5a823f047c097802682af19cca36960d28aa593c31640c58c0a055a058cc51186a30e45f680b1018a23748d68667121a0b6c2ba80a9061e225c6248c4105623042062cbed1872243405480b1112e0a5c45988db1882131428580c51e9e145c60082d3181d031662c8bf907f2031214bc6670d160a5a1a0c79d06cd0a5e4f2813b8d62181c2a940b198722fb405882db00e604ec14b865b09b90cee3ba8c0b01ae2fa214bc0b105c204ec05882db052e0cec45b8c04867723741a0413b81620a5c16d84f70ece311460a813b0676318209dc8dd05b6038c1ea890d145a1924283813b2ae60d34359854f0fe2449418794c90f010a5e61c80b1052e2fb42a0865b05b60d7426ecbf718820804608435d89ee0b6c6228c1506770cec1708c06852f02c414b835d18ba0b6c51684dd03d622ea26ec7fb17b10d763af80b50ead0a5e05882db00e6225c14b8c4b1886304c1658bf8852f02c416d890d0c9248c43bb835c818b035c2bc40b19872315c5f682970162137462e890d01521d4428b88b517e203141e48c1a89bb225c5f640b198ae0a5c26e851f0a7e3174433865b0ed631245f08c41016215740e188ee8ebf2fe40f58be289bb0a5c48684f70152315c62f8c5d09ba1a24169851711a6302a293c84118450a5e61c829717da236c09d86b3100e01cc48685070c921bf446d80b50cca0f5c7049625013e229c41087d50ebe1faa14bc297016a1d5c16e82d70a4d1d5e5f281eb17f50a5e039890d0c9202d43ab82d3052e1ddc62f875f17ea311c60782cb187d1d5e48681c90a0e192437e88db016a19941eb886d1c121e341d8809f0eae140445388210ebe30044728c0e9043208462d435d988230443d2835c912b199446d86b0904313dc4558c0711c63052062c76b0cb603143cd8c408fd72fd461f8c0f06be30823afc89506bb31346088c2318820d745fb4689916a3172293cc57189a300c5fb8c4118221a0441044dd90d2317432d8c57189a2fdc6208c490fd6157429382c2856313743af82b08c3b187462e40db8d12036a477c4c50cfe54122f2c4c50f361792472c36f187d228629f88a08a471e7406244dd8caa131429184dc91a31e74262852711a1036e3d280db0439238e4658c4489b319fc262852309b1234e32d876b063603ac97c48d181b64bda410c5271041232e2938687104123063b2864891772f9c5f4836f17e122de609836f18850d06a2a813b068122ae27b8bfa91530e8413f8e088c3b22e462f422181661dbc30e8220914f0ff420a8db11a2522864a8861d8c3a4be244ed39327d611fc8c547bd913a1ef460a425bacaa17bc12d489d8f3e1e74622489981ae30fa44bc4f718bd22563ce87bc912302a448644f791aa08f4346862110de0724333890d09ee2794b03849128c1223e62e8c2b1186315a070c6f101c1222604f80c690ff34142248d0090fb052c420906090cb586c6e0486386ea48ba430c27f10550f061e083bf1abd04de6a2813719c1212eac095e7027d211e7ca8e32908b33843d28d2c908725cc48745258a4a3a0a409c8131a9920fe06b8e82907b333c3b88d4690730904137482b8802558210cc79f043120960fc820b17dd208613983f5098a1e7cb29481b8d2630a2409c8bb1a891dde6e2886d07aa07241fd85010eee226a408c76f1975200e3b88f368ff72f5c1b78bdc8ff302cc0588c76802719cc00947f384e655a23f6c7bd181d))) (q (ReplayFast.packedGroup 6 0xac4735420f89ee0192105c31301c619fc1078d4f1bda3bac79b8f1b0ece03940e283090415083e009831301c613dc7708d410aaa0eac41a85290ef649f20fcc2f905c60c4c07181f9041e236c32485070433201cb27420f802603942aa8f2b17d637920fcd4e503f1081675180e3292a583405481fb040a235ca2a876501c234447488e7b0ece157432a85291fae0b0a102c0131a1239cc74d8e8901ae14a44e9855d0caa51547eb8765058507ee071867f03f608146888dc11d2239ec750876701ca07142ef820b8aba1954262825f1f9a56f2102c7410bfa37ba0fdc01301c619fc6848e731b723a2474a8555038a035c29484c50aba195432f825e8187030c0fd820504163c1c00984f71df1082e1ea85ab039221b4a4a8dc52d0e23641c995cb2ae6031c31685bf013e05d417583bb07fe1d9c6988e4f02a64872102ce85026b3a1c17c80e1026907ee1708e85026f004c51684211d35030e061813705f207ec78380130f1e0c4c27b84951dc235046f18d97106a0eac06a80b3240a3d2c94941fb86260be40fc83b100c107e64678156826f030c1724135802639fa061c013018604d477c84f71e0d04d6a728f048187004c73f8e850cf23a1a032c0131e5901867978013841e0814009806104162f82030c06105ae082c0098c2a80c3004c1058c1100ca01843ab826080c3098460880650ebd004e09b80c3192e019443a8013026a147c33b865300c252f4a1f81fb0c4a24142f481f90a7a08620fdc065002650fc12e81f91a06129c0fd421984321a6c1f089e1288a33ca061c0c3064a1a4c1c582e317bd0e2e061806500260b840618c97064b082c1928c5d064a019400982e10a690c960fc820b17ee019400983250b19030e10585150186548409bc06505ba004a061c5150a761b9c032801305a6030c1898065002604d40fc867b0a8e0e4477a869b13c2511409b428185020e2a29dc1f900c235321f7c84119f50f8613d83df03920b4c674812b06f248bc015882a8723194437f83131a050e2e6dd879b1b6909860308c5e84bb018475242198cee019447241cf84c2338a06fc3a125f9030e032943f002501862c682d70416018446782e300ca1a4c06180df29ca0e4c29d85550026073a061c061119e0b8c03283e10026030c6d280e304ba073e19d928081bf037c03088cf05c60194349853b0aaa038c9408c8101aa036463340df839e030c03088cf05c61a4c29d855500ca038c3e092808187018446780650d260f84009957a80c3082c0308c110432030c03082e300ca0e44a1f8825103607e41c58bf081875484030c21911c60c4ca1f8d5100ca04d428f867705c601840fc83ef1dea151c34d89e3289234dc69180df0ed633bcaa08ebb102e0a64061421980ca004c17191c700ca004c3498c2903f2086443e464f8e36098606c80d51a5d0196107851503f20194327881280cb0984413806484c3193c130465f9f7656f2327c64f03f2019445586e68c9f193c0fc86dc8c9f0194a1186e685ef07c460e406580ca0bda04cc72706b50196032809903f2204a2dac965258114963c08cb4847349fc90b85b524cd05b6035816c813308e404c81f91159026645985250132201c471409987fe22cc292809907ae21bc32788e30ce618b4a2a9437292a0bac1dd875b05ae4882327c3d711661f522a3c5470a7a3482292c23904c307e436f423985c6083c32782f9116656540fc957d292a37141f1862d28aa113c0ee80a9021e205c3b287fb0a4a17ec34782610c5a5154b3c82ff0fc608e2327c1f910410436371810d004d18561cf96748be717cc752401180221cc2292c5ab1dea149468345f988560c3a1b4c75b06d116063c9858119bd177e140877487e3228c2ef43eb87e20fac71943c5878a34b207bc66901ed148e45a852288b30de4430402f805e1162123c67f048d0d2e32b834a8be716ac423448d877e23fa23ec5e708f909f61f588f881330e8c04c40bb817609f20f7c66d03dd072e0e5870486db1cbc38740e1891a0db201cc03901c116f63cf8cae802707e42c68013062616f22a1c1ab28b6009a009c1f919a207e469b801300cb0b8c2c6406183f2352a009c1f91a8a163447185f30c9e004c03280610c160e1c16b865f19c2150c6ef40618a3e3bd433b80608be701946a5459f902a34aa2c0c7930b3d150e0ed94a301721a42032c58d05c601941f7c1f91a8908862fc858080cb07e42a383ef0b1a004c47182f7078e01943278d4d0cf6150c34d85e71dea0e1c04a82d7037a33841e582211a45150e4f0944510d60b5c67042f783f233ba124c8cf0add004e18781f907de004c2a185f31a9633bca1d80de802707e42c688e31b8a043ca4a80a90492004cb4b8d228027163447185f30c9e004c2c682d705ed004e34980130c2a233c3ac48a7914e06fa17bcd4d1a8a338417b8d16920f3a342158e6c920b07e468145258ca215742c089bd134e1492312c1f91a0d14d60fc8d0e86ef059ca3442498ca214d421585f30492278c34d86270c4a0dda124c9a302fe092220dc41b11ff0f9cb4748fd8eda3baa41cc37f107123e61fc83f51b8104860af81208cd3073433448f78282072c6e148f5a87247d2334c6690c96132407b45afa5ce4fcc2d793c491e3131467b48eb9ad223ac6d942b7877e0ada477c37f1d550ade1b182b68f03) (q (ReplayFast.packedGroup 6 0x288c514892b12ee26ec0f384c3028a13f421480ae835739dc3b98e8282b3199c2d5962b2cda153c071873f0c3e144c9379263061e10ac2248e7082a30b7c049414d81260b8c10a40c38026035c06a8dcc816f004c6f040af8b0a242c2be40938126338404980af016e379c061803109ee37ac1e48d530eda27546e840c38062379ca1f84f71bd624340548dc90a2e374205bcdbd012702bc04980b71a8a053448680a909ee0c4c0188d4d0d02030c69b414d9a8a50fc01883c9029a1a0423a8d22829b13dc6a640b79a1a024e057814d006202dc04984f707aa3cd46cc8151116616fc730835f1df9054640a8efc812700c405b92b7023a243405484f7062603543418093071e014c0618f190f3a22d410e820f04e6152407180e517d6361a061c81d0cae1fcc0618d9e8127243405484f70626035434181c5079205440ac879d08ea22d410e8d7d072e024a05bc313287e02dc78884f70cae3b8c79a82011df902de09c8053121a02dca1f92b7023a04a405484f70626035434183c902a205643ce8475116a511c1078e3f0c260df42a1415989ee0c4c78c41518d06030c32b855d10ce3ba429f876b05863c120a6c1ab015e00c41728e8d1d3a038632b855d121202a4a1f88671cee14fc3b5814c81870dac45a85b6815f004c69f80131bc2004c05788b30062030c1898e95297a0382061c0c3006103866b7850f1cfd030e00983f501aa1a0c0e280af11660f2443a88671d2e3c34004878707fe288c517892b12b633740f38e5b028a0df4157897b04e60b746ca40318186081401840c38432030c0ac803105f203840a88a2d03ee35346968cd106de348a069c01301a508860fb8d4a82b3056410ccd4b03ee00c20acc03102b208160fb8ce0839f1954161417f919a08120acc3e30062101c06188a5039e05640fb960d077e101c45982b71a6e351467d855d20e228d451d817f1202550c1b082e52c1a34dc6e2810f07c62294054943f0272348c0b18089114219540de87650bce08820e7c031018607dc17c81cf040a35320e7c8cd1a990566b1d94548187004c069803180620b8c061413582a6210490d40c38062030c17c813502b2056c6f482f9018600c409a815902b650fc1ea8893043216fc07180e504a208e46a38cd3039e33f47e483888473094444980e507ee1deca238e4d1ace398c5f5866f0a92258471e89a9048d086606182f9006204d40ac815b1a96056401888b305f2030c09a815b287e1a0406a8f330f6e36720adc67127da0c4c44985ab11b6141c6468da50d72038c30981a5035e59e442e951f0432056c3f88192843316ac449885d07de064a0adc5ab1126217406a82390326210472585331cc105660098031026a50fc061868102b23ca46a08de31b2e02bc06a879d04e622cc10e4159802619c49f6811d29460c4c44985ab02b605646f0415b90da0724316945502b6202c2b54159802650fc4598d3f00261a0406a8f270f6e365209ac031026a08646f48031026a08646a580c3006204d410c831307aa035412485bf02b20944a238e4505963932128c79d0f4a3bfa0accf1302b2394a124c0c3006204d410c88b31dce142c781421991b6201c0ab4135802600c40618681026a3b847948d411bc602bc3ce853f07f222cca1682dd092904d600983131bc2004c69f80131dbe004c0e280af11663714087949501521a0443482190aba19547939667114228d43b2817f026a245a10cc0131e1900c6018833d042a3a8c0a8c8d7089d00c606180310432343c6df8e7902a252f46b9836f1d090866b0694950152085451688d728aa08646818cd7198a0dbc68242198eca21a410c8db31b6e36d42ae86550a520b0a10cc2191ced09161398244843308646b6836f1cf9086632a82011d0508560098e968063030c0188d0f1b7e05440d5d4bd05c9054673c8e8f0caa080474240319a1a5834a4a80a91b8a047401894550eca3a744348e771d1a14fc2ae8655029b0b0c7414031815205f43408869116634340e283f91d3a36f406a96670f3a28d451c821d12660e5c13981e702a200c405b88eb09b235aa018c681112605dc1fc8e9d1b7a0354b33879d041e28e410e8461035624cc10a827701c6039488981e724c20534018857e841f03543ce944701aa0fe434096670f3a28dc51c821d061e244c4af8a051266085413b854501fa0acc3ec81e70106567c0a68564826b13442ff40c3818604d40fd8f39294619c49f6831305f216acb4b806111b6141c6468da50d72094407187670c262174b3c951f0472083c299852d1d8d083e78085451d6d07ee1ea820f07fe092209acea30026030c1f181351d362294a1f80b90da20b9209ac01309f63a5a061c1350186083c79c40c3818622cc09a82e303f5082e774855d0a52195416182391f66153c2fc41fba8aa18b418982f9043104de0098efa826b3a8c06188b305f251543b281fb026e04d4b0694950152082c0708e911cf635d429484c50caa0f1c270895710c9082e0098e731b723a246b78529098a19541e38296826b04d40fdc20b2c1a07ea105c0c3116607e417c8e87040b5254b06862d28aa1bf433981c90d1a37bcb3c94af106e0bfca988491053507e600980ae8187004c17c80c30cfe038c10283d5062607e4105820f1e62353c7758f1b0ece23740e284c50caa15747eb85bf122e) (ReplayFast.packedGroup 6 0x16d415a40e18b5621746a68f0501c23c62097c5ab10ba38cc6868ea51d06035c09a40cf916605f406781b1117a07ea067d4550eca52540548dc52c1a16ac42e8e330be63a746868ea51d1a054c34188690aba07fc73685eb0b7627044e489a3126a04bc66e8e77019e36940a641ffac1a3a34a2a8765292a02a430982c10d663a0c73b8521039d06c60fb8d4c8357184c11f40b38012056c01080d1116602cc16c817d82fa06ac46188b91e6906ae74e88b51d4905f67998f39117a3a8a068c0211166056c33380090b560724437868d080a0dc411a95bf01561ac430786130f621ebc068855310be50fc0ed8231062e1d3c27384c923aa04740d781b10486009a070c0d704150346004815b0cce16ac3468371046a1ac4309855303b61a3443786670392134c1bf81ff0c96139c26488a502fa009a059c4010cce07241f1960d1b8a5a1c3169455023a1bf441b82f5038209ec13f88a9004e1ae44bc92348043002416b802080ab4adc08e812907fa0c4c16d88db0c92141cb1482d32c9e279c35c402180120b640108055016601540108e331d4a143451c893301a23432059c1f71a9a0adc67d40558042056c33380090b5605fc3468055025a183ca5e86bb23da14840d5820503ee33ec6a28cd106c61db405980e11a4613cc2d24205835601540ad817f0cce183c8f685210d7602a40ee83bd297a04b43468021001216ac74e8d710eda03842d2842909e608ac73b40e1902e54dc5158a050fae1e54512951280ab056c0bf802100aa03840fb8d370f0e28bc480848d19f503860ad802102fe015474687871446038468642019e9e3a0a070c92b1c66034641f8cdc80ab0884751402182b6002401080d100aa03840fb8d451a9a34dc3c38a23288a110c69640e18012056c01080d100aa0f2474e8d0d1d1a3a940708d710eda2754741417d873e48d2068c6672c1a04b430788e10d5e18e42d0924d0e063b3c365883280ab00840ad800901a2352ca4a82d100a903460fb802102b6199c068960d025a183c35d88e11d4e3a7c68791ed0d5e18e42d08e8509e601a473c40d18042056c7518e9d1d4a5254068805580920152068cd0d287e39dc741806987f2034202ac0090b56134c1bf8069071e022491a824b00aa20e2034c0090482134c6e283e310da100433385ab039236c44548e0902fa055c16781c10142138c2b5864b11de175c34f86a1059a520c25c800b107100860ad80090b5601a4100802103f707dc6a2402182b606ac100817f106a081410781f71a6e207469b86570eda1a3443780090802199c2d581c904820dfc0ff864b03f60e7c1d08357246a532c16787951146137c010420f83ee3342102c2d1001108060ad80090b560804034c12d0c1e04840ee86bb046a0e7c1d080688403056c6868683038a06ac433868d10de199c00485ab03923a342ae86570f0e288c4bb84c30c9607fe269824106fe213c2b541fb8cce2294a1b80a10252031c20e951909da46ac07d94028357056c0bf822102b605fc7514069880209041bf945d109e0d5ca1a81bf071e138c03482ce83530b5c004415b80120b5c06041598792102c1138623051102ce3b880b30662583a0a8c0131b29034606b85e48127004c69f40318a6602cc3b7865506520b0c4d5839912b219d2004c031001238d46d180091c6a00c404983d509ee03446778e3102a238ac46e8e170b7e0d7c6fb41518626387432b80d50636148c707943f1ab50346004809309ee38d401880d119de38c46fb835f1c2d053635981af0325034e00485070c920c4c71a815b2c9d034671a8c8d1c5d024e0048e350062024c057c1f719dd024e0048e35006237fa004c01300620304057887501260b8c00440af80263e6405740c18026309a049c0130062024c06083131e19030600980af07b603040fb81dd1a6503060098eb4812700c42d5856d0182024c057812b01a617bc10a85870706234a049c0c10062024c43a856d039202bc1ed812b05da24e41bc8d290daa488475d4093806207ec0e480d101260f6c095893906f248bca4e8ebb045a2222068c0131d3238146fe40c181a60b7410a40af80263892049c013190d021e0098e4111da3582036d49507c619cc0e48294806301b401880870126353467088b9015e34dca5e8cd1102a34b2057c093010e3534340803100da22e43ef878714465114422889e810f00c443a82f90b5602bc3338093010e59b434c854f0c1e038c30f88351a6e1f0469680d11a2d021e04980af0062021c30794bd046a22cc6a28ce119a2143c6964087812601b4057868d006216ac6a283e919c234dc461855d03fe021c68b8583078a348a043cd370f0e28ac4aa8a291376195c40e8695010e15f40878301085647541478d2301823342068c81d089249ba057c0131a7e024e0fb806d80da0b8c049406d9a1a0534049803110ea0be40a880af01c61cfc03681ab1b7901b630786990cce04b42a680d10ae218e43e8924d035201b441985f30d9e49fc9458193261e0c3c235927080db1aec0ee812d02420e3c0b181b700da1502057ce8d0062024c0a6887505f21c5c41a81591b7a03542d580af10ba17cc071929e815f024c0a6803102a221d417c8717106a056413e855d0d06199c06a837f0356153405786b301c6184c93e830f0a5a3a0a057c657038a219c45987f70f0e))))) (q (q (q (ReplayFast.packedGroup 6 0x363a025c0c10cce0024039868b0c12012c03a80550ae201742b087990e210176060800900e6182434586670d5e328c02a8571006222cc290802100b9015603a804b00fe00c4060800900e6182434586670d5e22cc65185210042238403680df00aa034407081f70dca352c67d8cd119de0f9c1b1815881c31c5c6868dff1d1a35c47198ea31d0607141f583cd05d2219c3c380d70d0e288c5148a2b125625cc4b4891303ce03f40a28287061a06e206fc6670c12158435d8799022e1c42068c1db0cce06b48ea9437011202e41cf810c80db1eb421385a680ab030400480730cce01d4036404b818200240398667003600240398075009600c402a808b83561c5a02ac0210062002403980c100ea182402a868b0cce1abc470808b1166034406f8119021e06a206fc00900e6056c06040d1804200c40048073018201d4025860900aa1a2c33386af11c220d44598ca30a4239b474e8e8d1ae23a8c3b6865710f21cdc10082e51cee046400480730c121014045868b05920aec45880e110a6034419580f52346467423891828117059c3d688550d8101d601880c1001201cc304868b0cce1abc4598ca30a4200842c1813900bb022c0bf4055801201cc060868b0c1201d401080310b06012c0ed805501be05940de83610232043c33386af116605340d8805d1bfd05360048073018202be304837680eb030400480730cce006c06081710062030400480730c121a2c33386af1166328c29080210aea04e417281cf00ea068c8ea80a9029a022e0fb8d4b1a4634b47a78cd080eb00840608667115200c400480730c121a2c357857511c210144378055036e04a4057802706fe022c03a8d12839f008406086670062002403986090d16328c09c86af116614840de81bf02ce043c0bf81b1835206ae0fb86e482ff12040a64171801201cc0adc66700d9022e00480730d16182401081b7025207240ea808a81cf039c6614139825a158440f81ef091e176a070c667001201cc6518021039204a40ea95190ed101d603a8641014d00c66e28031292a0474070812f81120e3a070c00900e6030434586090cfa00c4333809500db154c6514031801201cc0e480c10d16199c4368ca300425254b4395190c96159c2ad80a91b8a182433e817f2c1a0f8c35788b30a42038439b8359106e0ebc3b284f506ee01b41f28139006221a40978f111dfa3b8c0e78d44825f53d40ad8e4b06c6385a070c0c1292a199c1f18021001201cc651812f075e13d434586090cfa1d946e280e10346072443696872a32192c2ad80a902fe583435788b30a420dfc04583e5027200c40b895fd03f505c60fb8d2c80630f047748f191a9a3c146cf80311e69056ea7a87db141624041cd81f7199104e609c8e8310d253d46858e75039e3a2a097c0c11b8a03840d1960d07c65254333800900e60724345886d19460084b4395190c96159c20180a9021e182433e817f0d5e22cc2908817110659e4a57812f06fe1e9c19587b302b610ec0b881a983ee06ac67d41719d063a746868ea50f36035c1b392870912444a0adc3611166056c0d48e611b3205c471541a9835207dc0d5ccd102e233ba0d4ce431bee35943b7960282b73a746b88d0d1cee241c3b792d503c6497a097c0c12c1a002403981c90d16199c4368ca300425254b4395190c96182435788171b8a03840d1836107c6156c087867d02fe22cc2c1837f01160f94097815b035207dc6688d451d5228ec480839a8353385c6c681711c9504be6ff8e9d1d1a35c46868e83025e39da0b8c3c70835056e1e081f719fe106c67841399a2238047488e7b1aea3a84743812f878e00c2070c0c10cce0024039868b1946182433e81bd01c20f2c2a9404b825a3d4c35d8605103e012c08cc1db036e4c4c05c86e281bf19c41c7802701be3192070d4952d0e371408e86910142182cb06867310da07240de8119097e093425e40d1a40643fc24491fc819f13cca9440b38a5611f4059889d08f64e7a059c48729b5022eae580c7013e0c2a03ac68f07e1015608e8161036d008616e83df001201cc0e480c10c121a2c09c801902ca022c13d802100ea0a342f085dd0c86347c162830a8043022c13d80c1001201cc34586670c121abc4598139287e328c1ef8021015e001416a800900e6059400c81c911c2513c02a830a815f059422a88b681170304333800900e6006c0608667001201cc09c81650032005c2fb943f1946154c071808b0d2209543c8405d9d1a3a8c1a58e3280ab215437985528043002403980c102720f7c33385f7287e07744848ca30d161824516817108d221b400b800900e607242a984cd0de61154045836d097a0d6418b40098352004c0048e35184d0026004815b004202bc02e8cef287e015427b82db1c5e38c41fc8d5b1c5622d43b694f51c2d0176004815b015e015427b82db004202cc677805d1c5e38c46ad83cd1c2e275471540b380120b4c057c021015e37fa010c00905ae0084459815b01a202cc06781ab01c204ba0a6cea31d0635c473b871711e104be09781b111720882097ce330be634347528e831cda054c34180d7089214b4498842d0c561062070c15b004222cc06880b3019e06ac2d5960d1b8a52543169455089e0d2451681f3021e047405488172cf21d94ab9809d2a3e05d409780e103ee33ec69b8d2d1a2e) (q (ReplayFast.packedGroup 6 0x54cb0288b302bb08c4601415383de225c0398841065a05bc09a84f710ba2fdc0a992e7045a14343e5815c845b28e449980f319b904d662b8135112e07bc19680b1287e199c16d861101c60cec039816f242e21040a98bf117ce09145f44135826a0cec16d889917e904d644b81ef016250fc333813517ea2fc45f382db0c222fa432d8072826b225c0f7832d0162199c27b822d061e14b461f82db0c22038c039816f10ba04d2116c89703de0cb448680b10cce13dc185807302de2174293815301f604d4a3f912e83df13dc62f83d503de22cc3ea8c2283df08b40f78c4104631e6c3428bf707f2035c2998563285a230462e422d816250fc60141ef85c6315a0d1c2310459021e04381ee806305440fd80930182038417d827d016e00c446581a284fb04ac4c2864d1d7602a43b8827d1166203405b8817110109f647680b681db4764076931b237506460df81910161090e3ce8cae830b090c0cd81852255090e97581812335067e3e6824304f9062e0c5819f0f6902ce05984c1061d062e8c4818b224d0c2e2a484b28603199417d40f188920c3a076c0f101da43e2144c4bf05120c3a17fc80500710bf603c91f2806712ec019830e84b7096c18742fb9812381407042f7942e012a179c2a701850ba646d8da511290b6631d86ae85ab0f4443142b585b2081433382b5116638bc17994cf0012164215ac08b1c2e0ad471782050dca0b546ad82f71e9e0ba42a68e0e85ab0b8415ac6e505aa022c3728e2b1c5e081427b8e3105e600846ad82b50eda275470b42f385ee1b92177c1f10dc90ba61028e2f05b2199c0048ca30b210b6637282d583d6322a148ce2b1e662074788410d8c1206da018c2910062560a061c0c30125019619f9214806301940bf82e3021a0be401882fa821b0b8c0868e0505f50436018810c85230a4435a4295814a0eea148c2e302fd02f638080bc851f0a9c05b411386f2044a144c28905220a3c14a917a859f3cd49d88e60859705240a58cf4858f353445a8d4a858b20ec65f42c38d8e5b5a15bc7eb2cc10ad61e4878c85673aec025428d90da0a3208ac7192bc50446088811519610ac61c0832080031c7400042af8f0a0ed214bc2c7052e4de43e79374852f0b1c14b87c926e50a5e3e282c683134b1c8ad818926c50a56148846d232d0a46144828f090611ac8be428f890e1214463428d90de05f400242898a6e3ae4244847327790a063ce85bc84ef09dc1408ea0850f0a1c0ce818325d50a1e9b88185259509fe318891a84f70e747bd403384f61c3422b803284fb37443cd8dea84f71c3413d847b08c645f213dd16d08de4e1213bc2810bbe3702130d5e5087e518c25b425f8c6627e212ec71319450956346853084a715842b4813e849b1a2c30486d88493126c98742438f3a18fa0eac79d0f3e393a0e9c621261a08f20e7cd991b3e22d46ce41579c56073c29781d481a7512cb6d40b781a60b5c05b40d385ae33840e982d71bd20b5c06982e305ba236c0f581f11902055c05840d385ae0b8c12182dd01c602d407288db03d607c41248c811b4a034c60587ed06761cd2069c66511b636940698ca300e509263328c83182a369465180091bb9074e16b82dd1aa6090c0e988b505ae092467081eb1901092627b8dea83a7093412182dd05c60b5c0e984f70491074e071876d10ea092431087950c6e4a5c1298cd903a6318a129c0d703d631ea126c2d711aa37ac16b824311660f343b68dd10f3614cca7a8a1d0fae0e545008a03288a52943f288910521092e36a92210f7d09266f587c10ac63742123c6c329dd090e16b82e31bcd08fe6a28d4b0ed6348a11cc4cb04721dbc47e423990063b9211acc710eda32a2118c7e7198e1db4692422d907a3482115cc7510223292113c149029633e2110c3b300560c8210ec2eb295e1422011c555038a008a10cd0fb01f246320d6cc0d02e206b440a81fe842f0b8c0fc41e9a31e060497241df82b202dc5f5817e838b2ff424e41c3a87e55ea09dc20301bd044e176800902560f6c3a88e0500e648bc69e816706b6094c0da410f916607e2036c4ad008a585a000c335100a08bc42480011436077cab6405787ba2234414881702763a741ee80b5021e02c41c18c8d0c26240c20a832707fa015c69a8eed1e12086478a405780da039476c865d1d7a015c21593b480db01b479a410f9e223bf405a810f0386196408981e91a7234846a4867f098a21a41f9410f816a043c69c8c6b1a92122c1fe83fb0b02085c67c410f816a3cd434381c510d208747718cb90caa131495b810f07e508760398cb28433375c1af8e6082771a2c09d420f8d0a136a009c01305f9082e009835c8163004c058420580260eaa01ac01300690806009849483ff004c5ff41fb80263b7a0f9c013119107be0098e5c83cf004c6ab41d5802638620e7c0131c4d06c60098e28835b004c62a41ab8026314a0d4c0131b11068e0098ef882ff004c7934171802630f20adc0131c2905660098ef6829b36aca324145826620b42d141398cce51b402541198c0e1a2c2d9405190e221cc0284117880a56fa086c0130c510386009892681bf004c65b40d1804200241c283c3025601cc1778ebb0bee1b5a03ac8d50d6501b67718ec51cc2379c1798efc80ab004c02a405d802638a479887871e1d01566ab8d970f0e) (ReplayFast.packedGroup 6 0x53e02c82132dd24f949b0930b0e321d4ca798937127e1ee42bb898d047603ae218881904a101f63a58749005e40942ab86f50dee222c13484210df61be4135807d02fa053c88c925524ca48cc9508059010a0c3cb748303251a49ccb3980ea829f1bec37c86f701de45948d991b522ee450c02f803d0f7503ae15e92a280fb0b7405b82d700fa03aa078c76d199103ae3e080f1253901f62ab888b039e09cc3e0807d01d603c631f879d0f9903ae9488877253101f679c82511e06444c93096e9031500be13580eb0e961d242ab81170aa6198c2af86af057a10f444986f50dee222c26782690df61be4370807d045a217c19681f509f20a9c164802f01e245fc8c19187028721dc2048ea281e31bd437b82690df61be43a586c50d861b84078874d040625144a38139294e28f430c856d0286053c8b98461227d053e0a7913d22865a9c20481f2829f0c0c70b402f810603bc02c8237128a537401796e924c653cc911402fa44a49bc181802e80fb155c2a986630abe1abc15e82330c12117c2e683652c0222bcaff807d029e2f52075c74b0e92155c08b85530cc6157c35782bd087a21bc13486c508c6119c30485c104d62f540e4943f0c960b941d880ab0592119488480eb21f1119e3a4874b0aae10f408b85530cc6157c3578463057a1bd437b8269045a217c0fa84f904d6222c164846522ca457c8ac916310ee03c469781f71d09119607796e9248d118e37a86f7111609a437c87490e964d641359157010a223c09c837088c300f42184457a2ba4d54b74935c88ab15cc187912c889f3c5c4618f10889311248b98325230511261ac830f2715110e9d293cf2dd2467221ec7490c420b5c27c443baaea532c28241e383c634da21cd02509f2228c153892927a110d621a939122d20d649c04435886a0c3cb7493ba886b45e4192918885370a6c9ca442da6525ba499a441b88364e5a215c4b70ab110a6888830f2509109e45986a70d910a6e9df96e92319045e14d811709f110863a484210e960dac77e44218e960d9a20ed27b03c64b92184d0a5061242e220dd6e906c64f0220cd19b27de0c241b18349282a4e8cb1193cc846b08d49e191912dd24e62205d41d26f24c748d493df0942509a202d3a327120d648b8440391064382200d1af27c65ba49d943ff9dc63bfc3b88d8a852b0a5432543f787ee45fc8cc832522dd0fde1fb93a106b24e1a1fbc30f2dd24f2a1f9c191124a02ca1dec3e727550c9e0409651007a45a211ac23527160d248b9423586c60ef2115c6c5087213320b4c22b18ee1dbc11a411382264ea49fa83632341044e089939d06be45da089c245061e465206ec3f30cc60e3c330811317aa0fec1e88375064e03740b483ff082a1a9c35283f701650ffeb2d83f984c60b521fbc37507a20bb487282e3291a0c0612c81a681bb0dd41e8838f07e61984089830105da037442b8d3d24ea596c20b86a70d4a237405990e50e9d0b6e16d8e76871f0fcc304816706f20e3c0de43f586f207b412b81bc87e7044c07043eb8c5e18c41f541138ce2199c08983f1873a02c21f5d5890bb50fa69a9832926b50f9e0b9832527a90f963d480150b490f8e3ca86210f790f7e171810f07bd0f860b881ff07bf0b8c05b850f18ad0f7694e928f0fa649ea1edc551017b0b8c2a7854b07b6085410480b10012012c305812b01790f6e2a782150a9e04ea1e7d6132b690f3630e8c2a879316bc45d85b10b5a4b6206bce8301ae34321e2c3c524b649a41949282878b0f1492b817324d50f16192834b24b90f0e1e1830f06b20c6c92b94d324b90f0e92d96ed2dd24a0ca69926887830d6418d926a8013002403943bfa7364f14b749192876302841d843bda3060c848c84031a93a00c2101c20303ee07ac64943b5864a45d21d8c4e709990ebe361930e8597052c16580d919a90eae72392210a050e760f880928737199c1cd418b9af21e944b089a903150e6e00494cf00e50e661e78776872f0f4c2df423f872e3512034c23f03d633046538069195908fe6a68cfb047e3e6c696439783d632e21cac713299d0e46a67838f8c621c4c8a4859c86e35bbc1b8438b8cc216a21c4d3ad048a505a03dc68b04fe01ec12e42d98c660b62101cd050406319a1b8cc6d04063432159c37d018102f620382b3022a0024a36949d0bf618c43178031087a02f2187c47f061d020e041830e86df14e4187436b8a5a0c3a1b3c545061d0d8e23d830e86c311e4187435f890a0c3a1aec5f1061d0d66239830e869711c4187434988de0c3a19ec46d061d0cc6235830e8653119c187432588ca0c3a190c463061d0c6e244830e8613121c18741ef8c0a07ba12ec60904b909461288308800f11b400342f793320bda158c3d1056105163358144822b101c025405f80be045218bc48b05f5042e2e9810a84430e94110406d8df201b2186c3012c5d0c2e006843485b73ba445c8ee684fb4c14b4580b284ef1be426e424588ee0c3a0c5c51d0c4e14620c4c18b03110196122806524360ccc9294065866a0192122d213248108c62fa830e845b17142fd8c990a3d07be2b087552b86058407b4195841209da0aec7e10c95054e25e82890a920652042c085061d04d605881350a9a315c620890d016204d427a8649112e1a2444b80b1287e057209acc41016250fc44b81350cce))) (q (ReplayFast.packedGroup 6 0x502c15e93ee80c74ca49cb805f24b100ee4a294dd044a00ec4a294dd044a019c9b5932522b64da492492c7061e1d4c156806326c60af49b6406786064644077927c80b31bec21082690df21bdc3a58059128a537413580a280b309a421086f90e9609ac03380590105019e216914a80b310d4033917927820164b1387192c7e0efca37832d01764b62033c43500ce27644b7956d065a0efc42f85cd224e5ba496740bb8b9a217a01dd6b126a500de3a481f904b2007c13484210df61be437a86f70e921d2c361888b006e00ec812817d04d602dc05d80852b2e5a8435996e50c1e08d414d841b0f860a4205dd18d2322463c43b825080771d2c3a4842104d2007c01b86f50dee1bec04086f9087a045c05d826b0e92045c34686f50dee222c37d8421003e020413486f90e961b0c3708327019a5a2ca6394fd057a10940c486ab111e199c0dd8ceb05f2580411288af126e13e43dc803a819b1d2408b868d0dea1bdc445801f04d2108437d86f90e961b0c0518435046a0a6c49b88770f7200ec27c81f5115e038c327885f2c024924304836481774c949a19329268e21dc411933f057a02ae216826b2295028e0408327046a53cc041d35326b601f6b74915a80770a9c445874d00764d6c9df8143278500ee153888b261e0cacb4594c729fa0af42128017001a014c16895eb0d56031c11b866701da47c419992cf08aa4714227873c806f1bec04086f90dee1b0c370939d26964dbc01e8225126e1ee401b8117007613e4153874d278e4c3c15e8112807702aca0680e300be4a0201bc7b90dee503c37a94070df6020410886c30dc24094a0687190ea6017c2bb9281100a0caca0893c72d7e1eaa00fc2690df61be437a86f70e921d2c2ab85530cc6007c01d807d111609ac066825901465a2ca7e8037247e48ec8838877010a533c62e40378d8a02ec041914722a245148a780372265020e041808501d20c3c8e79321207e4cbc9799041257e0ec4b2382a1066e4cc205dc6c301de45348a89145229e4484b72887703063172051c88b014602ea066c25922aa03bc921407d8076007c3a587490aa6133c2ab82690df61be437b86e104d61aa412c807d247203bc8a6407d80fa5a2ca7e8425019a451c8a89107224215cc0f140cd861e03bc91b407d805e48dc07791468077007c3a4874b0aae1b0c195803b00fa0334354826b04b24cdcb74914c819b09ac3a4874b0aae1bd437b888b00fa1b0c195801f04d21bec12c80cd0147035c8a89145229e028c89940d781060214b7492f526764c8c18194f3127a102427740cda67a5ba48aa407d8e96007c3a4855704d21bec37c86f50dee01f412c80bb91164c84996932f25e64ccc051c877060638bc20496a11d4501f601d801f0e921d2c2ab86f90d520964995403b8d861d2c195801f0df200ec03e874b0df200ec00f826b06b209648a3407d84b24c9a01dc6c30e960cac3a48553099e09a437d86f90dee1b84135802e806f21dc411402f861e179c01d807c803f1d243a5855704d21be437b86c3005e1aa400f80bb065600dc135807c806f09ac361832b0aae1aa42a986fb0df21bd401b80cd010a0c3c07a835923c2229c0518c2a819b198c361832b099e1b8401d9157226a459c0ce8303019a0ccc8918071087500ee1928573226e527c8ac40378df2155c35486c306561bd42a98663006e1bec22b803b22d644ec8bd803d29e624dc3dc89d90e9a44a415381d680771b0c19585570d421aa42a984cf0df61be437a86f70d8a020c02c80f50076478c83a92ff27060ec4a798427126e1ee44ec956d25a24e9c1f2810a80770164361832b0df65ba498391e929e624dc49f87b9131a10e401d93cd255e1c6400a946f25b502ee3a5802f116600143a485570d52154c33182690df61be437b86c50176035c13580d9221e3efc914925b2496020c02c96e901ea53cc93491bf126e5a2c1d887b92c8e55b494540d9846603640418085061e03d41ac9223248a3ec48de925705420ec4b4594fd2c8e019206cd1052216442418183250ae6067435e910d29fa440a06bd28924c609ac1879114817f228ca4140bb8e921d2c2ab801f01ae028e1b881f7041204e45fb407d8892110a00fc7490e96155c01786a91166154c331826908421bec37c86f50dee1b14361850711aa409416b80e30146005c00f81cd017613242dc85050152488413594c71166001405b840f082202fc1dd886700fa0e6417380eb078603f415582a91e8a210a051c6f50df21d2c3a4826905ae038c81286f70a0e1bec361826b05ba02dc05f80a32d16531ca7e86e901b20ab41f6833a81b303ac2c081f107c6315a05fc64f04a203aa051c0e300fa036405180eb0b0207c40f58c77294602fc09a8779001103ae8899287061e4982051c76d01450366214925e8147036440a8d4903e207ac62b80a31979036669581f103d6315c65580a38012076c3bc407d89ae0ab406a80d901e2102a017c07d005e027616b80e2806f028c04e8504805f1b0c3a5807d06561d2401790250aae1bd437b888b0426154c26782690df61be4370817d029e062c135840122ca46cc8bb9143230e1d4c01e94f3126e24fc3dc8037131a03ac3a6418b84d646d20a7c07f010610040a793b72dd24f9a0a7c0590dc2053c9ac9303271e53cc49b87b92ada25bc9dc832d0f55) (q (ReplayFast.packedGroup 6 0x10541d6864b05ba5462074c015017705dc0b780fb030206649634015810a05dc48692b70cce13dc00983d503920fec00a860d0c0e0dec20a869f01be0bb409184e9058658e4a55832300560c4414c864b01760b5c72340df808e04fc42595810212041c1aa8103069e192c15c82930ec2488200ac37b256e243401d801500ad0376345890d256e011c33381c90c9602ec1294057833603bc0cc924a8077066c19c402180120df4b20401380260b8c0fc839b28aa525401d84f50d66008405c805701ba0ff420682e90d1605bc09a84f7033e039407187c124a2060c90c40dd9b8a19cc1ea888d05d6165c43681c9062e0eec16b80e880af0f543ea403b80260f543ea801305c607e41cd8dc5292a0084ae5867307aa382404f94550e563284ab98393026a13dc446886d080e0724175816b25de0eec1fe840d298602dc06e889b0186015c01d83ed04d6584c3e083dc8077160401d81d481bb165c061c287009307c42c04021900e004e04e828f11b623640bf82fb119e22cc339886d07aa0724061820b01ca0e740108049035a48b4189800905ee02dc0498413081e3714078827924a20c0c089929917d6087400980dd0aa9008601080df0161037646d82fb119e22cc06f81ad01ba002206fc0210385037646788db116606b41e5860b08262342065c2f3016d0306a51921f0d7e02e40829581004e059400440af882602dc15382e302fe104404980d503d6037c05794a3243e1afc00480b9023a1a441b380e30aae49f2057c4130f0622cc16e809303e20f840d5409983ba06d40958835040a44b203dc60b11a1012e3e091c2803f0034305809506ed006e9fd939902e64fc2006c01b003e543c006401f803622cc002800d0026059c34586090d4e02bc1bf878b168653442ce8041019619042b488f700960bdc171812f0aa5006e0b3801b0c0a46b400f80c0803700340b3801b00f618241cd94cf072a04340de83eb071e215c67594c680f703642ab401b82ce050c00d80c0801b0034aaf80c1001a557c10b401f86fa06f400dc37d0b7e095c13a400d801a1824159801b035e03040b3801f05c6237c12b8742803f3714070401b801a1824060801f001a0b7400d860502ce01ecae380332b92585a00fc00d0c120b7400d8167003e01ee0f6826f06b6178c2e48032803f090417180e309f2077a00dc16706fe007c3fe803f01321d3a006c167001a006c0de837d07d6328c060406186be0cc412291668037059c03d80c1001a169c45982dd02b205440308815016d00360b3800d06fe1e2a006c1672b8e00341bf835a801b22cc002816710ae17542e794c7002e003406e80b3003606f40db837d01ee112c275832f018103de49284410456166a06ec7fd007f007ca46401b803600fc854831b1ecd00fe1af809b1edd006e1848f6a8027004c01f8c8d029e006a01fc0130d16037401f801b089a164c40088e08037004c30480dd116600140b3801b106900fe00981390c121a2c06e81670cca235c44188850d5a154c07b812102ba056c01f9679261e16720aec04504c100fe2b480130c12056c7ab803f02820dfc5a14121815e004a07bc01301ba235c304868b0cca1ab42a988b3000a04842b0945f01ed056e009860901ba22cc002816700370c6400d8fc48027059c06082e3016e024c0bf8557054e0d9c071841f0026039420e40dd81ba03640fc40dda35a03741bc815b1069037606e86092c81037630481670721032e06e94cf02ce18241bc878b01ba328c2f088510e6617b4065855302ba0fd4470415d855e0c32065ce3505c60dc200dc1670c121a2c1bc878b0bba19042f080dd07221ccc2f6831d2d32116400d837901ca095c1ec81ed075223843b180ca82b71994a67414f92e21804345816706fa5a94ae181bd0e5e09220a1c609072104de0429582822f38d4010411383520a7409b40f18362079c107815a81db060c8ae40e986d20a0a06cc2e30181002e00f800a81af235483c40cd85da0dd41e88eb305a901f603386a900f902fe14a815c817707241e883fb05da1404149809f1c1102ae027859b2195028e3908083803e1d3a03ec07d01064f5419093f681070d8419493be80fb4eac9c3833d2729019e03383e7077a0d2c9c34067a742504c19493ca80bf0d9c1b78ee280b305a40f581a280a71aa446f88e707ae10aa01ec1a303d607c40b4812d016100ee06a8064803f096400f40378836463a00fc0370df6108400f808104d21be437a86f70e921d2c361803b26ce4e54a019343007a53cc49b87b900a64c3c195918d24f2589c02f80bf0005014e210801f0dea00ec37c874b04d60a6a01dc037003e09a421086fb0df21bdc3a4874b0076520c27c88a3054e014c03180590155018e9a9935b04d601f202cc26b01460efc49b83350e3a3b0a029c749007613e41539483112600dc45186fb0842007c04082690df21bdc3a586c30dc24c3c195968b298e53f419385ab00a6018c02c8945129253744e8822500ce4dac963936d0e3a201419f884c80c74c949a3914b25864d240c383370541016611b823b0e3a4db419992e680771bec210801f010209a437c86f70e961b0c3708059261e0cacb4594fd064e16ac01d80630106017c924927b117e485a041d325268e452c9a292c3061e4cfc15e93490e2a0cdc117405f80be463c9b49627061e) (ReplayFast.packedGroup 6 0x1aa41cd863518ca50dc023886d0db65604b0980650a9220d402e80b080cb005431a8c65286e011c354839b2b021b6cb098015000a21b4437806500f704d41e6406590da20d402ec2ef2851015e7b28f7106523d82029c4bd04b50146484801480631a5c00a4023a7d20d648db401581b20e74ac180e1004208540fc840711d20e74ac182fb022a04ea009c023004204d40f880070046008409a8013004e147c1ae92b7121a13dc171801507aa072416e82d7016e00c402b824b0faa0dec028805d00ca095c27f826b06b607b450c8859056e1604123828700a60a5c0c192e480cb03942c0919b0d52463a02ec2e31a92167c6674057816e0b7428f835d05c605bc02b805d0296089c67f80e706ce0eda02ec85d226244bc89486a9059e0d9c893405782de001416b82dd0a3e011c171825704ce5864b5a809704d601bc0728581050e015c34f86a910ba18642ca858b09da01f4073814b00ca03cc9724057a53a0b2c978403185c6008c00984f70075009e0118021026a07c416b80270046008409a84f705c6004c01d803104ce03942c0805725e2060c9bf40578062099c0118021026a009c16b82e309ee001c0728581050e1aa402892e500ab060c9b4403180260b8c01184f70076009c0038021026a199c95b890d002a0724018800505ba1a2c023951900aa1abc32584130ac234dc11880ed2251015634586010d523e1402a873901dd0156898818322c900c601380070046008409a866705c60054b02841300a2449c0c1915a804f008c0038021026a4adc48680470cce0b8c00a8013039213fc16e82d703e200c4013805186ce0dac695403185ba1a2c2d582e30d5e1ab42099519084e15842e8810b1a6e033c118825b08ae467c1328259029a44ec8a680012339009e95b84ff121a1a2c023866709ee00540e486010b8656041c08027075a191c7b484272c51009e2e585c307aa07242e380a12a32382427580e50b0200da003c2dd0046008409a81f10046001c0098027004204d495b890d0cce13dc00a83d503920fec17182d70faa0dec12580310c1a1a7c06f84e905da0b0c42c88310d9a0c8c9108310806303942c08287020a05b48cd819d22c1001e0118021026a07c416b8027004205bc011813509ee0b8c00380e50b020a1c1338184800f009c01080130a3e008c09a81550046009c27b885d004205bc009851f05c60054018800700770b1c6a24007a262095c13184b5095612c424f92c5257a231496b92e9000e4b7a018c023004e13dc05b82d7004205bc48682e3002a1aa4018808d2ade03942c0875d243100c689380f301c6440a013c023004204d495b890d008e199c27b801309661a2c08c86072a321abcab98413004e0374a6082e305ae0394061402785c60b5c0f880e50f1e068c2c090da8043008c95b890d008e199c27b82e300260f540e48117073638d418980091946182408e840f08261a2ca8c802702321a4404f8031012a0082018d5730012011c024864503420f3a013c68b081e1824213800d0c8a027c374802680470b8c634817f05ba302401183670075008e01880090626004c1ea860b012a01ec060802280770b7460480310626032c05b82a705c6005400983d5007603043c782010ab249e48c68f4b0342076201dcc0905ba31a4171801500260f5401d80512946076c90f80b9023a009c044809880a31e3c100855925c500ee05b82e318120024009801f05ba032c049810f18d200540f2803b01fa02a4a5180870f1e08042ac821926ce095c199934280770b7401880b705c6004c189817f021e07e44878911288a5294a24886b00aa01740ab83c704e619d41028835015e07ea00ac01500760024604403b802a00ec16e8031181100ee01d801500a20c4c301813680a3004c41a8015040a027401d82e3016e0b7404981f911be035407d81f124fa0144057855880a3182c05f403b802a0e7401d801500fe004c01080b1287e02fa01dc01500fe004c01d83f105c6008e02882dd038a07e4100878f0826008c06588a724f101461ed855480770054634803b287e014490f872d002a004c02b80be80770144a1f80bb002a004c01d80bf835605c41ef81fe817700546344051a43e047437485b8802b005409a839b08260142024c8352a320724704878f0aa6027c0244051802a04d403f80090cce328c1cd86a900421a8446e890d256e011c08b83131c6a13dc00983d5039206f437180c1013e1e3c41a80472a3201fc2a9840f0093191432583b3005602ec2ed849908a6123c3848050802b199c95b8177010a0054024868b0c0e1abc209803b0e5a015a05dc7ab06da014442d880f017d012600a808502ee243495b80470cce13dc03f81c901760124074860d0826103410386b101e25544071813f05760c52078c41305c621740c982cf04d20b5c3e081c7033e0f72074c4130d65012604280bb002a01fc16b81770a9203a405e816f121a13dc95b950d01e201240c240f789ae193c45a876681e3011c30680ef870204fa074c0f1121902ee00a817702de021448692b7008e00ec30680ef017604fc074854901e30b74ae540ef802a05dc0b7803b0d3a03a205dd2b70246021400a817702de00ec30682e309ee01fc1ea80ef0ad602ec3549485082a0fb41fe819e81df4adc00a817702de00ec48680470cce0f540e480e90d52)))) (q (q (ReplayFast.packedGroup 6 0xc3c1ac938d2a3603d48f7417b899e13c400187530dda088c14587c31b5905c6391826b233e4f4407f96e9274e546c07a91fe823b09a40c840ff8e4603fc08e93d1069209ac8cf411d81fe1c8c198835f022f09ac8c240ff8e464fcc9e2835904d6464a06bc7fd0ffe022a042c43506920d8c9c1400d8002111c05d80c300760484042800d116615843cc815302220014012406d916601a6034823e801b09ac0b68001001a111c0bd402581861b8c2e9815c801b05b402d803b018602ec02296170d86051c036800d0002111c0bb84070296520c3d587a7004a068416b808981c6067c3e0920f24a248b407f928e8003030c05d808f0112025400082bf01ae00ec08e808502da045c049961729061b0c98782d701c6067c091c7c124d9035e0008095011e02ec220843f075e035a08bc0d501c215842a984e50245019e04a80bb0186045c17182dd0f1e0164033400184d600040b8809506e205ee05d82d70f82038c1e24171804204aa000c26304ae099c04a8089018602ec2d5859902e205b408b82e301960b5c07187c122924c3c0cf8dab24a24a6491e929b000248b20b8c0950176030c2b0814f03420a8a0b6c12b06e105ae05d813905c6056a0b4c5291df9026e0b5809b02d105ae0b58331048a4e120b5d393064a4ef20b4c151069605cc9c0415d80760734a3b415b8186020c01f87dc827b15840a7401b80360e2404d8361274904deaee864a80af020c01f8744803f02ec04580fd00ae00ec00f87ef0f1e04fc048c2dd06e1007e07e80d50122056c05d80b302d602ec09c80c3012206842ee813d0e5e03f401d805705c601d400f87ab1da2216a048c0bb02d205740dc816101fa00ec0458057026e05b40b582e300ea1e3c3be82d30a2205c4048869101c60a7c3d14171a61e05620b7c2dd0f1d05b63f7877d012a020a0b5c13f06e105a605d81bf02bb02ec09f808b08260dc20adc04f123905660cf815782ae05649f7834b2781056604d833d2799055ea0a93d706624fe20a8c15127224e0c19e939e82a305449dd832927d5054619083612791035e0a985610342054200ac0d7002905561cd801482a75a9400a4151871600520a7c3450029052e12a80148293054c00a4119823200520a1c2d9002904fe10d8014827b097400a413b849a005209cc27f002904de12f8014826b533c00a412f83a6005203ac075002904ae09c8014824b13dc00a4123871a0052090c583002904762b88014822f1b6400a4115865e0052089c23d002904460bd8014821f071c00a410d85820052085c4250029041e2838014820738d400a40fd99460052079cc8d002903c66f7801481df327400a40ed8c920052074d6070029039e486801481c346b400a40dfa8a2005206ed1ed002903668ea801481ab25c400a40cfab26005205ac0b50029032e310801481871a2c00a40c18d3e005205fc601002902f630780148177182400a40b98cc20052057c613002902a63468014813f237400a409991b60052049c8d5002902362a4801481171acc00a40878d620052042c6af002901fe354801480fb1a9c00a407b8d4a0052039c6a300290196350801480bb199c00a40578cca005201dc663002900761a1801480333ce44208e66800f005431e863500321abc32383b90c86109c00e8007002a21b431e863500321abc43783b90c8e190c21380bd11c100aeae0851a804f067c3e3401d802a18f41dc86470c8618d400c86af084e02f41c680150c7a18d4357886d10de238416e82d710de03940649439033e3e8a00cc05705c621b44378027003200ac002801d2b2e07c401d4057804e0064015886f003a0014436957f0799007600a8057004e0064015886d0c1e20d402e801d0366022c7be401d802a21b43078835000a00747be8f5d08121c5a00ec01510da183c41a800510de06bc00e969f2dd633a202ec0150d520eb42b74057802a009c00c802b0d520eb402b805d0ade0a3202ec01500ae009c00c802b0a9a0b8c16f801510da001443782db0c1e20d406487f901163e9202bc015004e0064015800510da21bc02b80b10a9a565a02bc02700320214015c01510da184c258860d0a9220d4058813d005606347fa81fd058a0ad2015c86d106a3df47a681110569006600a86a9075a006424b80bd095e128c43d82f910da21bc0be805d0845006600a802700560ecc00c807300ca153402b820d01620b8cabf4065802a1aa41d6806480e7005435483ad0ffe019643d828c80af009c02b82e106e1015e00a854d04520014013886d10de032417182db0ff23d0c7ce96ed1f21006600c965d04ce088200cc02700560ecc00c826704420c8c0d7859728e1009e02b82f900e6005402b8e35004e0192039c0150d52108c0028497095e128c02ed0a321ae23cc8454027ab0a005402b8e350ea2009c436886f017a001c0be4027804e186202bc0150c6a50dc354839b00ba0494300860d00e60014032805702da0d3400980150736001403280851eca08240f8887e80cb0054436886f00f5015e00a805d0c1a001431a86a907363194436886f03e200ec2a680572c3221b443782df0075015e00a805d0c1a0214002860100e618d4632886d10de3d440a482090076015cab982d105c2038c39f8f4880af005431a943700ba183430080851ea2060c7ae8595299209a402b405d802a) (q (ReplayFast.packedGroup 6 0x2ec04a81bd02c206fc08c80610186007c06480472a32040c056401f8276014404a8119003d009602c8304803f039c02c82d701c60c12006c051023200e409d813f003e0b74064805911e9000601080250276003400084470176030c05c80050ac203140a981a10f1100360128001088e0144006806700a2003404a805a804b0e1c01240378dca0ad40f582c4804b009401b803b00c604d201bc03700a202ec012800500d606fc0a48053252a018cb504037804a014405d80ef02060be40de81670276176403488b32cd20ff47a380e3008500960368025017606f40b381bf0276030c028804d00ba049407383d5006e05540688129081e0122026c1050282013c02680530ba201ba036c025017606f40b381bf0276014405c812d029601b2037c0c304de0b5c22d406d80da0382012c0bb037a05940df810500c2030c2dc811900de04c4012406f8282013c02680532b8e09ba031c093017606f40b281bf00c2014408f806f05ae018a037c0bb037a040c04988b302ce04ec028806880d7154c1f94063818604640ae80e501c6067c3e085d1250e0f0488940618c6a001c07e40558f824a6a014c6ef0052090c63d40458f824a3a017c52503d634ec1f78d4c801701440cf4005898e01844598005001600bc05e8133008a0e140dc806b057e015403284e52a12098c7f74055817a018c022800b00a2003498280550172037407482d701ca0562031c02f001602f4ab5814509e204e2012c02503dd0186081806107060dc2030c0bd0266040ca3383712cd20e9c13182b080ab02f41c2826b28cd00be0818371008a04cc05e8385037201ac017813d07f205d2022c0bd02660e140df400b80a2154c02880b9017a037c005956b0266037409c8383105e053c0229466808703943e0819f22264944943929b092648f2003c3a5000d00b602191f72201003e007802c80a30b8c0b6404381f203d48c940418132022a01cc0390a7e05a201ccee30a663b4a01bc13f001100ce12b82750fa900be05c812706e500a63cd879f1905006e1b583671df9003e007918506964692007c35906364f6a005c00f00365b9c005800f003652b43fb805f239201fc01986f5291a4dec04183bf050a1df443a8883046a2014019826504d2018c040802f06061bc418f400b8fee002c04c816e8017006c00580bb0071002e01480b10fee003c00d807f00be0104815804d008e020410896e700661bd4a46800b26f6020c1df8037050a0144385877d01e2220c11a82d10de220140178043126e15dc3cb87a12a7232f2020c7f7003601ec5ea8dc50e521e3a014c26b001e006cb7380410e7602c43fb801b00fe099c02f805507d2063c0144055a56a063c9b2400f8fee003a01cc00906e100be193953b0101003e00d800f016202ec004837101321e3c00d800f016202ec0048090801f017c00d807f001e002c9bd808305a21df40788099032a07a4972826d00a9003e0bb801b018200bc03d807f11660014007803900c20a7c028406185ba2f5201cc78f2c320264a4a8bd4801f00cca9a8e5f239205e42c4800f026d00be00d80c100f622cc00280392a3e5324366877d002e133404c8887005e0dc40e4858b286d00e64598005003601ec05f80bb016200e400b806f2bba10bc0e4927502f100e600d80bb018201ec4598005298e1b343be872b039602641a88bd4805f026400d816d0c31006e01c801b013e02643be8083005e018498780b280c3006c04f8552805f006c04f80990efa020c042401b80721fdc02f801b0dea523404185530e4a1df409c806102b617141e48371059a371200dc7f7005e040404b808f00be00e404d80b300de452400d409b8fee154a017c0970fee154c01740978fee021601c85530109023e3fb80390aa6021400f827c80731cec04780390826154c04b402da33e506401693d0812f1cec01c8e5f0172037409c840280731fd43f78038811f40ac39d8190808707f41048c7880730a24059802f1cbd00a695683292555006e04b801b0052010c020808f010202c404d93f325664e44402857b0071026e118871f02e64e6c17f92aa804f009c041408581360542030c43500c210d4042916b064245ea017c0d50d6e09f2013c00302560dc4001c00301ae1c84391826904d6099416e82d7004e04440b5813b029a091c0898553033e00ba013c00304d609a40de82d705ba099406b872101b203ac07f8027013203b4079808b09ea54743e340ff81d6041c123802e81d7017c2a98434805f10141fb86eb099e038c01786d301d5009e013948a81b30b5c391811301ae067a013d4671b55000e39181130006035c39086c304d209ac16e82d7037e544426e804f020e432c12381110626147c0138115285e067c20c85ad0245009e391872105ae09ac06b951b004d02ae0f58580804f044c07180268047067c8cd85ad2301000e0be81710e46000c13583b52309000e0be8723022e03fc011817d04d6019408e84e5116600143918f7f0156546c39191010e4e454c39091b100ca04742788003099e447c06c81d102f609948a0417b843e1bb4111828b126e24ec63b87b913f609ec3a6834722720a0208ec61b04ee0472011c0ff01ae154c07f817d02e21c84391817f00460604a8d817b04d64402011c72304d6008a0c0c26b236105fe132826b228105f60b880ff0e46) (ReplayFast.packedGroup 5 0x7c936400f81ca0222005c26b0005001e0018051029600ec04a8552800b007c0ab4003870e000c0008007037a1fa402981bf00a20a242a9804f000a00ec0a584f1045a05dc16b826f01ca0d4c007800b0046038c3e0926d006a4a1a002c707028e0014acd40078002002400180190512014c046801108261044032807d0efe06fc0de804f020a005c0a084372b36000c00c80530022104c0df8001001206f4082804f05120234208806500fa1dfc00b81410b1e02640038051004a058c2a181cd0b365a0c05094cb014a0c141528058804b05d403b826e802f00040029295088a0c8c06686c505e2133400b81748023050c0018019051202340298001001200441be83970b7e06fc0de80c90742013c0af8543013a029a008c0030032014c000802510ba217c0a58011019d0096001801905120234000800900a2044c16e82d7019250e40cf80e501c6012a00cc3870032000475781bf037a041403c951502ea00761fd8357073e16fa00cc0011d5e00240018413037e06f408280792a2a006404680b3061605d421981a7028100660008413037a01e4a8a82fd037e041420780931d5e00640ba8051000605dc1ab809d060e067c3e08045247a444c0cb9260803302640288001082606f401c951505fa103c04988b31d5e0024247806906ae0274183800b001b1f0493d40038002000c1be8009037e0fec00680190af203cc0288301004e0b7416b801d0f1e009200ec08d00620c2c0a04003801a0064089800100a2002401380030242043420981bf037a04140ba807105ba0b5cb2c810f0051000e006800100120064089873700a20e1c16e82d7037a032401580990f1e0074001402780a2009a015c0010032002416e82d701920e1c0de808b000200240898051003b5434a8e802880330074079801900a200fc04682d705ba01443c780010012009606480e300490076000805110ba0b5c09740198e460004028808b00ea010401f885d0586598442c845d09720fec36a82f5037e06f4a2f82dd0012013c08286171876033c208826505ae070419180e324420eac0a0803d060900363928001070e12a40de40038b8a044c459802d059e0064228852501a603ec10c400180a202ec000800d02b6015c04185d100050036000813b0176003405c800501aa158424c84a500560074404810a801b0e1c00640298f8e007e0558028801b014408c813b02de0b740008051023202ec04a81bf007206f409d800d0c6219042b3813502961d1c4598043003e23ec18281a305ae08e439b80e50ec609c405b80db06820ffa00fc0bb0296014400f86e28087014402380c7003f13540f0400d801a))) (q (ReplayFast.packedGroup 3 0x7ca04400d8016001c1c38003001a01fc00e824f001d003601082d700a2001407280e3003e0032007c00300160e1c00385bf0c2a069416b840700a205dc007400b800e002401082d7000602f4000805114320b0ca55800501c6007c005807f082e00dc94c80f72861002e071800c800f0084000802f013a000416b8051000d002601082d70002014407980e3016a00bc003c85d01ca067c02a400580a2000c057801a8007001c03a800100060024028826b012a0b5c98280e50009001e00180950002000c0059305000e002404e82d700a200643e080110696005a00cc0e50f82067c943401781ca007c947401181ca) (q (ReplayFast.packedGroup 2 0xb5c00180af017a0004028800510de02a404980cb022603bc00a8835006e0e8c1e9800700e6002c08d812f2b0e192c4a69639006604240da400b8f1e016406494392409001e043803b00be1e3c02c9402800b002c0038009070e008416b8003015e02f4028800d0106028c18087271b5600dc00e807f000a) (ReplayFast.packedGroup 0 0xc009800300022fb2001cc3702da000600483870042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39422 : (runProg 6 (evenMask 217) (s39422,get4 s39422 0) p39422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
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
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [12] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [12] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h79 h80 h84 h88 h103 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39422 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u88 Z2886 88),Z6252,(R u1 Z3 1)⟩,⟨(R u16 Z790 16),Z3826,Z7022,(R u16 Z790 16)⟩,⟨(R u93 Z1590 93),Z4962,Z7808,(R u93 Z1590 93)⟩,⟨Z2269,Z5607,Z2269,Z2269⟩⟩,⟨⟨(R u8 Z146 8),Z3183,Z6556,(R u8 Z146 8)⟩,⟨(R u93 Z1088 93),Z4148,Z7151,(R u93 Z1088 93)⟩,⟨Z1834,(R (R Z5112 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u45 Z2394 45),(R Z5728 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u1 Z408 1),Z3339,Z6729,(R u1 Z408 1)⟩,⟨Z1321,Z4368,Z7525,Z1321⟩,⟨Z1973,(R Z5258 u79 79),Z1973,Z1973⟩,⟨(R u113 Z2555 113),(R Z5834 u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 Z570 16),Z3615,Z6852,(R u16 Z570 16)⟩,⟨(R u84 Z1450 84),(R Z4627 u103 103),Z7733,(R u84 Z1450 84)⟩,⟨Z2159,Z5476,Z2159,Z2159⟩,⟨Z2775,Z6024,Z2775,Z2775⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z2968 u60 60),Z6366,(R u65 Z29 65)⟩,⟨(R Z905 u20 20),Z3868,Z7084,(R Z905 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4998,Z7826,(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2299 45),(R (R Z5640 u60 60) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3237,Z6598,(R u65 Z227 65)⟩,⟨Z1138,(R (R Z4179 u60 60) u124 124),Z7171,Z1138⟩,⟨Z1854,(R (R Z5154 u60 60) u124 124),Z1854,Z1854⟩,⟨Z2469,Z5749,Z2469,Z2469⟩⟩,⟨⟨Z489,Z3427,Z6766,Z489⟩,⟨Z1354,(R (R Z4458 u60 60) u124 124),Z7578,Z1354⟩,⟨Z2030,(R Z5281 u79 79),Z2030,Z2030⟩,⟨(R u113 Z2602 113),Z5859,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z593,Z3671,Z6868,Z593⟩,⟨(R u93 Z1486 93),Z4679,Z7749,(R u93 Z1486 93)⟩,⟨Z2184,Z5508,Z2184,Z2184⟩,⟨Z2802,Z6084,Z2802,Z2802⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3018,Z6412,(R u65 Z63 65)⟩,⟨(R u84 Z967 84),Z4052,Z7105,(R u84 Z967 84)⟩,⟨Z1761,(R (R (R Z5033 u60 60) u103 103) u124 124),Z1761,Z1761⟩,⟨(R u109 Z2322 109),Z5675,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z293,Z3278,Z6640,Z293⟩,⟨(R u88 Z1180 88),(R Z4215 u79 79),Z7323,(R u88 Z1180 88)⟩,⟨Z1870,(R (R Z5191 u60 60) u124 124),Z1870,Z1870⟩,⟨(R u49 Z2505 49),(R (R Z5780 u60 60) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z510,Z3496,Z6804,Z510⟩,⟨Z1389,Z4534,Z7606,Z1389⟩,⟨Z2047,(R Z5305 u79 79),Z2047,Z2047⟩,⟨(R (R Z2653 u20 20) u60 60),Z5954,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z618,Z3718,Z6896,Z618⟩,⟨(R u29 Z1502 29),Z4719,Z7772,(R u29 Z1502 29)⟩,⟨Z2218,Z5541,Z2218,Z2218⟩,⟨Z2841,Z6144,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3050 u124 124),Z6514,(R u1 Z101 1)⟩,⟨(R u88 (R u84 Z1026 84) 88),Z4096,Z7133,(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1818,Z5056,Z1818,Z1818⟩,⟨(R u109 Z2356 109),(R (R Z5702 u60 60) u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z3312 u124 124),Z6681,(R (R Z349 u72 72) u103 103)⟩,⟨(R u88 Z1242 88),(R Z4246 u79 79),Z7370,(R u88 Z1242 88)⟩,⟨Z1948,(R (R (R Z5232 u60 60) u79 79) u124 124),Z1948,Z1948⟩,⟨Z2522,Z5809,Z2522,Z2522⟩⟩,⟨⟨Z542,Z3542,Z6835,Z542⟩,⟨Z1413,Z4583,Z7704,Z1413⟩,⟨(R u109 Z2110 109),Z5449,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2726 113),Z5992,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z722,Z3758,Z6992,Z722⟩,⟨(R u93 Z1535 93),(R (R Z4918 u60 60) u124 124),Z7789,(R u93 Z1535 93)⟩,⟨Z2239,(R (R Z5578 u60 60) u124 124),Z2239,Z2239⟩,⟨Z2869,Z6184,Z2869,Z2869⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u113 Z2921 113),Z6268,(R u1 Z11 1)⟩,⟨(R u16 (R u8 Z794 8) 16),Z3831,Z7030,(R u16 (R u8 Z794 8) 16)⟩,⟨(R u16 Z1625 16),Z4968,Z7812,(R u16 Z1625 16)⟩,⟨Z2275,Z5613,Z2275,Z2275⟩⟩,⟨⟨(R u84 Z175 84),Z3202,Z6566,(R u84 Z175 84)⟩,⟨Z1102,Z4156,Z7155,Z1102⟩,⟨Z1838,Z5123,Z1838,Z1838⟩,⟨(R u45 Z2398 45),Z5733,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u65 Z441 65),Z3355,Z6737,(R u65 Z441 65)⟩,⟨Z1329,(R Z4392 u103 103),Z7533,Z1329⟩,⟨Z1983,(R Z5263 u79 79),Z1983,Z1983⟩,⟨Z2574,Z5839,Z2574,Z2574⟩⟩,⟨⟨Z574,Z3633,Z6856,Z574⟩,⟨(R Z1462 u124 124),(R (R (R Z4639 u60 60) u103 103) u124 124),Z7737,(R Z1462 u124 124)⟩,⟨Z2164,(R Z5483 u103 103),Z2164,Z2164⟩,⟨Z2781,Z6032,Z2781,Z2781⟩⟩⟩,⟨⟨⟨Z35,Z2979,Z6371,Z35⟩,⟨(R u84 Z920 84),Z3876,Z7088,(R u84 Z920 84)⟩,⟨Z1712,Z5008,Z7844,Z1712⟩,⟨(R u45 Z2305 45),Z5646,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z247,Z3246,Z6606,Z247⟩,⟨Z1161,Z4184,Z7248,Z1161⟩,⟨Z1858,Z5163,Z1858,Z1858⟩,⟨Z2478,(R (R Z5758 u60 60) u124 124),Z2478,Z2478⟩⟩,⟨⟨Z496,Z3455,Z6772,Z496⟩,⟨Z1358,Z4474,Z7589,Z1358⟩,⟨(R u8 Z2034 8),(R (R Z5287 u79 79) u103 103),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u113 Z2612 113),Z5864,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z600,Z3677,Z6874,Z600⟩,⟨(R u93 Z1490 93),Z4687,Z7753,(R u93 Z1490 93)⟩,⟨Z2188,Z5526,Z2188,Z2188⟩,⟨Z2815,Z6100,Z2815,Z2815⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3023 u60 60),Z6428,(R u65 Z67 65)⟩,⟨(R u84 Z972 84),Z4066,Z7120,(R u84 Z972 84)⟩,⟨Z1770,(R (R Z5039 u60 60) u124 124),Z1770,Z1770⟩,⟨(R u109 Z2326 109),(R Z5683 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z297 u72 72),(R Z3287 u60 60),Z6652,(R Z297 u72 72)⟩,⟨(R u88 Z1184 88),(R (R Z4223 u79 79) u103 103),Z7346,(R u88 Z1184 88)⟩,⟨(R u109 Z1906 109),(R (R Z5214 u79 79) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2509 113),(R (R Z5786 u60 60) u124 124),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z519,Z3503,Z6809,Z519⟩,⟨Z1394,(R (R Z4543 u60 60) u124 124),Z7610,Z1394⟩,⟨Z2067,(R Z5309 u79 79),Z2067,Z2067⟩,⟨(R u84 Z2667 84),Z5960,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3724,Z6951,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1507 29),(R (R Z4724 u60 60) u124 124),Z7776,(R u29 Z1507 29)⟩,⟨Z2223,(R (R Z5556 u60 60) u124 124),Z2223,Z2223⟩,⟨Z2846,Z6153,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u45 (R u29 Z3121 29) 45),Z6528,(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R (R Z4110 u60 60) u124 124),Z7138,(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1822,(R Z5068 u79 79),Z1822,Z1822⟩,⟨(R u109 Z2360 109),(R (R Z5706 u60 60) u124 124),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u8 Z354 8),(R Z3316 u124 124),Z6688,(R u8 Z354 8)⟩,⟨(R u29 Z1255 29),(R Z4251 u79 79),Z7376,(R u29 Z1255 29)⟩,⟨Z1956,(R Z5236 u79 79),Z1956,Z1956⟩,⟨(R u49 Z2526 49),(R (R Z5815 u60 60) u124 124),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z558,Z3566,Z6840,Z558⟩,⟨Z1425,(R Z4592 u103 103),Z7708,Z1425⟩,⟨(R u109 Z2122 109),Z5455,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2743,Z6000,Z2743,Z2743⟩⟩,⟨⟨(R u16 Z778 16),Z3765,Z7002,(R u16 Z778 16)⟩,⟨(R u29 Z1555 29),(R Z4923 u79 79),Z7796,(R u29 Z1555 29)⟩,⟨Z2243,(R (R Z5584 u60 60) u124 124),Z2243,Z2243⟩,⟨(R u88 Z2873 88),Z6204,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u113 Z2934 113),Z6280,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z3847,Z7054,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u88 Z1647 88),(R (R Z4976 u60 60) u124 124),Z7817,(R u88 Z1647 88)⟩,⟨Z2283,Z5623,Z2283,Z2283⟩⟩,⟨⟨Z182,Z3209,Z6576,Z182⟩,⟨(R Z1119 u24 24),Z4164,Z7163,(R Z1119 u24 24)⟩,⟨Z1846,(R (R Z5135 u60 60) u124 124),Z1846,Z1846⟩,⟨(R (R Z2433 u79 79) u103 103),Z5737,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩⟩,⟨⟨Z471,Z3393,Z6743,Z471⟩,⟨Z1341,(R (R Z4411 u60 60) u124 124),Z7541,Z1341⟩,⟨Z1994,(R Z5267 u79 79),Z1994,Z1994⟩,⟨(R u49 Z2578 49),(R (R Z5847 u60 60) u124 124),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 Z578 16),Z3642,Z6860,(R u16 Z578 16)⟩,⟨(R u29 Z1472 29),(R Z4647 u103 103),Z7741,(R u29 Z1472 29)⟩,⟨Z2175,(R (R Z5496 u60 60) u124 124),Z2175,Z2175⟩,⟨Z2785,Z6064,Z2785,Z2785⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z2993 u124 124),Z6382,(R u1 Z39 1)⟩,⟨Z934,Z3880,Z7093,Z934⟩,⟨Z1737,Z5017,Z7850,Z1737⟩,⟨(R u109 Z2314 109),(R (R Z5651 u60 60) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u8 Z262 8),Z3263,Z6616,(R u8 Z262 8)⟩,⟨(R Z1170 u24 24),(R Z4194 u79 79),Z7259,(R Z1170 u24 24)⟩,⟨Z1862,(R (R Z5175 u60 60) u124 124),Z1862,Z1862⟩,⟨(R Z2485 u80 80),(R Z5764 u103 103),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z500,Z3464,Z6778,Z500⟩,⟨Z1365,Z4511,Z7595,Z1365⟩,⟨(R u8 Z2039 8),(R (R Z5291 u79 79) u103 103),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u113 Z2616 113),Z5868,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z607,Z3684,Z6879,Z607⟩,⟨(R u93 Z1494 93),(R (R Z4699 u60 60) u124 124),Z7761,(R u93 Z1494 93)⟩,⟨Z2199,Z5531,Z2199,Z2199⟩,⟨Z2831,Z6130,Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3041,Z6440,(R u65 Z71 65)⟩,⟨(R u84 Z1017 84),Z4079,Z7124,(R u84 Z1017 84)⟩,⟨Z1789,(R (R Z5048 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u45 Z2331 45),Z5688,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u8 Z302 8),Z3298,Z6664,(R u8 Z302 8)⟩,⟨(R u88 (R u84 Z1228 84) 88),(R Z4234 u79 79),Z7355,(R u88 (R u84 Z1228 84) 88)⟩,⟨Z1930,(R (R (R Z5219 u60 60) u79 79) u124 124),Z1930,Z1930⟩,⟨(R u113 Z2513 113),(R Z5792 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z530,Z3528,Z6815,Z530⟩,⟨Z1404,Z4552,Z7688,Z1404⟩,⟨(R (R Z2078 u72 72) u103 103),Z5426,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2681,Z5968,Z2681,Z2681⟩⟩,⟨⟨(R u16 Z682 16),Z3732,Z6963,(R u16 Z682 16)⟩,⟨(R u93 Z1527 93),Z4731,Z7780,(R u93 Z1527 93)⟩,⟨Z2230,(R (R (R Z5563 u60 60) u103 103) u124 124),Z2230,Z2230⟩,⟨Z2854,Z6160,Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u109 (R u93 Z3150 93) 109),Z6538,(R u65 Z125 65)⟩,⟨Z1042,Z4119,Z7143,Z1042⟩,⟨Z1826,Z5093,Z1826,Z1826⟩,⟨(R u109 Z2364 109),(R Z5717 u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u8 Z360 8),Z3320,Z6704,(R u8 Z360 8)⟩,⟨(R u93 Z1287 93),Z4336,Z7394,(R u93 Z1287 93)⟩,⟨Z1962,(R Z5246 u79 79),Z1962,Z1962⟩,⟨(R u49 Z2531 49),(R (R (R Z5825 u60 60) u103 103) u124 124),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z562,Z3586,Z6844,Z562⟩,⟨(R (R Z1438 u20 20) u60 60),Z4608,Z7714,(R (R Z1438 u20 20) u60 60)⟩,⟨Z2145,(R (R Z5461 u60 60) u124 124),Z2145,Z2145⟩,⟨Z2754,Z6008,Z2754,Z2754⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z3793,Z7009,(R u16 (R u8 Z782 8) 16)⟩,⟨(R u29 Z1565 29),(R (R Z4929 u79 79) u103 103),Z7800,(R u29 Z1565 29)⟩,⟨Z2251,Z5592,Z2251,Z2251⟩,⟨Z2878,Z6216,Z2878,Z2878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2952,Z6352,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3855,Z7064,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4981,Z7821,(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2292 u124 124),Z5633,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z194,Z3232,Z6584,Z194⟩,⟨(R u88 Z1133 88),Z4174,Z7167,(R u88 Z1133 88)⟩,⟨Z1850,Z5148,Z1850,Z1850⟩,⟨(R u16 Z2454 16),Z5745,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨Z481,Z3413,Z6747,Z481⟩,⟨Z1349,(R Z4440 u103 103),Z7545,Z1349⟩,⟨Z2000,(R Z5275 u79 79),Z2000,Z2000⟩,⟨(R u49 Z2588 49),(R (R Z5851 u60 60) u124 124),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 Z582 16),Z3651,Z6864,(R u16 Z582 16)⟩,⟨(R u29 Z1481 29),(R (R Z4662 u60 60) u124 124),Z7745,(R u29 Z1481 29)⟩,⟨Z2179,(R (R Z5503 u60 60) u124 124),Z2179,Z2179⟩,⟨Z2792,Z6074,Z2792,Z2792⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2997,Z6396,(R u1 Z43 1)⟩,⟨(R Z958 u20 20),Z3885,Z7100,(R Z958 u20 20)⟩,⟨Z1755,(R (R Z5026 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u109 Z2318 109),Z5668,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z282,Z3268,Z6630,Z282⟩,⟨(R u88 Z1175 88),(R Z4207 u79 79),Z7291,(R u88 Z1175 88)⟩,⟨Z1866,(R (R Z5187 u60 60) u124 124),Z1866,Z1866⟩,⟨(R u49 Z2492 49),Z5770,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z506,Z3489,Z6798,Z506⟩,⟨Z1375,(R Z4523 u103 103),Z7599,Z1375⟩,⟨(R u8 Z2043 8),(R Z5299 u79 79),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R Z2649 u60 60),(R (R Z5872 u60 60) u124 124),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z614 u80 80),Z3708,Z6887,(R Z614 u80 80)⟩,⟨(R u93 Z1498 93),(R (R Z4711 u60 60) u124 124),Z7768,(R u93 Z1498 93)⟩,⟨Z2211,Z5537,Z2211,Z2211⟩,⟨(R Z2837 u103 103),Z6138,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3046 u124 124),Z6500,(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1022 84) 88),Z4088,Z7129,(R u88 (R u84 Z1022 84) 88)⟩,⟨(R Z1813 u103 103),Z5052,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u45 Z2336 45),Z5697,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u8 Z310 8),Z3305,Z6674,(R u8 Z310 8)⟩,⟨(R u88 (R u84 Z1234 84) 88),(R Z4240 u79 79),Z7362,(R u88 (R u84 Z1234 84) 88)⟩,⟨Z1943,(R (R Z5227 u79 79) u103 103),Z1943,Z1943⟩,⟨(R u113 Z2517 113),Z5803,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z535,Z3534,Z6830,Z535⟩,⟨Z1409,(R Z4560 u103 103),Z7696,Z1409⟩,⟨(R Z2082 u72 72),Z5439,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u113 Z2713 113),Z5980,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z718 u80 80),Z3738,Z6984,(R Z718 u80 80)⟩,⟨(R u93 Z1531 93),Z4907,Z7784,(R u93 Z1531 93)⟩,⟨Z2235,Z5573,Z2235,Z2235⟩,⟨(R Z2865 u24 24),Z6168,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3179,Z6546,(R u65 Z129 65)⟩,⟨(R u29 Z1057 29),Z4131,Z7147,(R u29 Z1057 29)⟩,⟨Z1830,Z5104,Z1830,Z1830⟩,⟨(R u45 Z2384 45),Z5723,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3328,Z6720,(R u16 (R u8 Z368 8) 16)⟩,⟨Z1307,(R (R Z4359 u60 60) u124 124),Z7514,Z1307⟩,⟨Z1968,(R Z5254 u79 79),Z1968,Z1968⟩,⟨(R u113 Z2551 113),(R Z5830 u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u16 Z566 16),Z3595,Z6848,(R u16 Z566 16)⟩,⟨Z1442,Z4616,Z7723,Z1442⟩,⟨Z2154,(R (R Z5470 u60 60) u124 124),Z2154,Z2154⟩,⟨Z2768,Z6016,Z2768,Z2768⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z3800,Z7016,(R u16 (R u8 Z786 8) 16)⟩,⟨(R u29 Z1569 29),(R Z4935 u79 79),Z7804,(R u29 Z1569 29)⟩,⟨(R Z2265 u60 60),Z5596,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u88 Z2882 88),Z6230,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2893,Z6256,(R u1 Z5 1)⟩,⟨(R u16 (R u8 Z791 8) 16),Z3827,Z7024,(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1592 93),(R (R Z4963 u60 60) u124 124),Z7809,(R u93 Z1592 93)⟩,⟨Z2270,Z5610,Z2270,Z2270⟩⟩,⟨⟨(R u8 Z154 8),Z3195,Z6560,(R u8 Z154 8)⟩,⟨Z1091,Z4151,Z7152,Z1091⟩,⟨Z1835,Z5114,Z1835,Z1835⟩,⟨(R u45 Z2395 45),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z429,Z3341,Z6732,Z429⟩,⟨Z1322,Z4375,Z7530,Z1322⟩,⟨Z1974,(R Z5259 u79 79),Z1974,Z1974⟩,⟨(R u113 Z2556 113),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u16 Z571 16),Z3619,Z6853,(R u16 Z571 16)⟩,⟨Z1451,(R Z4635 u103 103),Z7734,Z1451⟩,⟨Z2160,(R (R Z5478 u60 60) u124 124),Z2160,Z2160⟩,⟨Z2776,Z6026,Z2776,Z2776⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z2969 u60 60),Z6368,(R u65 Z30 65)⟩,⟨(R Z906 u20 20),Z3873,Z7085,(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4999 u60 60) u124 124),Z7835,(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2301 45),Z5643,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3242,Z6600,(R u65 Z233 65)⟩,⟨Z1140,(R (R Z4180 u60 60) u124 124),Z7172,Z1140⟩,⟨Z1855,Z5155,Z1855,Z1855⟩,⟨Z2472,(R (R Z5750 u60 60) u124 124),Z2472,Z2472⟩⟩,⟨⟨Z491,Z3428,Z6769,Z491⟩,⟨Z1355,(R (R Z4459 u60 60) u124 124),Z7579,Z1355⟩,⟨Z2031,(R (R (R Z5282 u60 60) u79 79) u124 124),Z2031,Z2031⟩,⟨(R u113 Z2603 113),(R (R Z5860 u60 60) u124 124),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z594,Z3672,Z6871,Z594⟩,⟨(R u93 Z1487 93),Z4680,Z7750,(R u93 Z1487 93)⟩,⟨Z2185,(R (R Z5518 u60 60) u124 124),Z2185,Z2185⟩,⟨Z2803,Z6088,Z2803,Z2803⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3020 u60 60),Z6416,(R u65 Z64 65)⟩,⟨(R u84 Z968 84),(R Z4054 u79 79),Z7106,(R u84 Z968 84)⟩,⟨Z1762,(R Z5034 u103 103),Z1762,Z1762⟩,⟨(R u109 Z2323 109),(R (R Z5677 u60 60) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3279,Z6644,(R Z294 u72 72)⟩,⟨(R u88 Z1181 88),(R Z4219 u79 79),Z7324,(R u88 Z1181 88)⟩,⟨Z1871,(R Z5210 u79 79),Z1871,Z1871⟩,⟨(R u113 Z2506 113),Z5782,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z511,Z3498,Z6805,Z511⟩,⟨Z1390,Z4536,Z7607,Z1390⟩,⟨(R u8 Z2048 8),(R Z5306 u79 79),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R (R Z2654 u20 20) u60 60),Z5956,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3719,Z6897,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1503 29),Z4720,Z7773,(R u29 Z1503 29)⟩,⟨Z2219,Z5545,Z2219,Z2219⟩,⟨Z2842,Z6148,Z2842,Z2842⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3051,Z6516,(R u1 Z102 1)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z4104,Z7134,(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1819,(R Z5059 u79 79),Z1819,Z1819⟩,⟨(R u109 Z2357 109),Z5703,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R Z3313 u124 124),Z6682,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u88 (R u84 Z1245 84) 88),(R Z4247 u79 79),Z7372,(R u88 (R u84 Z1245 84) 88)⟩,⟨Z1950,(R Z5233 u79 79),Z1950,Z1950⟩,⟨(R u49 Z2523 49),(R (R Z5811 u60 60) u124 124),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z546,Z3543,Z6836,Z546⟩,⟨Z1414,Z4584,Z7705,Z1414⟩,⟨(R u109 Z2115 109),Z5450,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2731,Z5994,Z2731,Z2731⟩⟩,⟨⟨(R u16 Z729 16),Z3759,Z6994,(R u16 Z729 16)⟩,⟨(R u93 Z1536 93),Z4919,Z7790,(R u93 Z1536 93)⟩,⟨Z2240,Z5579,Z2240,Z2240⟩,⟨(R u88 Z2870 88),Z6192,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u113 Z2927 113),Z6272,(R u1 Z18 1)⟩,⟨(R u16 (R u8 Z795 8) 16),Z3832,Z7033,(R u16 (R u8 Z795 8) 16)⟩,⟨(R Z1628 u24 24),(R Z4971 u103 103),Z7813,(R Z1628 u24 24)⟩,⟨Z2277,(R (R Z5614 u60 60) u124 124),Z2277,Z2277⟩⟩,⟨⟨Z176,Z3205,Z6568,Z176⟩,⟨Z1114,(R Z4159 u103 103),Z7156,Z1114⟩,⟨Z1840,(R (R Z5124 u60 60) u124 124),Z1840,Z1840⟩,⟨(R u109 Z2409 109),Z5734,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z447 65),Z3357,Z6738,(R u65 Z447 65)⟩,⟨Z1330,Z4399,Z7538,Z1330⟩,⟨Z1984,(R Z5264 u79 79),Z1984,Z1984⟩,⟨Z2575,(R (R Z5840 u60 60) u124 124),Z2575,Z2575⟩⟩,⟨⟨Z575,Z3637,Z6857,Z575⟩,⟨(R u29 Z1468 29),(R Z4643 u103 103),Z7738,(R u29 Z1468 29)⟩,⟨Z2166,(R Z5484 u103 103),Z2166,Z2166⟩,⟨Z2782,Z6036,Z2782,Z2782⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2990,Z6372,(R u1 Z36 1)⟩,⟨(R u84 Z922 84),Z3877,Z7089,(R u84 Z922 84)⟩,⟨Z1723,(R (R Z5009 u60 60) u124 124),Z7845,Z1723⟩,⟨(R u45 Z2306 45),(R (R Z5647 u60 60) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u8 Z250 8),Z3258,Z6608,(R u8 Z250 8)⟩,⟨Z1166,Z4186,Z7249,Z1166⟩,⟨Z1859,(R Z5168 u103 103),Z1859,Z1859⟩,⟨Z2482,Z5759,Z2482,Z2482⟩⟩,⟨⟨Z497,Z3460,Z6775,Z497⟩,⟨Z1359,Z4500,Z7590,Z1359⟩,⟨Z2036,(R (R Z5288 u79 79) u103 103),Z2036,Z2036⟩,⟨(R u113 Z2613 113),Z5865,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z601,Z3679,Z6875,Z601⟩,⟨(R u93 Z1491 93),Z4691,Z7754,(R u93 Z1491 93)⟩,⟨Z2189,Z5527,Z2189,Z2189⟩,⟨Z2818,Z6104,Z2818,Z2818⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3024 u60 60),Z6430,(R u65 Z68 65)⟩,⟨Z979,Z4071,Z7121,Z979⟩,⟨Z1786,Z5040,Z1786,Z1786⟩,⟨(R u109 Z2328 109),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z298,Z3292,Z6654,Z298⟩,⟨Z1193,(R (R Z4224 u79 79) u103 103),Z7349,Z1193⟩,⟨(R u109 Z1917 109),(R Z5216 u79 79),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2510 113),(R (R Z5787 u60 60) u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z522,Z3505,Z6810,Z522⟩,⟨Z1395,(R (R Z4544 u60 60) u124 124),Z7611,Z1395⟩,⟨Z2068,(R (R (R Z5310 u60 60) u79 79) u124 124),Z2068,Z2068⟩,⟨(R u84 Z2670 84),Z5962,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3725,Z6952,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),(R (R Z4726 u60 60) u124 124),Z7777,(R u29 Z1508 29)⟩,⟨Z2224,(R Z5560 u103 103),Z2224,Z2224⟩,⟨Z2848,Z6154,Z2848,Z2848⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u45 (R u29 Z3124 29) 45),Z6532,(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R (R Z4111 u60 60) u124 124),Z7139,(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1823,(R Z5069 u79 79),Z1823,Z1823⟩,⟨(R u109 Z2361 109),Z5707,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3317,Z6692,(R u16 (R u8 Z355 8) 16)⟩,⟨(R u29 Z1261 29),(R Z4252 u79 79),Z7379,(R u29 Z1261 29)⟩,⟨Z1957,(R Z5242 u79 79),Z1957,Z1957⟩,⟨(R u49 Z2528 49),Z5816,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z559 u79 79),Z3581,Z6841,(R Z559 u79 79)⟩,⟨(R Z1434 u20 20),Z4595,Z7709,(R Z1434 u20 20)⟩,⟨Z2133,(R Z5456 u103 103),Z2133,Z2133⟩,⟨Z2748,Z6002,Z2748,Z2748⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z3767,Z7003,(R u16 (R u8 Z779 8) 16)⟩,⟨(R u29 Z1556 29),(R Z4925 u79 79),Z7797,(R u29 Z1556 29)⟩,⟨Z2244,(R (R Z5585 u60 60) u124 124),Z2244,Z2244⟩,⟨(R u88 Z2875 88),Z6208,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u113 Z2939 113),Z6284,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3849,Z7055,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u88 Z1650 88),Z4977,Z7818,(R u88 Z1650 88)⟩,⟨Z2286,(R Z5625 u103 103),Z2286,Z2286⟩⟩,⟨⟨(R u84 Z183 84),Z3211,Z6578,(R u84 Z183 84)⟩,⟨(R u88 Z1124 88),Z4167,Z7164,(R u88 Z1124 88)⟩,⟨Z1847,(R Z5140 u103 103),Z1847,Z1847⟩,⟨Z2435,(R (R Z5740 u60 60) u124 124),Z2435,Z2435⟩⟩,⟨⟨Z472,Z3395,Z6744,Z472⟩,⟨Z1343,Z4415,Z7542,Z1343⟩,⟨Z1996,(R (R Z5269 u79 79) u103 103),Z1996,Z1996⟩,⟨(R u49 Z2579 49),Z5848,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z579,Z3644,Z6861,Z579⟩,⟨(R u29 Z1473 29),(R Z4648 u103 103),Z7742,(R u29 Z1473 29)⟩,⟨Z2176,Z5499,Z2176,Z2176⟩,⟨Z2786,Z6068,Z2786,Z2786⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z2994 u124 124),Z6384,(R u1 Z40 1)⟩,⟨Z936,Z3881,Z7094,Z936⟩,⟨Z1749,(R (R Z5018 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u109 Z2315 109),(R (R Z5660 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u8 Z263 8),Z3264,Z6620,(R u8 Z263 8)⟩,⟨(R Z1171 u24 24),(R Z4198 u79 79),Z7265,(R Z1171 u24 24)⟩,⟨Z1863,Z5179,Z1863,Z1863⟩,⟨(R Z2486 u80 80),(R (R (R Z5765 u60 60) u103 103) u124 124),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z501,Z3465,Z6793,Z501⟩,⟨Z1368,Z4515,Z7596,Z1368⟩,⟨(R u8 Z2040 8),(R Z5293 u79 79),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u113 Z2617 113),(R (R Z5869 u60 60) u124 124),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z611,Z3686,Z6880,Z611⟩,⟨(R u93 Z1495 93),(R (R Z4700 u60 60) u124 124),Z7762,(R u93 Z1495 93)⟩,⟨Z2205,Z5533,Z2205,Z2205⟩,⟨(R Z2834 u103 103),Z6131,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩⟩,⟨⟨⟨Z88,Z3042,Z6444,Z88⟩,⟨(R u84 Z1018 84),Z4080,Z7126,(R u84 Z1018 84)⟩,⟨Z1799,Z5049,Z1799,Z1799⟩,⟨(R u45 Z2332 45),Z5691,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u8 Z306 8),Z3299,Z6668,(R u8 Z306 8)⟩,⟨(R u88 Z1229 88),(R Z4236 u79 79),Z7356,(R u88 Z1229 88)⟩,⟨Z1931,(R Z5220 u79 79),Z1931,Z1931⟩,⟨(R u113 Z2514 113),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z531,Z3530,Z6816,Z531⟩,⟨Z1406,Z4555,Z7689,Z1406⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5428 u60 60) u124 124),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u49 Z2682 49),Z5974,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z696,Z3733,Z6964,Z696⟩,⟨(R u93 Z1528 93),Z4732,Z7781,(R u93 Z1528 93)⟩,⟨Z2231,(R Z5564 u103 103),Z2231,Z2231⟩,⟨Z2857,Z6164,Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u109 (R u93 Z3151 93) 109),Z6540,(R u65 Z126 65)⟩,⟨(R u29 Z1044 29),(R Z4123 u79 79),Z7144,(R u29 Z1044 29)⟩,⟨Z1827,Z5097,Z1827,Z1827⟩,⟨(R u109 Z2365 109),Z5720,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3324,Z6706,(R u16 (R u8 Z362 8) 16)⟩,⟨(R u93 Z1292 93),Z4354,Z7491,(R u93 Z1292 93)⟩,⟨Z1963,(R Z5247 u79 79),Z1963,Z1963⟩,⟨(R u49 Z2532 49),(R Z5827 u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z563 u79 79),Z3589,Z6845,(R Z563 u79 79)⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z4611 u60 60) u124 124),Z7718,(R (R Z1439 u20 20) u60 60)⟩,⟨Z2150,Z5462,Z2150,Z2150⟩,⟨Z2757,Z6010,Z2757,Z2757⟩⟩,⟨⟨(R u16 Z783 16),Z3794,Z7010,(R u16 Z783 16)⟩,⟨(R u29 Z1566 29),(R Z4932 u79 79),Z7801,(R u29 Z1566 29)⟩,⟨Z2253,Z5593,Z2253,Z2253⟩,⟨(R u88 Z2879 88),Z6220,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2953,Z6360,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z3857,Z7066,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4983 u103 103),Z7822,(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2294 u124 124),Z5634,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3233,Z6588,(R u1 Z195 1)⟩,⟨(R u88 Z1134 88),Z4175,Z7168,(R u88 Z1134 88)⟩,⟨Z1851,(R Z5149 u103 103),Z1851,Z1851⟩,⟨Z2456,Z5746,Z2456,Z2456⟩⟩,⟨⟨Z483,Z3417,Z6753,Z483⟩,⟨Z1350,Z4444,Z7546,Z1350⟩,⟨Z2001,(R Z5278 u79 79),Z2001,Z2001⟩,⟨(R u49 Z2589 49),Z5852,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u16 Z583 16),Z3652,Z6865,(R u16 Z583 16)⟩,⟨(R u29 Z1483 29),(R (R Z4663 u60 60) u124 124),Z7746,(R u29 Z1483 29)⟩,⟨Z2180,Z5505,Z2180,Z2180⟩,⟨Z2795,Z6076,Z2795,Z2795⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z2998 u124 124),Z6400,(R u1 Z44 1)⟩,⟨(R Z959 u20 20),Z3886,Z7102,(R Z959 u20 20)⟩,⟨Z1756,Z5027,Z1756,Z1756⟩,⟨(R u109 Z2319 109),(R (R Z5669 u60 60) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z283,Z3272,Z6632,Z283⟩,⟨(R u88 Z1177 88),(R Z4210 u79 79),Z7312,(R u88 Z1177 88)⟩,⟨Z1867,Z5188,Z1867,Z1867⟩,⟨(R u49 Z2494 49),(R (R Z5771 u60 60) u124 124),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z507,Z3491,Z6799,Z507⟩,⟨Z1376,(R Z4524 u103 103),Z7602,Z1376⟩,⟨Z2044,(R (R (R Z5300 u60 60) u79 79) u124 124),Z2044,Z2044⟩,⟨(R (R Z2650 u20 20) u60 60),Z5874,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z615,Z3710,Z6890,Z615⟩,⟨(R u93 Z1499 93),(R (R Z4712 u60 60) u124 124),Z7769,(R u93 Z1499 93)⟩,⟨Z2212,Z5538,Z2212,Z2212⟩,⟨(R Z2838 u103 103),Z6139,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3047 u124 124),Z6504,(R u1 Z92 1)⟩,⟨(R u84 Z1023 84),(R Z4091 u103 103),Z7130,(R u84 Z1023 84)⟩,⟨(R Z1814 u103 103),Z5053,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u45 Z2337 45),(R (R Z5699 u60 60) u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z320,Z3306,Z6676,Z320⟩,⟨(R u88 Z1236 88),(R (R (R Z4242 u60 60) u79 79) u124 124),Z7363,(R u88 Z1236 88)⟩,⟨Z1945,(R Z5229 u79 79),Z1945,Z1945⟩,⟨(R u113 Z2518 113),(R (R Z5804 u60 60) u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z536,Z3536,Z6831,Z536⟩,⟨Z1410,Z4568,Z7697,Z1410⟩,⟨Z2083,(R (R Z5440 u60 60) u124 124),Z2083,Z2083⟩,⟨(R u113 Z2714 113),Z5986,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z719 u80 80),Z3739,Z6985,(R Z719 u80 80)⟩,⟨(R u93 Z1532 93),Z4910,Z7785,(R u93 Z1532 93)⟩,⟨Z2236,(R (R Z5574 u60 60) u124 124),Z2236,Z2236⟩,⟨(R Z2866 u24 24),Z6170,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3180,Z6548,(R u65 Z130 65)⟩,⟨(R u93 Z1070 93),Z4134,Z7148,(R u93 Z1070 93)⟩,⟨Z1831,(R Z5107 u103 103),Z1831,Z1831⟩,⟨(R u45 Z2385 45),Z5724,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3331,Z6726,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1309,Z4363,Z7522,Z1309⟩,⟨Z1969,(R (R (R Z5255 u60 60) u79 79) u124 124),Z1969,Z1969⟩,⟨(R u113 Z2552 113),(R Z5831 u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z567,Z3596,Z6849,Z567⟩,⟨(R u84 Z1444 84),Z4619,Z7725,(R u84 Z1444 84)⟩,⟨Z2156,Z5472,Z2156,Z2156⟩,⟨Z2769,Z6018,Z2769,Z2769⟩⟩,⟨⟨(R u16 Z787 16),Z3813,Z7017,(R u16 Z787 16)⟩,⟨(R u93 Z1580 93),(R Z4936 u79 79),Z7805,(R u93 Z1580 93)⟩,⟨(R Z2266 u60 60),Z5597,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z2883,Z6232,Z2883,Z2883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u49 Z2895 49),Z6260,(R u1 Z7 1)⟩,⟨(R u16 (R u8 Z792 8) 16),Z3829,Z7028,(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1594 93),Z4964,Z7810,(R u93 Z1594 93)⟩,⟨Z2272,Z5611,Z2272,Z2272⟩⟩,⟨⟨(R u8 Z159 8),Z3197,Z6561,(R u8 Z159 8)⟩,⟨Z1095,Z4152,Z7153,Z1095⟩,⟨Z1836,Z5115,Z1836,Z1836⟩,⟨(R u45 Z2396 45),(R Z5730 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3351,Z6734,(R u65 Z434 65)⟩,⟨Z1323,Z4387,Z7531,Z1323⟩,⟨Z1975,(R (R Z5260 u79 79) u103 103),Z1975,Z1975⟩,⟨(R u113 Z2557 113),(R (R (R Z5836 u60 60) u103 103) u124 124),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 Z572 16),Z3620,Z6854,(R u16 Z572 16)⟩,⟨(R u84 Z1453 84),(R Z4636 u103 103),Z7735,(R u84 Z1453 84)⟩,⟨Z2161,Z5480,Z2161,Z2161⟩,⟨Z2777,Z6028,Z2777,Z2777⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2970 u60 60),Z6369,(R u65 Z32 65)⟩,⟨(R Z907 u20 20),Z3874,Z7086,(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5003,Z7842,(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2302 45),(R (R Z5644 u60 60) u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3243,Z6602,(R u65 Z239 65)⟩,⟨Z1146,Z4182,Z7207,Z1146⟩,⟨Z1856,Z5161,Z1856,Z1856⟩,⟨Z2473,(R (R Z5751 u60 60) u124 124),Z2473,Z2473⟩⟩,⟨⟨Z492,Z3430,Z6770,Z492⟩,⟨Z1356,(R (R Z4460 u60 60) u124 124),Z7580,Z1356⟩,⟨Z2032,(R Z5283 u79 79),Z2032,Z2032⟩,⟨(R u113 Z2604 113),(R (R Z5861 u60 60) u124 124),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z595,Z3674,Z6872,Z595⟩,⟨(R u93 Z1488 93),(R (R Z4683 u60 60) u124 124),Z7751,(R u93 Z1488 93)⟩,⟨Z2186,Z5522,Z2186,Z2186⟩,⟨Z2807,Z6092,Z2807,Z2807⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3021 u60 60),Z6420,(R u65 Z65 65)⟩,⟨(R u84 Z970 84),(R Z4055 u79 79),Z7118,(R u84 Z970 84)⟩,⟨Z1763,(R Z5035 u103 103),Z1763,Z1763⟩,⟨(R u109 Z2324 109),Z5678,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3280,Z6648,(R Z295 u72 72)⟩,⟨(R u88 Z1182 88),(R Z4220 u79 79),Z7331,(R u88 Z1182 88)⟩,⟨(R u45 Z1873 45),(R Z5211 u79 79),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2507 113),(R (R Z5783 u60 60) u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z512,Z3500,Z6807,Z512⟩,⟨Z1392,Z4539,Z7608,Z1392⟩,⟨(R u8 Z2049 8),(R (R (R Z5307 u60 60) u79 79) u124 124),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2660,Z5957,Z2660,Z2660⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3721,Z6924,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1504 29),(R (R Z4722 u60 60) u124 124),Z7774,(R u29 Z1504 29)⟩,⟨Z2220,(R (R Z5548 u60 60) u124 124),Z2220,Z2220⟩,⟨Z2843,Z6150,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3105,Z6520,(R u1 Z103 1)⟩,⟨(R u88 (R u84 Z1028 84) 88),Z4106,Z7136,(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1820,(R Z5062 u79 79),Z1820,Z1820⟩,⟨(R u109 Z2358 109),Z5704,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3314,Z6683,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R Z4248 u79 79),Z7373,(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1951,(R Z5234 u79 79),Z1951,Z1951⟩,⟨(R u49 Z2524 49),Z5813,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z547,Z3563,Z6838,Z547⟩,⟨Z1416,Z4587,Z7706,Z1416⟩,⟨(R u109 Z2116 109),(R (R Z5451 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2734,Z5996,Z2734,Z2734⟩⟩,⟨⟨(R u16 Z731 16),Z3762,Z6995,(R u16 Z731 16)⟩,⟨Z1553,Z4920,Z7793,Z1553⟩,⟨Z2241,Z5580,Z2241,Z2241⟩,⟨Z2871,Z6196,Z2871,Z2871⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u113 Z2928 113),Z6274,(R u65 Z19 65)⟩,⟨(R u16 Z796 16),Z3837,Z7039,(R u16 Z796 16)⟩,⟨(R u88 Z1637 88),Z4974,Z7814,(R u88 Z1637 88)⟩,⟨Z2279,Z5621,Z2279,Z2279⟩⟩,⟨⟨(R u84 Z177 84),Z3207,Z6572,(R u84 Z177 84)⟩,⟨(R Z1116 u24 24),(R Z4160 u103 103),Z7157,(R Z1116 u24 24)⟩,⟨Z1842,Z5128,Z1842,Z1842⟩,⟨(R u109 Z2411 109),(R (R Z5735 u60 60) u124 124),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z455,Z3359,Z6739,Z455⟩,⟨Z1332,Z4402,Z7539,Z1332⟩,⟨Z1987,(R (R (R Z5265 u60 60) u79 79) u124 124),Z1987,Z1987⟩,⟨(R u49 Z2576 49),(R (R Z5844 u60 60) u124 124),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 Z576 16),Z3639,Z6858,(R u16 Z576 16)⟩,⟨(R u29 Z1470 29),(R Z4644 u103 103),Z7739,(R u29 Z1470 29)⟩,⟨Z2170,(R (R (R Z5485 u60 60) u103 103) u124 124),Z2170,Z2170⟩,⟨Z2783,Z6052,Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2991,Z6376,(R u1 Z37 1)⟩,⟨(R u84 Z923 84),Z3878,Z7091,(R u84 Z923 84)⟩,⟨Z1735,Z5011,Z7846,Z1735⟩,⟨(R u45 Z2312 45),Z5648,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u8 Z251 8),Z3260,Z6610,(R u8 Z251 8)⟩,⟨Z1167,Z4187,Z7257,Z1167⟩,⟨Z1860,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1860,Z1860⟩,⟨(R Z2483 u80 80),(R Z5761 u103 103),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z498,Z3462,Z6776,Z498⟩,⟨Z1360,(R (R Z4503 u60 60) u124 124),Z7592,Z1360⟩,⟨(R u8 Z2037 8),(R (R (R (R Z5289 u60 60) u79 79) u103 103) u124 124),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u113 Z2614 113),(R (R Z5866 u60 60) u124 124),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z605,Z3680,Z6876,Z605⟩,⟨(R u93 Z1492 93),Z4694,Z7756,(R u93 Z1492 93)⟩,⟨Z2197,Z5528,Z2197,Z2197⟩,⟨Z2822,Z6120,Z2822,Z2822⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3025,Z6432,(R u65 Z69 65)⟩,⟨Z988,Z4074,Z7122,Z988⟩,⟨Z1787,(R (R Z5044 u60 60) u124 124),Z1787,Z1787⟩,⟨Z2329,(R Z5685 u103 103),Z2329,Z2329⟩⟩,⟨⟨(R Z299 u72 72),Z3293,Z6656,(R Z299 u72 72)⟩,⟨Z1194,(R Z4228 u79 79),Z7353,Z1194⟩,⟨(R Z1920 u103 103),(R Z5217 u79 79),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2511 113),Z5788,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z525,Z3506,Z6811,Z525⟩,⟨Z1396,Z4547,Z7612,Z1396⟩,⟨Z2070,(R (R (R Z5311 u60 60) u79 79) u124 124),Z2070,Z2070⟩,⟨(R u84 Z2673 84),Z5964,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3726,Z6960,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1509 29),(R (R Z4727 u60 60) u124 124),Z7778,(R u29 Z1509 29)⟩,⟨Z2225,(R Z5561 u103 103),Z2225,Z2225⟩,⟨Z2851,Z6155,Z2851,Z2851⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u109 (R u93 Z3141 93) 109),Z6534,(R u65 Z117 65)⟩,⟨(R u84 Z1035 84),(R (R Z4112 u60 60) u124 124),Z7141,(R u84 Z1035 84)⟩,⟨Z1824,(R (R (R Z5070 u60 60) u79 79) u124 124),Z1824,Z1824⟩,⟨(R u109 Z2362 109),(R (R Z5714 u60 60) u124 124),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u8 Z357 8),Z3318,Z6696,(R u8 Z357 8)⟩,⟨(R u93 Z1281 93),Z4314,Z7387,(R u93 Z1281 93)⟩,⟨Z1960,(R Z5243 u79 79),Z1960,Z1960⟩,⟨(R u49 Z2529 49),(R Z5819 u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z560 u79 79),Z3582,Z6842,(R Z560 u79 79)⟩,⟨(R (R Z1435 u20 20) u60 60),Z4599,Z7710,(R (R Z1435 u20 20) u60 60)⟩,⟨Z2136,Z5457,Z2136,Z2136⟩,⟨Z2749,Z6004,Z2749,Z2749⟩⟩,⟨⟨(R u16 Z780 16),Z3773,Z7004,(R u16 Z780 16)⟩,⟨(R u29 Z1557 29),(R Z4926 u79 79),Z7798,(R u29 Z1557 29)⟩,⟨Z2246,Z5586,Z2246,Z2246⟩,⟨(R u88 Z2876 88),Z6212,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2942,Z6288,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z3850,Z7057,(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1655 u80 80),Z4978,Z7819,(R Z1655 u80 80)⟩,⟨(R Z2289 u124 124),(R Z5627 u103 103),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨(R u84 Z187 84),Z3216,Z6580,(R u84 Z187 84)⟩,⟨Z1127,Z4170,Z7165,Z1127⟩,⟨Z1848,Z5143,Z1848,Z1848⟩,⟨Z2452,Z5743,Z2452,Z2452⟩⟩,⟨⟨Z475,Z3399,Z6745,Z475⟩,⟨Z1345,Z4418,Z7543,Z1345⟩,⟨Z1998,(R Z5271 u79 79),Z1998,Z1998⟩,⟨(R u49 Z2586 49),Z5849,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z580,Z3647,Z6862,Z580⟩,⟨(R u29 Z1474 29),Z4652,Z7743,(R u29 Z1474 29)⟩,⟨Z2177,(R (R Z5500 u60 60) u124 124),Z2177,Z2177⟩,⟨Z2787,Z6070,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z2995 u124 124),Z6388,(R u1 Z41 1)⟩,⟨Z953,Z3882,Z7096,Z953⟩,⟨Z1751,Z5022,Z1751,Z1751⟩,⟨(R u109 Z2316 109),Z5665,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z267,Z3266,Z6624,Z267⟩,⟨(R Z1172 u24 24),(R Z4200 u79 79),Z7266,(R Z1172 u24 24)⟩,⟨Z1864,(R (R Z5180 u60 60) u124 124),Z1864,Z1864⟩,⟨(R Z2487 u80 80),(R Z5766 u103 103),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z502,Z3467,Z6796,Z502⟩,⟨Z1369,Z4519,Z7597,Z1369⟩,⟨Z2041,(R Z5294 u79 79),Z2041,Z2041⟩,⟨Z2626,(R (R Z5870 u60 60) u124 124),Z2626,Z2626⟩⟩,⟨⟨(R Z612 u80 80),Z3688,Z6882,(R Z612 u80 80)⟩,⟨(R u93 Z1496 93),Z4706,Z7764,(R u93 Z1496 93)⟩,⟨Z2209,(R Z5534 u103 103),Z2209,Z2209⟩,⟨Z2835,Z6132,Z2835,Z2835⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3044,Z6448,(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1020 84) 88),Z4084,Z7127,(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1800,Z5050,Z1800,Z1800⟩,⟨(R u45 Z2334 45),Z5694,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u8 Z308 8),Z3300,Z6670,(R u8 Z308 8)⟩,⟨(R u88 Z1231 88),(R Z4238 u79 79),Z7357,(R u88 Z1231 88)⟩,⟨Z1936,(R Z5223 u79 79),Z1936,Z1936⟩,⟨(R u113 Z2515 113),Z5797,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z533,Z3531,Z6817,Z533⟩,⟨Z1407,Z4556,Z7690,Z1407⟩,⟨(R (R Z2080 u72 72) u103 103),Z5434,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u49 Z2694 49),Z5976,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z714,Z3735,Z6966,Z714⟩,⟨(R u93 Z1529 93),(R Z4904 u79 79),Z7782,(R u93 Z1529 93)⟩,⟨Z2232,(R Z5565 u103 103),Z2232,Z2232⟩,⟨(R Z2862 u24 24),Z6166,(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3158,Z6542,(R u65 Z127 65)⟩,⟨(R u29 Z1051 29),(R Z4124 u79 79),Z7145,(R u29 Z1051 29)⟩,⟨Z1828,Z5098,Z1828,Z1828⟩,⟨Z2382,Z5721,Z2382,Z2382⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3325,Z6708,(R u16 (R u8 Z364 8) 16)⟩,⟨(R u93 Z1293 93),Z4355,Z7492,(R u93 Z1293 93)⟩,⟨Z1966,(R (R Z5250 u79 79) u103 103),Z1966,Z1966⟩,⟨(R u113 Z2549 113),(R Z5828 u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z564 u79 79),Z3591,Z6846,(R Z564 u79 79)⟩,⟨Z1440,(R (R Z4612 u60 60) u124 124),Z7719,Z1440⟩,⟨Z2151,Z5463,Z2151,Z2151⟩,⟨Z2762,Z6012,Z2762,Z2762⟩⟩,⟨⟨(R u16 Z784 16),Z3797,Z7011,(R u16 Z784 16)⟩,⟨(R u29 Z1567 29),(R Z4933 u79 79),Z7802,(R u29 Z1567 29)⟩,⟨Z2257,Z5594,Z2257,Z2257⟩,⟨Z2880,Z6224,Z2880,Z2880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2965,Z6362,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z3861,Z7067,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4988 u60 60) u124 124),Z7823,(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2297 45),(R (R Z5635 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3234,Z6592,(R u65 Z221 65)⟩,⟨(R u88 Z1135 88),Z4176,Z7169,(R u88 Z1135 88)⟩,⟨Z1852,Z5151,Z1852,Z1852⟩,⟨Z2466,(R (R Z5747 u60 60) u124 124),Z2466,Z2466⟩⟩,⟨⟨Z486,Z3420,Z6757,Z486⟩,⟨Z1352,Z4454,Z7557,Z1352⟩,⟨Z2002,(R Z5279 u79 79),Z2002,Z2002⟩,⟨(R u49 Z2590 49),(R (R Z5854 u60 60) u124 124),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u16 Z584 16),Z3653,Z6866,(R u16 Z584 16)⟩,⟨(R u93 Z1484 93),(R (R Z4664 u60 60) u124 124),Z7747,(R u93 Z1484 93)⟩,⟨Z2182,(R (R Z5506 u60 60) u124 124),Z2182,Z2182⟩,⟨Z2796,Z6080,Z2796,Z2796⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2999,Z6408,(R u1 Z45 1)⟩,⟨(R Z960 u20 20),Z3889,Z7103,(R Z960 u20 20)⟩,⟨Z1759,(R Z5031 u103 103),Z1759,Z1759⟩,⟨(R u109 Z2320 109),Z5670,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z290,Z3273,Z6634,Z290⟩,⟨(R u88 Z1178 88),(R Z4211 u79 79),Z7319,(R u88 Z1178 88)⟩,⟨Z1868,Z5189,Z1868,Z1868⟩,⟨(R u49 Z2496 49),Z5775,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z508,Z3493,Z6801,Z508⟩,⟨Z1378,Z4527,Z7604,Z1378⟩,⟨(R u8 Z2045 8),(R Z5303 u79 79),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z2651 u20 20),Z5875,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R Z616 u80 80),Z3712,Z6891,(R Z616 u80 80)⟩,⟨Z1500,Z4715,Z7770,Z1500⟩,⟨Z2215,(R (R Z5539 u60 60) u124 124),Z2215,Z2215⟩,⟨(R Z2839 u103 103),Z6140,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3048 u124 124),Z6508,(R u1 Z99 1)⟩,⟨(R u84 Z1024 84),(R Z4092 u103 103),Z7131,(R u84 Z1024 84)⟩,⟨Z1815,(R (R Z5054 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u45 Z2338 45),Z5700,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3310,Z6678,(R (R Z347 u72 72) u79 79)⟩,⟨(R u88 (R u84 Z1238 84) 88),(R (R (R Z4243 u60 60) u79 79) u124 124),Z7364,(R u88 (R u84 Z1238 84) 88)⟩,⟨Z1946,(R Z5230 u79 79),Z1946,Z1946⟩,⟨(R u113 Z2519 113),Z5807,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z537,Z3538,Z6832,Z537⟩,⟨Z1411,(R (R Z4579 u60 60) u124 124),Z7698,Z1411⟩,⟨(R u45 Z2084 45),Z5441,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2719 113),Z5988,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z720 u80 80),Z3741,Z6986,(R Z720 u80 80)⟩,⟨(R u93 Z1533 93),(R Z4913 u103 103),Z7786,(R u93 Z1533 93)⟩,⟨Z2237,Z5576,Z2237,Z2237⟩,⟨Z2867,Z6172,Z2867,Z2867⟩⟩⟩,⟨⟨⟨Z139,Z3181,Z6550,Z139⟩,⟨(R u93 Z1076 93),Z4143,Z7149,(R u93 Z1076 93)⟩,⟨Z1832,Z5110,Z1832,Z1832⟩,⟨(R u45 Z2386 45),(R Z5725 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z3333,Z6727,(R (R u8 Z376 8) u24 24)⟩,⟨Z1310,Z4364,Z7523,Z1310⟩,⟨Z1971,(R Z5256 u79 79),Z1971,Z1971⟩,⟨(R u113 Z2553 113),(R (R (R Z5832 u60 60) u103 103) u124 124),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z568,Z3613,Z6850,Z568⟩,⟨Z1445,Z4620,Z7726,Z1445⟩,⟨Z2157,Z5474,Z2157,Z2157⟩,⟨Z2772,Z6020,Z2772,Z2772⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z3818,Z7019,(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1581 93),Z4959,Z7806,(R u93 Z1581 93)⟩,⟨(R Z2267 u60 60),Z5603,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u88 Z2884 88),Z6240,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2916,Z6264,(R u1 Z9 1)⟩,⟨(R u16 Z793 16),Z3830,Z7029,(R u16 Z793 16)⟩,⟨Z1606,Z4965,Z7811,Z1606⟩,⟨Z2273,Z5612,Z2273,Z2273⟩⟩,⟨⟨(R Z165 u20 20),Z3199,Z6564,(R Z165 u20 20)⟩,⟨Z1101,Z4155,Z7154,Z1101⟩,⟨Z1837,Z5122,Z1837,Z1837⟩,⟨(R u45 Z2397 45),(R Z5731 u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3352,Z6735,(R u65 Z440 65)⟩,⟨Z1327,(R Z4390 u103 103),Z7532,Z1327⟩,⟨Z1976,(R Z5261 u79 79),Z1976,Z1976⟩,⟨(R u113 Z2558 113),(R Z5837 u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z573,Z3632,Z6855,Z573⟩,⟨(R u84 Z1456 84),(R (R (R Z4638 u60 60) u103 103) u124 124),Z7736,(R u84 Z1456 84)⟩,⟨Z2162,(R Z5481 u103 103),Z2162,Z2162⟩,⟨Z2780,Z6030,Z2780,Z2780⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z2972 u60 60),Z6370,(R u65 Z34 65)⟩,⟨Z908,Z3875,Z7087,Z908⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5007,Z7843,(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2303 45),Z5645,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z244,Z3245,Z6604,Z244⟩,⟨Z1148,Z4183,Z7241,Z1148⟩,⟨Z1857,(R (R Z5162 u60 60) u124 124),Z1857,Z1857⟩,⟨Z2475,Z5752,Z2475,Z2475⟩⟩,⟨⟨Z495,Z3451,Z6771,Z495⟩,⟨Z1357,Z4463,Z7588,Z1357⟩,⟨Z2033,(R (R Z5286 u79 79) u103 103),Z2033,Z2033⟩,⟨(R u113 Z2605 113),(R (R Z5863 u60 60) u124 124),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z599,Z3675,Z6873,Z599⟩,⟨(R u93 Z1489 93),(R (R Z4684 u60 60) u124 124),Z7752,(R u93 Z1489 93)⟩,⟨Z2187,(R Z5524 u103 103),Z2187,Z2187⟩,⟨Z2809,Z6096,Z2809,Z2809⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3022 u60 60),Z6424,(R u65 Z66 65)⟩,⟨(R u84 Z971 84),(R Z4056 u79 79),Z7119,(R u84 Z971 84)⟩,⟨Z1765,Z5038,Z1765,Z1765⟩,⟨(R u109 Z2325 109),(R Z5681 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3284,Z6650,(R Z296 u72 72)⟩,⟨(R u88 Z1183 88),(R (R Z4222 u79 79) u103 103),Z7345,(R u88 Z1183 88)⟩,⟨(R u109 Z1905 109),(R Z5213 u79 79),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2508 113),Z5785,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z516,Z3501,Z6808,Z516⟩,⟨Z1393,(R (R Z4542 u60 60) u124 124),Z7609,Z1393⟩,⟨(R u8 Z2050 8),(R Z5308 u79 79),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u84 Z2664 84),Z5958,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3722,Z6925,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1505 29),(R (R Z4723 u60 60) u124 124),Z7775,(R u29 Z1505 29)⟩,⟨Z2222,Z5550,Z2222,Z2222⟩,⟨Z2845,Z6152,Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u45 (R u29 Z3115 29) 45),Z6524,(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1032 84) 88),Z4108,Z7137,(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1821,(R (R Z5065 u79 79) u103 103),Z1821,Z1821⟩,⟨(R u109 Z2359 109),(R (R Z5705 u60 60) u124 124),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z3315 u124 124),Z6684,(R (R Z352 u79 79) u103 103)⟩,⟨Z1254,(R Z4250 u79 79),Z7375,Z1254⟩,⟨Z1954,(R Z5235 u79 79),Z1954,Z1954⟩,⟨(R u49 Z2525 49),(R (R Z5814 u60 60) u124 124),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z548,Z3564,Z6839,Z548⟩,⟨Z1419,(R Z4591 u103 103),Z7707,Z1419⟩,⟨(R u109 Z2121 109),Z5452,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2737,Z5998,Z2737,Z2737⟩⟩,⟨⟨Z750,Z3763,Z7001,Z750⟩,⟨(R u29 Z1554 29),(R Z4922 u79 79),Z7795,(R u29 Z1554 29)⟩,⟨Z2242,(R (R Z5581 u60 60) u124 124),Z2242,Z2242⟩,⟨Z2872,Z6200,Z2872,Z2872⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u113 Z2933 113),Z6276,(R u65 Z20 65)⟩,⟨(R u16 (R u8 Z797 8) 16),Z3843,Z7049,(R u16 (R u8 Z797 8) 16)⟩,⟨(R u88 Z1641 88),Z4975,Z7816,(R u88 Z1641 88)⟩,⟨Z2281,(R (R Z5622 u60 60) u124 124),Z2281,Z2281⟩⟩,⟨⟨(R u84 Z181 84),Z3208,Z6574,(R u84 Z181 84)⟩,⟨(R Z1117 u24 24),Z4163,Z7159,(R Z1117 u24 24)⟩,⟨Z1845,Z5133,Z1845,Z1845⟩,⟨(R u109 Z2420 109),Z5736,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z459,Z3392,Z6741,Z459⟩,⟨Z1336,Z4408,Z7540,Z1336⟩,⟨Z1989,(R Z5266 u79 79),Z1989,Z1989⟩,⟨(R u49 Z2577 49),Z5846,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u16 Z577 16),Z3641,Z6859,(R u16 Z577 16)⟩,⟨(R u29 Z1471 29),(R Z4646 u103 103),Z7740,(R u29 Z1471 29)⟩,⟨Z2171,Z5489,Z2171,Z2171⟩,⟨Z2784,Z6060,Z2784,Z2784⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2992,Z6380,(R u1 Z38 1)⟩,⟨(R u84 Z924 84),Z3879,Z7092,(R u84 Z924 84)⟩,⟨Z1736,(R Z5013 u103 103),Z7848,Z1736⟩,⟨(R u109 Z2313 109),(R (R Z5650 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u8 Z261 8),Z3261,Z6612,(R u8 Z261 8)⟩,⟨(R Z1169 u24 24),Z4188,Z7258,(R Z1169 u24 24)⟩,⟨Z1861,(R Z5171 u103 103),Z1861,Z1861⟩,⟨(R Z2484 u80 80),(R Z5762 u103 103),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z499,Z3463,Z6777,Z499⟩,⟨Z1362,(R (R Z4504 u60 60) u124 124),Z7594,Z1362⟩,⟨Z2038,(R (R Z5290 u79 79) u103 103),Z2038,Z2038⟩,⟨(R u113 Z2615 113),(R (R Z5867 u60 60) u124 124),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z606,Z3682,Z6877,Z606⟩,⟨(R u93 Z1493 93),(R (R Z4698 u60 60) u124 124),Z7758,(R u93 Z1493 93)⟩,⟨Z2198,(R (R Z5529 u60 60) u124 124),Z2198,Z2198⟩,⟨Z2828,Z6128,Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3038,Z6436,(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1016 84) 88),Z4075,Z7123,(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1788,Z5047,Z1788,Z1788⟩,⟨(R u45 Z2330 45),(R Z5686 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z300,Z3294,Z6660,Z300⟩,⟨Z1200,(R Z4231 u79 79),Z7354,Z1200⟩,⟨Z1924,(R Z5218 u79 79),Z1924,Z1924⟩,⟨(R u113 Z2512 113),(R Z5791 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z528,Z3527,Z6813,Z528⟩,⟨Z1401,Z4548,Z7625,Z1401⟩,⟨Z2073,(R Z5312 u79 79),Z2073,Z2073⟩,⟨(R Z2675 u124 124),Z5966,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z671,Z3729,Z6961,Z671⟩,⟨(R u29 Z1510 29),(R (R Z4728 u60 60) u124 124),Z7779,(R u29 Z1510 29)⟩,⟨Z2229,(R Z5562 u103 103),Z2229,Z2229⟩,⟨Z2852,Z6156,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u109 (R u93 Z3147 93) 109),Z6536,(R u65 Z118 65)⟩,⟨(R u84 Z1039 84),Z4115,Z7142,(R u84 Z1039 84)⟩,⟨Z1825,Z5089,Z1825,Z1825⟩,⟨(R u109 Z2363 109),Z5716,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3319,Z6700,(R u16 (R u8 Z358 8) 16)⟩,⟨(R u93 Z1286 93),Z4331,Z7390,(R u93 Z1286 93)⟩,⟨Z1961,(R (R (R Z5244 u60 60) u79 79) u124 124),Z1961,Z1961⟩,⟨(R u49 Z2530 49),(R Z5824 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z561 u79 79),Z3585,Z6843,(R Z561 u79 79)⟩,⟨(R (R Z1437 u20 20) u60 60),Z4607,Z7711,(R (R Z1437 u20 20) u60 60)⟩,⟨Z2138,Z5459,Z2138,Z2138⟩,⟨Z2750,Z6006,Z2750,Z2750⟩⟩,⟨⟨(R u16 Z781 16),Z3774,Z7007,(R u16 Z781 16)⟩,⟨(R u29 Z1564 29),(R Z4928 u79 79),Z7799,(R u29 Z1564 29)⟩,⟨Z2247,Z5588,Z2247,Z2247⟩,⟨Z2877,Z6214,Z2877,Z2877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2946,Z6292,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3854,Z7060,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1659,Z4979,Z7820,Z1659⟩,⟨(R Z2291 u124 124),(R (R (R Z5629 u60 60) u103 103) u124 124),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R Z189 u72 72),Z3229,Z6582,(R Z189 u72 72)⟩,⟨Z1131,Z4172,Z7166,Z1131⟩,⟨Z1849,(R (R Z5145 u60 60) u124 124),Z1849,Z1849⟩,⟨(R u16 Z2453 16),(R (R Z5744 u60 60) u124 124),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z478,Z3410,Z6746,Z478⟩,⟨Z1347,Z4420,Z7544,Z1347⟩,⟨Z1999,(R (R (R Z5274 u60 60) u79 79) u124 124),Z1999,Z1999⟩,⟨(R u49 Z2587 49),(R (R Z5850 u60 60) u124 124),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z581,Z3649,Z6863,Z581⟩,⟨(R u29 Z1477 29),Z4656,Z7744,(R u29 Z1477 29)⟩,⟨Z2178,Z5501,Z2178,Z2178⟩,⟨Z2791,Z6072,Z2791,Z2791⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z2996 u124 124),Z6392,(R u1 Z42 1)⟩,⟨(R Z957 u20 20),Z3884,Z7097,(R Z957 u20 20)⟩,⟨Z1752,Z5024,Z1752,Z1752⟩,⟨(R u109 Z2317 109),Z5666,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z281,Z3267,Z6628,Z281⟩,⟨(R Z1173 u24 24),(R Z4203 u79 79),Z7285,(R Z1173 u24 24)⟩,⟨Z1865,(R (R Z5184 u60 60) u124 124),Z1865,Z1865⟩,⟨(R u49 Z2490 49),(R Z5767 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z504,Z3488,Z6797,Z504⟩,⟨Z1370,Z4520,Z7598,Z1370⟩,⟨Z2042,(R (R (R Z5295 u60 60) u79 79) u124 124),Z2042,Z2042⟩,⟨Z2628,Z5871,Z2628,Z2628⟩⟩,⟨⟨(R Z613 u80 80),Z3707,Z6883,(R Z613 u80 80)⟩,⟨(R u93 Z1497 93),(R (R Z4710 u60 60) u124 124),Z7767,(R u93 Z1497 93)⟩,⟨Z2210,Z5535,Z2210,Z2210⟩,⟨(R Z2836 u103 103),Z6136,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3045,Z6496,(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1021 84) 88),Z4087,Z7128,(R u88 (R u84 Z1021 84) 88)⟩,⟨(R Z1812 u103 103),(R (R Z5051 u60 60) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u45 Z2335 45),Z5696,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u8 Z309 8),Z3304,Z6672,(R u8 Z309 8)⟩,⟨(R u88 (R u84 Z1232 84) 88),(R Z4239 u79 79),Z7361,(R u88 (R u84 Z1232 84) 88)⟩,⟨Z1937,(R Z5224 u79 79),Z1937,Z1937⟩,⟨(R u113 Z2516 113),Z5800,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z534,Z3533,Z6829,Z534⟩,⟨Z1408,(R Z4559 u103 103),Z7691,Z1408⟩,⟨(R (R Z2081 u72 72) u103 103),Z5438,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u113 Z2708 113),Z5978,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z715,Z3737,Z6983,Z715⟩,⟨(R u93 Z1530 93),Z4906,Z7783,(R u93 Z1530 93)⟩,⟨Z2233,Z5568,Z2233,Z2233⟩,⟨(R Z2864 u24 24),Z6167,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3169,Z6544,(R u65 Z128 65)⟩,⟨(R u29 Z1056 29),Z4130,Z7146,(R u29 Z1056 29)⟩,⟨Z1829,(R (R Z5099 u60 60) u124 124),Z1829,Z1829⟩,⟨(R u45 Z2383 45),(R (R Z5722 u60 60) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u8 Z366 8),Z3327,Z6712,(R u8 Z366 8)⟩,⟨Z1304,Z4356,Z7493,Z1304⟩,⟨Z1967,(R Z5253 u79 79),Z1967,Z1967⟩,⟨(R u113 Z2550 113),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z565,Z3594,Z6847,Z565⟩,⟨(R u84 Z1441 84),Z4615,Z7722,(R u84 Z1441 84)⟩,⟨Z2152,Z5464,Z2152,Z2152⟩,⟨Z2763,Z6014,Z2763,Z2763⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z3799,Z7014,(R u16 (R u8 Z785 8) 16)⟩,⟨(R u29 Z1568 29),(R (R (R Z4934 u60 60) u79 79) u124 124),Z7803,(R u29 Z1568 29)⟩,⟨Z2260,(R (R Z5595 u60 60) u124 124),Z2260,Z2260⟩,⟨(R u88 Z2881 88),Z6228,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z2967 u60 60),Z6364,(R u65 Z28 65)⟩,⟨Z883,Z3866,Z7082,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4992,Z7825,(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2298 45),Z5637,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3235,Z6596,(R u65 Z226 65)⟩,⟨(R u88 Z1137 88),(R (R Z4178 u60 60) u124 124),Z7170,(R u88 Z1137 88)⟩,⟨Z1853,Z5153,Z1853,Z1853⟩,⟨Z2467,Z5748,Z2467,Z2467⟩⟩,⟨⟨Z488,Z3422,Z6762,Z488⟩,⟨Z1353,Z4455,Z7559,Z1353⟩,⟨Z2003,(R Z5280 u79 79),Z2003,Z2003⟩,⟨(R u49 Z2591 49),(R (R Z5857 u60 60) u124 124),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z585,Z3656,Z6867,Z585⟩,⟨(R u93 Z1485 93),Z4667,Z7748,(R u93 Z1485 93)⟩,⟨Z2183,(R (R Z5507 u60 60) u124 124),Z2183,Z2183⟩,⟨Z2797,Z6082,Z2797,Z2797⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3012,Z6410,(R u65 Z62 65)⟩,⟨Z962,Z4051,Z7104,Z962⟩,⟨Z1760,(R Z5032 u103 103),Z1760,Z1760⟩,⟨(R u109 Z2321 109),Z5673,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z291,Z3274,Z6636,Z291⟩,⟨(R u88 Z1179 88),(R Z4212 u79 79),Z7322,(R u88 Z1179 88)⟩,⟨Z1869,(R (R Z5190 u60 60) u124 124),Z1869,Z1869⟩,⟨(R u49 Z2497 49),(R (R Z5776 u60 60) u124 124),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z509,Z3495,Z6803,Z509⟩,⟨Z1380,Z4528,Z7605,Z1380⟩,⟨(R u8 Z2046 8),(R (R (R Z5304 u60 60) u79 79) u124 124),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R (R Z2652 u20 20) u60 60),Z5938,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z617 u80 80),Z3716,Z6894,(R Z617 u80 80)⟩,⟨(R u29 Z1501 29),Z4716,Z7771,(R u29 Z1501 29)⟩,⟨Z2217,Z5540,Z2217,Z2217⟩,⟨Z2840,Z6142,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3049 u124 124),Z6512,(R u1 Z100 1)⟩,⟨(R u84 Z1025 84),Z4095,Z7132,(R u84 Z1025 84)⟩,⟨(R Z1817 u103 103),(R (R Z5055 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u45 Z2339 45),Z5701,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z3311 u124 124),Z6680,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R (R (R Z4244 u60 60) u79 79) u124 124),Z7369,(R u88 (R u84 Z1240 84) 88)⟩,⟨Z1947,(R Z5231 u79 79),Z1947,Z1947⟩,⟨(R u113 Z2521 113),(R (R Z5808 u60 60) u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z541,Z3540,Z6834,Z541⟩,⟨Z1412,(R (R Z4580 u60 60) u124 124),Z7699,Z1412⟩,⟨(R u45 Z2095 45),Z5442,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2720 113),Z5990,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z721 u80 80),Z3756,Z6987,(R Z721 u80 80)⟩,⟨(R u93 Z1534 93),Z4916,Z7787,(R u93 Z1534 93)⟩,⟨Z2238,Z5577,Z2238,Z2238⟩,⟨Z2868,Z6180,Z2868,Z2868⟩⟩⟩,⟨⟨⟨Z141,Z3182,Z6552,Z141⟩,⟨(R u93 Z1082 93),Z4147,Z7150,(R u93 Z1082 93)⟩,⟨Z1833,Z5111,Z1833,Z1833⟩,⟨(R u45 Z2393 45),(R Z5727 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z406,Z3335,Z6728,Z406⟩,⟨Z1316,Z4366,Z7524,Z1316⟩,⟨Z1972,(R Z5257 u79 79),Z1972,Z1972⟩,⟨(R u113 Z2554 113),(R Z5833 u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z569,Z3614,Z6851,Z569⟩,⟨(R u84 Z1447 84),(R Z4623 u103 103),Z7729,(R u84 Z1447 84)⟩,⟨Z2158,Z5475,Z2158,Z2158⟩,⟨Z2774,Z6022,Z2774,Z2774⟩⟩,⟨⟨(R u16 Z789 16),Z3823,Z7020,(R u16 Z789 16)⟩,⟨(R u93 Z1583 93),Z4961,Z7807,(R u93 Z1583 93)⟩,⟨(R Z2268 u60 60),(R (R Z5605 u60 60) u124 124),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u88 Z2885 88),Z6244,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39422 ok39422)
