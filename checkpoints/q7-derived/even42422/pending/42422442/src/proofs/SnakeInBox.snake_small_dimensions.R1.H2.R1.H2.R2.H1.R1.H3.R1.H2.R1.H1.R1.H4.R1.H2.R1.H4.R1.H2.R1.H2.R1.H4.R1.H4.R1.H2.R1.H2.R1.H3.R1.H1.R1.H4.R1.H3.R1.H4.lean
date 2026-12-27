import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s25748 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033720928) (lf 57349) (lf 57349)) (node (lf 1098981675319574676) (lf 9372080991117006307372) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1827019) (lf 1130493676355878932) (lf 1827019) (lf 1827019)) (node (lf 9372063017957968363702) (lf 118753162035212) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14161207443) (lf 8855355975473992138780) (lf 14161207443) (lf 14161207443)) (node (lf 12953559221) (lf 8855446060660679245876) (lf 12953559221) (lf 12953559221)) (node (lf 15638241477) (lf 1062957274601717828) (lf 15638241477) (lf 15638241477)) (node (lf 141304224751857) (lf 7969732111551181389844) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1843357) (lf 131951999451166) (lf 1843357) (lf 1843357)) (node (lf 963880284776317062) (lf 112163608428616) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906726059) (lf 5368807432) (lf 15906726059) (lf 15906726059)) (node (lf 3195205) (lf 972867685371740196) (lf 3195205) (lf 3195205))) (node (node (lf 11745452171) (lf 9150503887250951602216) (lf 11745452171) (lf 11745452171)) (node (lf 48933972254741) (lf 9371954913417183887446) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248952553) (lf 140750642249736) (lf 17248952553) (lf 17248952553)) (node (lf 900827138327379996) (lf 1044943972181082182) (lf 900827138327379996) (lf 900827138327379996)))) (node (node (node (lf 1597587) (lf 9297870667660967264284) (lf 1597587) (lf 1597587)) (node (lf 1107986125593821334) (lf 136351119769646) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1024077) (lf 1130494776001740822) (lf 1024077) (lf 1024077)) (node (lf 141303956300021) (lf 1071939182068416526) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 954848892909928580) (lf 8855446047466539712540) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8523341855) (lf 112162400469046) (lf 8523341855) (lf 8523341855)) (node (lf 7986798663) (lf 1130537660177088582) (lf 7986798663) (lf 7986798663)) (node (lf 3195139) (lf 1062930883168305172) (lf 3195139) (lf 3195139))) (node (node (lf 99517413531813) (lf 7527046293573482151976) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874309) (lf 116561923440716) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104396091597) (lf 675621309442588680) (lf 139104396091597) (lf 139104396091597)) (node (lf 3424599) (lf 1153052357497307172) (lf 3424599) (lf 3424599))) (node (node (lf 61026049777679) (lf 9150548923247225389096) (lf 61026049777679) (lf 61026049777679)) (node (lf 48934106488855) (lf 137999715434504) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104933028083) (lf 1044953867785797640) (lf 139104933028083) (lf 139104933028083)) (node (lf 954870334661230632) (lf 1071975465952673872) (lf 954870334661230632) (lf 954870334661230632)))) (node (node (node (lf 1105927) (lf 9297933718055750565916) (lf 1105927) (lf 1105927)) (node (lf 532521) (lf 105565196386356) (lf 532521) (lf 532521)) (node (lf 942181) (lf 1130512369127571492) (lf 942181) (lf 942181)) (node (lf 2072827) (lf 1071947978161569806) (lf 2072827) (lf 2072827))) (node (node (lf 118209782145159) (lf 7527046288075924013086) (lf 118209782145159) (lf 118209782145159)) (node (lf 1614019) (lf 9298276005921082507318) (lf 1614019) (lf 1614019)) (node (lf 62129454227529) (lf 1130531064315183192) (lf 62129454227529) (lf 62129454227529)) (node (lf 3424531) (lf 7969885235038023893014) (lf 3424531) (lf 3424531))) (node (node (lf 100616656707719) (lf 9150395800859894513704) (lf 100616656707719) (lf 100616656707719)) (node (lf 127557845983430) (lf 9372026965513663807564) (lf 127557845983430) (lf 127557845983430)) (node (lf 69826438324271) (lf 972859988789870600) (lf 69826438324271) (lf 69826438324271)) (node (lf 3244397) (lf 8560262118987189125158) (lf 3244397) (lf 3244397))) (node (node (lf 16174653609) (lf 7379562415175108132908) (lf 16174653609) (lf 16174653609)) (node (lf 9076798001593970114710) (lf 138004682096648) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298276040563618513076) (lf 1108019656671526920) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 954862087988478004) (lf 9076870059731589120088) (lf 954862087988478004) (lf 954862087988478004)))) (node (node (node (lf 9740205152082650513412) (lf 9371765730346996776988) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 2056383) (lf 7896125296833490157620) (lf 2056383) (lf 2056383)) (node (lf 1925315) (lf 1044926383417786406) (lf 1925315) (lf 1925315)) (node (lf 141304358953199) (lf 17180524558) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1286299) (lf 9150404802561591132190) (lf 1286299) (lf 1286299)) (node (lf 8412670172896167502018) (lf 117660629778496) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136904835915945) (lf 1130534364192292972) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309863) (lf 7305658340891777351716) (lf 3309863) (lf 3309863))) (node (node (lf 7046766631) (lf 9150449844055423057960) (lf 7046766631) (lf 7046766631)) (node (lf 62127843418185) (lf 138553498501216) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946281) (lf 882796790993436680) (lf 62129856946281) (lf 62129856946281)) (node (lf 3309943) (lf 8781541999571487998020) (lf 3309943) (lf 3309943))) (node (node (lf 16308920467) (lf 117659287601196) (lf 16308920467) (lf 16308920467)) (node (lf 123709622509781) (lf 138004279394316) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204444672243) (lf 891802890870751244) (lf 140204444672243) (lf 140204444672243)) (node (lf 13422362659) (lf 1153056760509939822) (lf 13422362659) (lf 13422362659))))) (node (node (node (node (lf 1106053) (lf 16644333688) (lf 1106053) (lf 1106053)) (node (lf 3691307031) (lf 7527091332868290822190) (lf 3691307031) (lf 3691307031)) (node (lf 2056403) (lf 137998642053140) (lf 2056403) (lf 2056403)) (node (lf 9372058511608756486326) (lf 1071975465952673804) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 3557007381) (lf 117658213859356) (lf 3557007381) (lf 3557007381)) (node (lf 16980091061) (lf 9372062981116543303732) (lf 16980091061) (lf 16980091061)) (node (lf 15906676901) (lf 1130538759554515012) (lf 15906676901) (lf 15906676901)) (node (lf 141304224686273) (lf 7305658332095684329492) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 319523) (lf 8265096195010743402526) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 117661166649416) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 81365202747400) (lf 1941613) (lf 1941613)) (node (lf 3342661) (lf 1098968476817162276) (lf 3342661) (lf 3342661))) (node (node (lf 1417261) (lf 117659019165736) (lf 1417261) (lf 1417261)) (node (lf 117112149942421) (lf 9372026976508780085344) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577896691) (lf 1062958370958917640) (lf 16577896691) (lf 16577896691)) (node (lf 1080971123422527516) (lf 8560262136579375169606) (lf 1080971123422527516) (lf 1080971123422527516)))) (node (node (node (lf 1409359877) (lf 7527028272577902870556) (lf 1409359877) (lf 1409359877)) (node (lf 3691421737) (lf 8855446057362144362542) (lf 3691421737) (lf 3691421737)) (node (lf 17114603743) (lf 1130522263792844822) (lf 17114603743) (lf 17114603743)) (node (lf 141303956299993) (lf 891802890870751246) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 954862087519248516) (lf 9298239962830412316700) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12819292319) (lf 116560447045686) (lf 12819292319) (lf 12819292319)) (node (lf 16577798375) (lf 118757658394704) (lf 16577798375) (lf 16577798375)) (node (lf 3449251) (lf 1153040261795479572) (lf 3449251) (lf 3449251))) (node (node (lf 125906229502117) (lf 8264916056523206393896) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 136353133035596) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127590573) (lf 891794094777597960) (lf 139104127590573) (lf 139104127590573)) (node (lf 3473761) (lf 9002893904764476096550) (lf 3473761) (lf 3473761))) (node (node (lf 12819226791) (lf 9150666016837537234984) (lf 12819226791) (lf 12819226791)) (node (lf 1540295949653041174) (lf 138001863180296) (lf 1540295949653041174) (lf 1540295949653041174)) (node (lf 139104664576181) (lf 1108004263508508680) (lf 139104664576181) (lf 139104664576181)) (node (lf 1116999921246863400) (lf 1099005860212703312) (lf 1116999921246863400) (lf 1116999921246863400)))) (node (node (node (lf 4764803079) (lf 7822203199355556839452) (lf 4764803079) (lf 4764803079)) (node (lf 11511308769138041061416) (lf 9371810779537410097204) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 942147) (lf 1130522264732368932) (lf 942147) (lf 942147)) (node (lf 2072701) (lf 107757508788238) (lf 2072701) (lf 2072701))) (node (node (lf 963870385950048390) (lf 9297933719155262193694) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1613893) (lf 109964048269376) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 1130537661385048152) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440927) (lf 1071939182068891670) (lf 3440927) (lf 3440927))) (node (node (lf 127005338427527) (lf 7822239234749645635624) (lf 127005338427527) (lf 127005338427527)) (node (lf 1679437) (lf 117661971955796) (lf 1679437) (lf 1679437)) (node (lf 140203907735783) (lf 140747554865160) (lf 140203907735783) (lf 140203907735783)) (node (lf 3408241) (lf 1153040263003439142) (lf 3408241) (lf 3408241))) (node (node (lf 1581225) (lf 9298023798844391161900) (lf 1581225) (lf 1581225)) (node (lf 5973401685) (lf 138005219033096) (lf 5973401685) (lf 5973401685)) (node (lf 9298276040562678857908) (lf 108856348885004) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 1116992774085738550) (lf 1153056759033544792) (lf 1116992774085738550) (lf 1116992774085738550)))) (node (node (node (lf 9887797112474035109892) (lf 7822284264148849655836) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1400987) (lf 116560312827956) (lf 1400987) (lf 1400987)) (node (lf 7315726437) (lf 1130534359494672422) (lf 7315726437) (lf 7315726437)) (node (lf 9445881521099734106302) (lf 1071984262045827086) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1286173) (lf 7822284265248361283614) (lf 1286173) (lf 1286173)) (node (lf 8412670172895966150788) (lf 138551351017536) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136905372803273) (lf 1130538762238869612) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359023) (lf 8707610890496253411364) (lf 3359023) (lf 3359023))) (node (node (lf 57727112224777) (lf 7822320299542938452008) (lf 57727112224777) (lf 57727112224777)) (node (lf 1513262256791060552) (lf 139654620758136) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1657386792662171752) (lf 1044926379994693640) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3219847) (lf 1062957271447371844) (lf 3219847) (lf 3219847))) (node (node (lf 3557072917) (lf 7896161321232462676012) (lf 3557072917) (lf 3557072917)) (node (lf 136904298930391) (lf 138005084798988) (lf 136904298930391) (lf 136904298930391)) (node (lf 140204444672215) (lf 1071946878649925644) (lf 140204444672215) (lf 140204444672215)) (lf 1117002671837872200)))) (node (node (node (node (lf 1597573) (lf 1080980471888609364) (lf 1597573) (lf 1597573)) (node (lf 93696104730988573316399126) (lf 105564793733166) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1126021966727823514) (lf 1062934734143586324) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 8121147509) (lf 1108015258624950284) (lf 8121147509) (lf 8121147509))) (node (node (lf 99516339626131) (lf 138548935098396) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362592311) (lf 7822284278442500816950) (lf 4362592311) (lf 4362592311)) (node (lf 1892455) (lf 138001997496390) (lf 1892455) (lf 1892455)) (node (lf 141303956119745) (lf 7305793440084505690132) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 1466531) (lf 8855446048566051340318) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 138551887888456) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930605) (lf 108856348885000) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260743) (lf 9002983975657512042532) (lf 3260743) (lf 3260743))) (node (node (lf 15906218155) (lf 138549740404776) (lf 15906218155) (lf 15906218155)) (node (lf 134704470204565) (lf 16844423176) (lf 134704470204565) (lf 134704470204565)) (node (lf 9224480056519836713138) (lf 140750776483848) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 10940039198) (lf 8781695123058330501190) (lf 10940039198) (lf 10940039198)))) (node (node (node (lf 4630618117) (lf 9297915703657241051164) (lf 4630618117) (lf 4630618117)) (node (lf 450601) (lf 7379517383576880857140) (lf 450601) (lf 450601)) (node (lf 1144037465621446814) (lf 1130534358420930582) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 136905641238745) (lf 1062939679260966926) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5838921751) (lf 7084306415907579953182) (lf 5838921751) (lf 5838921751)) (node (lf 17114325151) (lf 136351656640566) (lf 17114325151) (lf 17114325151)) (node (lf 16040911047) (lf 129752774836304) (lf 16040911047) (lf 16040911047)) (node (lf 3211529) (lf 7305649325995941199894) (lf 3211529) (lf 3211529))) (node (node (lf 8412526037914533249156) (lf 95668786282536) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57730333745161) (lf 8855392030659290234956) (lf 57730333745161) (lf 57730333745161)) (node (lf 9298240007368016167084) (lf 1071938082556772360) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3195235) (lf 9002902911963730853926) (lf 3195235) (lf 3195235))) (node (node (lf 11745468585) (lf 8264925065921484406828) (lf 11745468585) (lf 11745468585)) (node (lf 119311441649815) (lf 16844980232) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104933028021) (lf 1099005860212703240) (lf 139104933028021) (lf 139104933028021)) (node (lf 918841537910636588) (lf 140753461166160) (lf 918841537910636588) (lf 918841537910636588)))) (node (node (node (lf 4764917767) (lf 7084360458003596869660) (lf 4764917767) (lf 4764917767)) (node (lf 1564861) (lf 7896107282434980642868) (lf 1564861) (lf 1564861)) (node (lf 1990885) (lf 1130537657895387172) (lf 1990885) (lf 1990885)) (node (lf 1153060609606975724) (lf 972886377069330446) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 5972877333) (lf 9297942726354516951070) (lf 5972877333) (lf 5972877333)) (node (lf 97926681079912863791333380) (lf 9298059838636526469184) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751488355205487820840) (lf 1130533264412213352) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3227941) (lf 8707836062781040951318) (lf 3227941) (lf 3227941))) (node (node (lf 8486285992611741450374) (lf 9150404808059149271080) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928551661581) (lf 138552693194836) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773452463) (lf 90165322481672) (lf 140203773452463) (lf 140203773452463)) (node (lf 3195253) (lf 9076861025044543668262) (lf 3195253) (lf 3195253))) (node (node (lf 1080969475363537064) (lf 7896107278036934131756) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 8120901719) (lf 137998641561612) (lf 8120901719) (lf 8120901719)) (node (lf 69827109511255) (lf 738671705165299724) (lf 69827109511255) (lf 69827109511255)) (node (lf 918841539252813888) (lf 1153055660595642472) (lf 918841539252813888) (lf 918841539252813888)))) (node (node (node (lf 25840603750411) (lf 9371810766343270563868) (lf 25840603750411) (lf 25840603750411)) (node (lf 4362575925) (lf 136351522422836) (lf 4362575925) (lf 4362575925)) (node (lf 7852630117) (lf 891820488761327684) (lf 7852630117) (lf 7852630117)) (node (lf 141304359002361) (lf 7231799298206673846292) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 12819095703) (lf 7896107270340352737310) (lf 12819095703) (lf 12819095703)) (node (lf 12027664485213765386246) (lf 9298113881832055013440) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9150666052579048063144) (lf 140754334629998) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3391803) (lf 9002893903664964468772) (lf 3391803) (lf 3391803))) (node (node (lf 15637749927) (lf 9150485872852442087464) (lf 15637749927) (lf 15637749927)) (node (lf 14430150867) (lf 9371909876321398472788) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363565) (lf 1107976775717404680) (lf 141303419363565) (lf 141303419363565)) (node (lf 3359103) (lf 8707836088069808390212) (lf 3359103) (lf 3359103))) (node (node (lf 99517816152213) (lf 9298113870836938735660) (lf 99517816152213) (lf 99517816152213)) (node (lf 136903762026697) (lf 16844980238) (lf 136903762026697) (lf 136903762026697)) (node (lf 136905775308983) (lf 1044926379994693644) (lf 136905775308983) (lf 136905775308983)) (lf 13691543628)))) (node (node (node (node (lf 1597575) (lf 7526983236581629083676) (lf 1597575) (lf 1597575)) (node (lf 135801968320663) (lf 7822338317239982850094) (lf 135801968320663) (lf 135801968320663)) (node (lf 794653) (lf 1130538756333289492) (lf 794653) (lf 794653)) (node (lf 66528306077785) (lf 738672804676943886) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 117108525670533) (lf 8265105201110486532124) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228309023) (lf 109963377180726) (lf 4228309023) (lf 4228309023)) (node (lf 7047274535) (lf 1130531063107223622) (lf 7047274535) (lf 7047274535)) (node (lf 9482770506746634698944) (lf 891794095449096212) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 88255274414894044227608610) (lf 9372080983420424912926) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57730333745223) (lf 9150548940839411433544) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104396091627) (lf 129749619949576) (lf 139104396091627) (lf 139104396091627)) (node (lf 3211601) (lf 1153049058962374692) (lf 3211601) (lf 3211601))) (node (node (lf 1062952877763674276) (lf 9298113868637915480104) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1098995421161226388) (lf 137998641561608) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329169461) (lf 130849266335752) (lf 68727329169461) (lf 68727329169461)) (node (lf 918826688060915747) (lf 1153051260267364422) (lf 918826688060915747) (lf 918826688060915747)))) (node (node (node (lf 11074183301) (lf 94568469331996) (lf 11074183301) (lf 11074183301)) (node (lf 532533) (lf 9150404814656219037748) (lf 532533) (lf 532533)) (node (lf 17248821471) (lf 747687708499165220) (lf 17248821471) (lf 17248821471)) (node (lf 1153058410315284696) (lf 882796790993436686) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 118209782145171) (lf 8264898036627138740254) (lf 118209782145171) (lf 118209782145171)) (node (lf 1581247) (lf 8855446061760190873654) (lf 1581247) (lf 1581247)) (node (lf 15503777959) (lf 138005219033168) (lf 15503777959) (lf 15503777959)) (node (lf 3195149) (lf 7305658333195195957270) (lf 3195149) (lf 3195149))) (node (node (lf 88859811084653856798556166) (lf 7527082322370501181480) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107668906181) (lf 9298122895628379537484) (lf 128107668906181) (lf 128107668906181)) (node (lf 9298240007367613317292) (lf 738672804676943880) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3211625) (lf 1062940778772955174) (lf 3211625) (lf 3211625))) (node (node (lf 1581231) (lf 9297969755648862617644) (lf 1581231) (lf 1581231)) (node (lf 8191327264458147414166) (lf 138004279394312) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664461525) (lf 140753326931976) (lf 139104664461525) (lf 139104664461525)) (node (lf 11678277678) (lf 9076843038133824847960) (lf 11678277678) (lf 11678277678)))) (node (node (node (lf 13356032135) (lf 7084369465202851627036) (lf 13356032135) (lf 13356032135)) (node (lf 2056381) (lf 9298059832039456702516) (lf 2056381) (lf 2056381)) (node (lf 1990887) (lf 1130511269750145062) (lf 1990887) (lf 1990887)) (node (lf 1139548161054703804) (lf 140750776483854) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 172041) (lf 7084369466302363254814) (lf 172041) (lf 172041)) (node (lf 125907840344261) (lf 9150503900445091135552) (lf 125907840344261) (lf 125907840344261)) (node (lf 108807751488355205353373736) (lf 1130538761970434152) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3162407) (lf 9076861016248450646038) (lf 3162407) (lf 3162407))) (node (node (lf 2751782949) (lf 7822284270745919422504) (lf 2751782949) (lf 2751782949)) (node (lf 15839371466) (lf 138552827412566) (lf 15839371466) (lf 15839371466)) (node (lf 1144046262788374702) (lf 1071946878649925640) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3342709) (lf 9076897053841562697766) (lf 3342709) (lf 3342709))) (node (node (lf 12148170899) (lf 7822338316140471222316) (lf 12148170899) (lf 12148170899)) (node (lf 8120901717) (lf 138001997414412) (lf 8120901717) (lf 8120901717)) (node (lf 69826975260727) (lf 81369229328396) (lf 69826975260727) (lf 69826975260727)) (node (lf 963875884313002048) (lf 9076897092324469669996) (lf 963875884313002048) (lf 963875884313002048)))) (node (node (node (lf 1234013787166769171) (lf 112160655638556) (lf 1234013787166769171) (lf 1234013787166769171)) (node (lf 4094074925) (lf 9150539922645040398388) (lf 4094074925) (lf 4094074925)) (node (lf 7852564517) (lf 972885282054144068) (lf 7852564517) (lf 7852564517)) (node (lf 141304358969585) (lf 6125057704176870785044) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 15100797085) (lf 9150503881753393463326) (lf 15100797085) (lf 15100797085)) (node (lf 118210990497927) (lf 9150593972437638709312) (lf 118210990497927) (lf 118210990497927)) (node (lf 9150666052578913616040) (lf 939622408) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3408193) (lf 8560181053094384680996) (lf 3408193) (lf 3408193))) (node (node (lf 3154485291) (lf 7822338313941447966760) (lf 3154485291) (lf 3154485291)) (node (lf 16309182611) (lf 9298276022413756923988) (lf 16309182611) (lf 16309182611)) (node (lf 17248952559) (lf 972885277557686280) (lf 17248952559) (lf 17248952559)) (node (lf 3539327) (lf 9003074065242245660740) (lf 3539327) (lf 3539327))) (node (node (lf 134702859460757) (lf 9298122878036193493036) (lf 134702859460757) (lf 134702859460757)) (node (lf 1117012018962530504) (lf 138004682096654) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 140204310323383) (lf 972886377069330444) (lf 140204310323383) (lf 140204310323383)) (lf 1135019269370642508))))) (node (node (node (node (node (lf 90117) (lf 15033983072) (lf 90117) (lf 90117)) (node (lf 1098977826827436180) (lf 98967723868206) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056415) (lf 1130494775867523092) (lf 2056415) (lf 2056415)) (node (lf 9372063017957968232630) (lf 127550328799244) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 7748434236364146507923) (lf 9150503880653881835548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980123837) (lf 9150593965840568942644) (lf 16980123837) (lf 16980123837)) (node (lf 15638241445) (lf 1130533261996294212) (lf 15638241445) (lf 15638241445)) (node (lf 141304224751841) (lf 8707601874500905631764) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1843393) (lf 136350046027806) (lf 1843393) (lf 1843393)) (node (lf 1035937878814244998) (lf 8855355999663247949896) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040943819) (lf 118753161478152) (lf 16040943819) (lf 16040943819)) (node (lf 3227973) (lf 1044925280483409956) (lf 3227973) (lf 3227973))) (node (node (lf 15772016811) (lf 9298077839840896450600) (lf 15772016811) (lf 15772016811)) (node (lf 64327403610133) (lf 9298239994716249522262) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153054011731837160) (lf 108857020432392) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 918841536836894748) (lf 1062958370958999622) (lf 918841536836894748) (lf 918841536836894748)))) (node (node (node (lf 7158066364012550996100) (lf 6641584557038233780252) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1107989974220062870) (lf 138550143057966) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 630813) (lf 1130511268676403222) (lf 630813) (lf 630813)) (node (lf 136905775554793) (lf 140747554865166) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 954862087519248530) (lf 9150593952646429409308) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953575607) (lf 8855355989767643299894) (lf 12953575607) (lf 12953575607)) (node (lf 7986798631) (lf 1130538759688732742) (lf 7986798631) (lf 7986798631)) (node (lf 3219847) (lf 1107966880113098772) (lf 3219847) (lf 3219847))) (node (node (lf 125905692598437) (lf 94569274638376) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120437257) (lf 117661435084876) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104396091565) (lf 738671705165299720) (lf 139104396091565) (lf 139104396091565)) (node (lf 3490135) (lf 1153055656032239652) (lf 3490135) (lf 3490135))) (node (node (lf 11142328850567594852390) (lf 9298122875837170237480) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 65426915254295) (lf 91269867290632) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905641320661) (lf 1062968266563715080) (lf 136905641320661) (lf 136905641320661)) (node (lf 963877533915988008) (lf 140751984590928) (lf 963877533915988008) (lf 963877533915988008)))) (node (node (node (lf 1006706695) (lf 6715398554930970476572) (lf 1006706695) (lf 1006706695)) (node (lf 8120705065) (lf 7822284277342989189172) (lf 8120705065) (lf 8120705065)) (node (lf 827459) (lf 90170356006948) (lf 827459) (lf 827459)) (node (lf 2089211) (lf 1098969576328445966) (lf 2089211) (lf 2089211))) (node (node (lf 819742003734659206) (lf 7822194193255813709854) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1630403) (lf 9372062982216054931510) (lf 1630403) (lf 1630403)) (node (lf 66527500738633) (lf 1062968269717995608) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424537) (lf 8560181045397803286550) (lf 3424537) (lf 3424537))) (node (node (lf 127005875314855) (lf 7084369471799921393704) (lf 127005875314855) (lf 127005875314855)) (node (lf 127557845983428) (lf 9298276018015710412876) (lf 127557845983428) (lf 127557845983428)) (node (lf 13503521126143666995246) (lf 1062931982679457800) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3162479) (lf 8781623047872106397734) (lf 3162479) (lf 3162479))) (node (node (lf 1581229) (lf 7527136367765052981292) (lf 1581229) (lf 1581229)) (node (lf 1777753) (lf 134150821412872) (lf 1777753) (lf 1777753)) (node (lf 9298276040563618382004) (lf 140753863868424) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 1116991674574110772) (lf 1153052360986968152) (lf 1116991674574110772) (lf 1116991674574110772)))) (node (node (node (lf 1006739467) (lf 7379562406379015110684) (lf 1006739467) (lf 1006739467)) (node (lf 1466539) (lf 9150503893848021368884) (lf 1466539) (lf 1466539)) (node (lf 1925283) (lf 1130531060959739942) (lf 1925283) (lf 1925283)) (node (lf 141304358953151) (lf 1044953867785797646) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1302683) (lf 9371765731446508404766) (lf 1302683) (lf 1302683)) (node (lf 7822338331541218279556) (lf 123158187999296) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136905372803301) (lf 1099008061853302892) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326247) (lf 747687703466000420) (lf 3326247) (lf 3326247))) (node (node (lf 57727112241161) (lf 9371810772940340330536) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192781) (lf 139653010145376) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946257) (lf 891803990382395400) (lf 62129856946257) (lf 62129856946257)) (node (lf 3342711) (lf 1153030369411907652) (lf 3342711) (lf 3342711))) (node (node (lf 1482805) (lf 123156845821996) (lf 1482805) (lf 1482805)) (node (lf 119311441764553) (lf 129752774836236) (lf 119311441764553) (lf 119311441764553)) (node (lf 136905775538391) (lf 90165322481676) (lf 136905775538391) (lf 136905775538391)) (node (lf 13422362691) (lf 1153056760912593012) (lf 13422362691) (lf 13422362691))))) (node (node (node (node (lf 1138821) (lf 16644595832) (lf 1138821) (lf 1138821)) (node (lf 7986405415) (lf 100067235512366) (lf 7986405415) (lf 7986405415)) (node (lf 1728667) (lf 1130522263658627092) (lf 1728667) (lf 1728667)) (node (lf 2039929) (lf 140751984590860) (lf 2039929) (lf 2039929))) (node (node (lf 5704491029) (lf 123155772080156) (lf 5704491029) (lf 5704491029)) (node (lf 12684992669) (lf 9372080995515052818484) (lf 12684992669) (lf 12684992669)) (node (lf 16443547845) (lf 140750642962500) (lf 16443547845) (lf 16443547845)) (node (lf 141304224555201) (lf 7969741118750436147220) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1351843) (lf 9298113863140357341214) (lf 1351843) (lf 1351843)) (node (lf 44535120453701) (lf 123158724870216) (lf 44535120453701) (lf 44535120453701)) (node (lf 68727060930667) (lf 90162369511432) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162439) (lf 1107975676206120996) (lf 3162439) (lf 3162439))) (node (node (lf 59926403915789) (lf 123156577386536) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704738771141) (lf 9372081028500401651824) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880275) (lf 1071965570347876360) (lf 16577880275) (lf 16577880275)) (node (lf 1135014318951071772) (lf 8707836089169320017990) (lf 1135014318951071772) (lf 1135014318951071772)))) (node (node (node (lf 2483101701) (lf 92369446043676) (lf 2483101701) (lf 2483101701)) (node (lf 450613) (lf 9150593962542034059310) (lf 450613) (lf 450613)) (node (lf 17114587351) (lf 1130531059885998102) (lf 17114587351) (lf 17114587351)) (node (lf 136905775456473) (lf 90165322481678) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1237015) (lf 9298275991627431346204) (lf 1237015) (lf 1237015)) (node (lf 17114325175) (lf 117659958689846) (lf 17114325175) (lf 17114325175)) (node (lf 15638257863) (lf 138003205521488) (lf 15638257863) (lf 15638257863)) (node (lf 3482023) (lf 8707908119275567382548) (lf 3482023) (lf 3482023))) (node (node (lf 125906229436549) (lf 8855211866882985787432) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333810761) (lf 138552156323916) (lf 57730333810761) (lf 57730333810761)) (node (lf 130307497500845) (lf 81369229328392) (lf 130307497500845) (lf 130307497500845)) (node (lf 3514795) (lf 891803991053746214) (lf 3514795) (lf 3514795))) (node (node (lf 16040452263) (lf 9298239969427482083368) (lf 16040452263) (lf 16040452263)) (node (lf 119311441748119) (lf 108862053597192) (lf 119311441748119) (lf 119311441748119)) (node (lf 134706483601589) (lf 140751984590856) (lf 134706483601589) (lf 134706483601589)) (node (lf 1135014319756378152) (lf 140753058463824) (lf 1135014319756378152) (lf 1135014319756378152)))) (node (node (node (lf 2617368583) (lf 8264925057125391384604) (lf 2617368583) (lf 2617368583)) (node (lf 516147) (lf 7527172400960118521908) (lf 516147) (lf 516147)) (node (lf 106994141370981130044981282) (lf 1044925283906158628) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1711436585663037500) (lf 1044942872669356046) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 963870386419851398) (lf 95668115193886) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 46734412161093) (lf 7896107289032050409536) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129453998121) (lf 1130538760896692312) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490079) (lf 1098960780235767830) (lf 3490079) (lf 3490079))) (node (node (lf 127005875298439) (lf 7896026211044618059816) (lf 127005875298439) (lf 127005875298439)) (node (lf 59928820162629) (lf 123159530176596) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192058031) (lf 747687700647411720) (lf 132507192058031) (lf 132507192058031)) (node (lf 3457393) (lf 8707908129171172032550) (lf 3457393) (lf 3457393))) (node (node (lf 16174817449) (lf 7527172396562072010796) (lf 16174817449) (lf 16174817449)) (node (lf 53332287348809) (lf 17181138952) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023543) (lf 5368823820) (lf 2023543) (lf 2023543)) (node (lf 1116992771199623222) (lf 9076861061328427384936) (lf 1116992771199623222) (lf 1116992771199623222)))) (node (node (node (lf 9887797121270128132100) (lf 8855301932278463594524) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 2056363) (lf 117659824472116) (lf 2056363) (lf 2056363)) (node (lf 7852597349) (lf 1130537658029604902) (lf 7852597349) (lf 7852597349)) (node (lf 9445881521099733975230) (lf 140753058463758) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 103364630364308) (lf 9298023791147809767454) (lf 103364630364308) (lf 103364630364308)) (node (lf 1630279) (lf 139650862661696) (lf 1630279) (lf 1630279)) (node (lf 136905372803241) (lf 140754334613612) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424567) (lf 8781397866791225835556) (lf 3424567) (lf 3424567))) (node (node (lf 7046766601) (lf 7896107275837910876200) (lf 7046766601) (lf 7046766601)) (node (lf 1513271052884082760) (lf 139654889193596) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1657386792662171728) (lf 1062940778772611080) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3375485) (lf 1071964470836330564) (lf 3375485) (lf 3375485))) (node (node (lf 7852171301) (lf 8265096202707324796972) (lf 7852171301) (lf 7852171301)) (node (lf 136903762043081) (lf 17181925388) (lf 136903762043081) (lf 136903762043081)) (node (lf 140204444672183) (lf 140748494503948) (lf 140204444672183) (lf 140204444672183)) (lf 1135017070347386952)))) (node (node (node (node (lf 1138823) (lf 1080981571400237142) (lf 1138823) (lf 1138823)) (node (lf 100617327796375) (lf 9371810776238875213870) (lf 100617327796375) (lf 100617327796375)) (node (lf 794709) (lf 1130533258775068692) (lf 794709) (lf 794709)) (node (lf 66528440295513) (lf 738671705165299726) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 117108525670547) (lf 139648446742556) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362592303) (lf 8265006136212335362102) (lf 4362592303) (lf 4362592303)) (node (lf 7449944167) (lf 972886381565771846) (lf 7449944167) (lf 7449944167)) (node (lf 9482770506747171700960) (lf 882786896194338836) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 1351717) (lf 9150593953745941037086) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 139651399532616) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129722466349) (lf 5368823816) (lf 62129722466349) (lf 62129722466349)) (node (lf 3293511) (lf 1153040262869221412) (lf 3293511) (lf 3293511))) (node (node (lf 12684992677) (lf 139649252048936) (lf 12684992677) (lf 12684992677)) (node (lf 1098997070630109380) (lf 10401988616) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2007157) (lf 118753162035208) (lf 2007157) (lf 2007157)) (node (lf 13087522846) (lf 9003056051943247773766) (lf 13087522846) (lf 13087522846)))) (node (node (node (lf 2483200005) (lf 9371702679952213475356) (lf 2483200005) (lf 2483200005)) (node (lf 8120623145) (lf 7527091336166825705524) (lf 8120623145) (lf 8120623145)) (node (lf 1843297) (lf 1130537656955863062) (lf 1843297) (lf 1843297)) (node (lf 141303956185305) (lf 1071946878649925646) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 47832447049751) (lf 92369580261406) (lf 47832447049751) (lf 47832447049751)) (node (lf 9371810785588483047582) (lf 9298113876334496874550) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16040911015) (lf 138004547862608) (lf 16040911015) (lf 16040911015)) (node (lf 3227913) (lf 738672807629848598) (lf 3227913) (lf 3227913))) (node (node (lf 8412526040113556504708) (lf 6715425583125804515368) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119310502125765) (lf 9150539935839179931724) (lf 119310502125765) (lf 119310502125765)) (node (lf 8855504637150434525356) (lf 1098959680723648520) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3309923) (lf 9076689888258703278118) (lf 3309923) (lf 3309923))) (node (node (lf 1433773) (lf 9297942734051098345516) (lf 1433773) (lf 1433773)) (node (lf 135804250415255) (lf 118757658394632) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905641205973) (lf 140753058463752) (lf 136905641205973) (lf 136905641205973)) (node (lf 11544059948) (lf 1108019656671526992) (lf 11544059948) (lf 11544059948)))) (node (node (node (lf 4765048839) (lf 7379508363183486566428) (lf 4765048839) (lf 4765048839)) (node (lf 1548467) (lf 8265042163909842763828) (lf 1548467) (lf 1548467)) (node (lf 1876163) (lf 1130538757407031332) (lf 1876163) (lf 1876163)) (node (lf 9445872513900345131196) (lf 1044943972181000206) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 188425) (lf 7527082316872943042590) (lf 188425) (lf 188425)) (node (lf 97926681115941660810297348) (lf 112163071557696) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807456308923179341512744) (lf 1071984265065775208) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3260709) (lf 8781623039076013375510) (lf 3260709) (lf 3260709))) (node (node (lf 8486322021408760414342) (lf 7379562412976084877352) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130305886871749) (lf 139652204838996) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144046262788374758) (lf 972867685371379720) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3228021) (lf 1153051258119880742) (lf 3228021) (lf 3228021))) (node (node (lf 1466419) (lf 8265042159511796252716) (lf 1466419) (lf 1466419)) (node (lf 53332287332425) (lf 90170355646476) (lf 53332287332425) (lf 53332287332425)) (node (lf 69827109511223) (lf 747678904554258444) (lf 69827109511223) (lf 69827109511223)) (node (lf 12886237248) (lf 1153056760107286632) (lf 12886237248) (lf 12886237248)))) (node (node (node (lf 9961448981879698046982) (lf 109961632350236) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 4362575917) (lf 138550545711156) (lf 4362575917) (lf 4362575917)) (node (lf 7315693637) (lf 1130512371275055172) (lf 7315693637) (lf 7315693637)) (node (lf 141304359002353) (lf 675621313334919188) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 14966579351) (lf 112160789856286) (lf 14966579351) (lf 14966579351)) (node (lf 12027736542807803314182) (lf 9371900858127027437632) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8855486620552901755048) (lf 1130538762775740532) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440955) (lf 1153029267752779812) (lf 3440955) (lf 3440955))) (node (node (lf 15637749925) (lf 9298059825442386935848) (lf 15637749925) (lf 15637749925)) (node (lf 16309199059) (lf 8855446078252865290324) (lf 16309199059) (lf 16309199059)) (node (lf 16175194349) (lf 140748628738056) (lf 16175194349) (lf 16175194349)) (node (lf 3383707) (lf 8781623064364780814404) (lf 3383707) (lf 3383707))) (node (node (lf 134702322573477) (lf 9371900847131911159852) (lf 134702322573477) (lf 134702322573477)) (node (lf 136904298930377) (lf 138003205521422) (lf 136904298930377) (lf 136904298930377)) (node (lf 140204310421719) (lf 140748628738060) (lf 140204310421719) (lf 140204310421719)) (lf 13691805772)))) (node (node (node (node (lf 1204363) (lf 86871887822876) (lf 1204363) (lf 1204363)) (node (lf 855784546461073558) (lf 116559910174766) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 696397) (lf 140747891441684) (lf 696397) (lf 696397)) (node (lf 8121131113) (lf 891795194289242126) (lf 8121131113) (lf 8121131113))) (node (node (lf 117110136348821) (lf 8855401011470265925660) (lf 117110136348821) (lf 117110136348821)) (node (lf 8523341879) (lf 7896107283534492270646) (lf 8523341879) (lf 8523341879)) (node (lf 7986864231) (lf 1062958374113345606) (lf 7986864231) (lf 7986864231)) (node (lf 9482770504547611443392) (lf 8707754996888236507156) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 88255274378863047984037892) (lf 6641602578033813061672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964745) (lf 9298122893429356281928) (lf 48933166964745) (lf 48933166964745)) (node (lf 139104127639757) (lf 130849265795080) (lf 139104127639757) (lf 139104127639757)) (node (lf 3244369) (lf 8781713118765142343716) (lf 3244369) (lf 3244369))) (node (node (lf 1433647) (lf 9371900844932887904296) (lf 1433647) (lf 1433647)) (node (lf 1098997070629994644) (lf 85222217662472) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 112434676557187077582258228) (lf 134148203872264) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (node (lf 918841537642201128) (lf 1153052359779008582) (lf 918841537642201128) (lf 918841537642201128)))) (node (node (node (lf 13221666949) (lf 7895981168451274506268) (lf 13221666949) (lf 13221666949)) (node (lf 8120705077) (lf 9297978767246163886132) (lf 8120705077) (lf 8120705077)) (node (lf 17248821465) (lf 1130494776941264932) (lf 17248821465) (lf 17248821465)) (node (lf 1121531563521933528) (lf 891803990382395406) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 100615985488007) (lf 9150341752166807830558) (lf 100615985488007) (lf 100615985488007)) (node (lf 2105537) (lf 9298167919530025418806) (lf 2105537) (lf 2105537)) (node (lf 9076870068535266164902) (lf 17181139024) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244301) (lf 7969876227838769135638) (lf 3244301) (lf 3244301))) (node (node (lf 88859811120682653817520134) (lf 7822230227550390878248) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1044953874296258756) (lf 8855446073854818779212) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1957999) (lf 747680004065902600) (lf 1957999) (lf 1957999)) (node (lf 3309929) (lf 1071947978161913894) (lf 3309929) (lf 3309929))) (node (node (lf 1974447) (lf 8264961094718503436332) (lf 1974447) (lf 1974447)) (node (lf 9076798002144061571222) (lf 129752774836232) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664461493) (lf 1099009158747635720) (lf 139104664461493) (lf 139104664461493)) (node (lf 819754099167117364) (lf 1153049062452035672) (lf 819754099167117364) (lf 819754099167117364)))) (node (node (node (lf 108862792450183) (lf 7527091322972686172188) (lf 108862792450183) (lf 108862792450183)) (node (lf 1564851) (lf 9371846808334429126708) (lf 1564851) (lf 1564851)) (node (lf 1892547) (lf 1130512369261789222) (lf 1892547) (lf 1892547)) (node (lf 2089087) (lf 118753162035214) (lf 2089087) (lf 2089087))) (node (node (lf 729109) (lf 7379517371482252951582) (lf 729109) (lf 729109)) (node (lf 112713432342661) (lf 9298077853035035983936) (lf 112713432342661) (lf 112713432342661)) (node (lf 136905372803303) (lf 140753058881640) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211559) (lf 1153051257046138902) (lf 3211559) (lf 3211559))) (node (node (lf 22542605918217) (lf 7896071247040891846696) (lf 22542605918217) (lf 22542605918217)) (node (lf 129756131049668) (lf 139652339056726) (lf 129756131049668) (lf 129756131049668)) (node (lf 1144046262788341934) (lf 1098968476816801800) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3211639) (lf 891820483728162884) (lf 3211639) (lf 3211639))) (node (node (lf 16308936883) (lf 8265060173910305767468) (lf 16308936883) (lf 16308936883)) (node (lf 6510288969) (lf 16844980236) (lf 6510288969) (lf 6510288969)) (node (lf 65428660084791) (lf 972859988789870604) (lf 65428660084791) (lf 65428660084791)) (node (lf 1080971125838446656) (lf 1153055660864077932) (lf 1080971125838446656) (lf 1080971125838446656)))) (node (node (node (lf 10134659219) (lf 7822338307344378200092) (lf 10134659219) (lf 10134659219)) (node (lf 4094009373) (lf 9298113875234985246772) (lf 4094009373) (lf 4094009373)) (node (lf 6778560549) (lf 1130522266879852612) (lf 6778560549) (lf 6778560549)) (node (lf 141304358969569) (lf 7231862348601457147924) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1581215) (lf 9298077834343338311710) (lf 1581215) (lf 1581215)) (node (lf 127007083520135) (lf 9150666030031676768320) (lf 127007083520135) (lf 127007083520135)) (node (lf 1925227) (lf 81365202731016) (lf 1925227) (lf 1925227)) (node (lf 3473729) (lf 8781541981979301953572) (lf 3473729) (lf 3473729))) (node (node (lf 11745468587) (lf 7896125290236420390952) (lf 11745468587) (lf 11745468587)) (node (lf 8929188018558074372242) (lf 9372062998708729348180) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419347177) (lf 1044942872669356040) (lf 141303419347177) (lf 141303419347177)) (node (lf 878296495806578716) (lf 9076861041537218084932) (lf 878296495806578716) (lf 878296495806578716))) (node (node (lf 134702322458773) (lf 8855446056262632734764) (lf 134702322458773) (lf 134702322458773)) (node (lf 1117015867454570696) (lf 17181925390) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 140204310192311) (lf 1044943972181000204) (lf 140204310192311) (lf 140204310192311)) (lf 14228676692))))) (node (node (node (node (node (lf 90119) (lf 16107462768) (lf 90119) (lf 90119)) (node (lf 1098981675319459988) (lf 9150395804158429397038) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1826971) (lf 882790749048438804) (lf 1826971) (lf 1826971)) (node (lf 9150697582724241866934) (lf 17180524556) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1220629) (lf 9298077833243826683932) (lf 1220629) (lf 1220629)) (node (lf 12685058221) (lf 9298239976024551850036) (lf 12685058221) (lf 12685058221)) (node (lf 16443613413) (lf 1130534361507938372) (lf 16443613413) (lf 16443613413)) (node (lf 141304224751809) (lf 8781388850795878055956) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 123158188507292) (lf 138549069316126) (lf 123158188507292) (lf 123158188507292)) (node (lf 8486466154191170060422) (lf 9298077857433082495048) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943787) (lf 127550328242184) (lf 16040943787) (lf 16040943787)) (node (lf 3260741) (lf 1062939679261327396) (lf 3260741) (lf 3260741))) (node (node (lf 15771984011) (lf 9371864816135868874792) (lf 15771984011) (lf 15771984011)) (node (lf 64327135043605) (lf 9372081014206750490710) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 972886377069330440) (lf 1990771) (lf 1990771)) (node (lf 10940022812) (lf 1071965570347958342) (lf 10940022812) (lf 10940022812)))) (node (node (node (lf 1089541) (lf 6715371533333206204444) (lf 1089541) (lf 1089541)) (node (lf 9076653868811560468630) (lf 8265105211006091182126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1024029) (lf 1130512368188047382) (lf 1024029) (lf 1024029)) (node (lf 136905775554777) (lf 747687700647411726) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 954862087049461892) (lf 9298167905236374257692) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 17114341567) (lf 9298077847537477845046) (lf 17114341567) (lf 17114341567)) (node (lf 6912794663) (lf 140750777180230) (lf 6912794663) (lf 6912794663)) (node (lf 3318163) (lf 8707836061681529323540) (lf 3318163) (lf 3318163))) (node (node (lf 125906229469349) (lf 7822194198753371848744) (lf 125906229469349) (lf 125906229469349)) (node (lf 57730333745221) (lf 123158993305676) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507057627309) (lf 747678904554258440) (lf 132507057627309) (lf 132507057627309)) (node (lf 3318163) (lf 7305793449980110340134) (lf 3318163) (lf 3318163))) (node (node (lf 11745452199) (lf 8855446054063609479208) (lf 11745452199) (lf 11745452199)) (node (lf 65426780905495) (lf 137999849668616) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905641320629) (lf 1071975465952673800) (lf 136905641320629) (lf 136905641320629)) (node (lf 1080971124227833896) (lf 1062977062656868432) (lf 1080971124227833896) (lf 1080971124227833896)))) (node (node (node (lf 1543577607) (lf 7084333436405832597532) (lf 1543577607) (lf 1543577607)) (node (lf 991297) (lf 8855301945472603127860) (lf 991297) (lf 991297)) (node (lf 843843) (lf 137999715794980) (lf 843843) (lf 843843)) (node (lf 2056435) (lf 1107976775717404686) (lf 2056435) (lf 2056435))) (node (node (lf 963857191810515078) (lf 8264916051025648255006) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1663171) (lf 9372080996614564446262) (lf 1663171) (lf 1663171)) (node (lf 57731139051561) (lf 1130533263338471512) (lf 57731139051561) (lf 57731139051561)) (node (lf 3359007) (lf 972859988790345750) (lf 3359007) (lf 3359007))) (node (node (lf 100617059360903) (lf 7379517376979811090472) (lf 100617059360903) (lf 100617059360903)) (node (lf 15772262603) (lf 9372062994310682837068) (lf 15772262603) (lf 15772262603)) (node (lf 140203907735787) (lf 1071939182068416520) (lf 140203907735787) (lf 140203907735787)) (node (lf 3285391) (lf 9002983976757023670310) (lf 3285391) (lf 3285391))) (node (node (lf 16174817453) (lf 105564659515436) (lf 16174817453) (lf 16174817453)) (node (lf 48934106603593) (lf 138005084798984) (lf 48934106603593) (lf 48934106603593)) (node (lf 9150688575524852891828) (lf 90162369511436) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 1135006073083625524) (lf 9076897081329353392216) (lf 1135006073083625524) (lf 1135006073083625524)))) (node (node (node (lf 111062084173963) (lf 7527136358968959959068) (lf 111062084173963) (lf 111062084173963)) (node (lf 1466523) (lf 9298077846437966217268) (lf 1466523) (lf 1466523)) (node (lf 8929278100447367282850) (lf 1062940781927301158) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304358887647) (lf 1071975465952673806) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1269907) (lf 7527136360068471586846) (lf 1269907) (lf 1269907)) (node (lf 8412634141899923931268) (lf 131954281152576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835899593) (lf 1130537662727225452) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391789) (lf 7969741127546529169444) (lf 3391789) (lf 3391789))) (node (node (lf 2751766537) (lf 7527172394363048755240) (lf 2751766537) (lf 2751766537)) (node (lf 62128917192777) (lf 136355548954736) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913489) (lf 91264834125832) (lf 62129856913489) (lf 62129856913489)) (node (lf 3449251) (lf 972885277557784644) (lf 3449251) (lf 3449251))) (node (node (lf 7852171315) (lf 131952938975276) (lf 7852171315) (lf 7852171315)) (node (lf 136903762043093) (lf 138004547862540) (lf 136903762043093) (lf 136903762043093)) (node (lf 136905775538359) (lf 1044925280483049484) (lf 136905775538359) (lf 136905775538359)) (lf 13423370312)))) (node (node (node (node (lf 1204357) (lf 16912769148) (lf 1204357) (lf 1204357)) (node (lf 7986405399) (lf 7896026214343152943150) (lf 7986405399) (lf 7986405399)) (node (lf 2056395) (lf 1044920335634071572) (lf 2056395) (lf 2056395)) (node (lf 66528440393833) (lf 1071984262045827084) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5704687637) (lf 131951865233436) (lf 5704687637) (lf 5704687637)) (node (lf 16980091053) (lf 7379562420672666271798) (lf 16980091053) (lf 16980091053)) (node (lf 16443547813) (lf 140754334285892) (lf 16443547813) (lf 16443547813)) (node (lf 141303956250849) (lf 9002758786880050085908) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 1368227) (lf 9298122870339612098590) (lf 1368227) (lf 1368227)) (node (lf 48933166964805) (lf 131954818023496) (lf 48933166964805) (lf 48933166964805)) (node (lf 68726792478765) (lf 91262015356936) (lf 68726792478765) (lf 68726792478765)) (node (lf 3211591) (lf 140748494864420) (lf 3211591) (lf 3211591))) (node (node (lf 11068532865973856059428) (lf 131952670539816) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 119311307415701) (lf 9372081032898448162936) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880243) (lf 1098987168514752520) (lf 16577880243) (lf 16577880243)) (node (lf 878296495940796446) (lf 8781623065464292442182) (lf 878296495940796446) (lf 878296495940796446)))) (node (node (node (lf 4630585349) (lf 7822176177757792567324) (lf 4630585349) (lf 4630585349)) (node (lf 4362526761) (lf 9371954891426951331886) (lf 4362526761) (lf 4362526761)) (node (lf 14967038111) (lf 1062934734277804054) (lf 14967038111) (lf 14967038111)) (node (lf 141303956283625) (lf 972867685371379726) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3691241495) (lf 9372062967922403770396) (lf 3691241495) (lf 3691241495)) (node (lf 12819226783) (lf 123157516910646) (lf 12819226783) (lf 12819226783)) (node (lf 15638257831) (lf 127553751547984) (lf 15638257831) (lf 15638257831)) (node (lf 3547567) (lf 9076861015148939018260) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113757855906) (lf 9150359772062875484200) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 48933703852041) (lf 139651667968076) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104127393965) (lf 972858889278226440) (lf 139104127393965) (lf 139104127393965)) (node (lf 3539297) (lf 7969885243834116915238) (lf 3539297) (lf 3539297))) (node (node (lf 131403384971431) (lf 9372062974519473537064) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804653084887) (lf 138001997414408) (lf 135804653084887) (lf 135804653084887)) (node (lf 139104933028069) (lf 1062977062656868360) (lf 139104933028069) (lf 139104933028069)) (node (lf 878307491996762156) (lf 1108015258624950352) (lf 878307491996762156) (lf 878307491996762156)))) (node (node (node (lf 4764852231) (lf 9297942725255005323292) (lf 4764852231) (lf 4764852231)) (node (lf 417835) (lf 109963242962996) (lf 417835) (lf 417835)) (node (lf 1892581) (lf 1130531060825522212) (lf 1892581) (lf 1892581)) (node (lf 141304224719085) (lf 1071964470836232206) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1543675913) (lf 8264925058224903012382) (lf 1543675913) (lf 1543675913)) (node (lf 46734412128261) (lf 8855337980866691924032) (lf 46734412128261) (lf 46734412128261)) (node (lf 66527500509225) (lf 140754334449752) (lf 66527500509225) (lf 66527500509225)) (node (lf 3178789) (lf 140747555340310) (lf 3178789) (lf 3178789))) (node (node (lf 6715398561535624495238) (lf 8264961092519480180776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535388872717) (lf 131955623329876) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735727) (lf 882795691481792520) (lf 140203907735727) (lf 140203907735727)) (node (lf 3482023) (lf 8781695105466144456742) (lf 3482023) (lf 3482023))) (node (node (lf 1974441) (lf 109962706092076) (lf 1974441) (lf 1974441)) (node (lf 6510288983) (lf 17181925384) (lf 6510288983) (lf 6510288983)) (node (lf 69827109511283) (lf 127550328258572) (lf 69827109511283) (lf 69827109511283)) (node (lf 1116999922186387510) (lf 1153052362060709992) (lf 1116999922186387510) (lf 1116999922186387510)))) (node (node (node (lf 9887797121271134789642) (lf 9150449837458353291292) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 2056347) (lf 123157382692916) (lf 2056347) (lf 2056347)) (node (lf 7047258181) (lf 1130538757541249062) (lf 7047258181) (lf 7047258181)) (node (lf 9445881521099197104318) (lf 1108015258624950286) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1302559) (lf 9371810767442782191646) (lf 1302559) (lf 1302559)) (node (lf 56630687899719) (lf 8855392024062220468288) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835670185) (lf 1130537662861443182) (lf 136904835670185) (lf 136904835670185)) (node (lf 3277113) (lf 1153012775078117412) (lf 3277113) (lf 3277113))) (node (node (lf 11342766245) (lf 8265042157312772997160) (lf 11342766245) (lf 11342766245)) (node (lf 1513271053890756680) (lf 9150548947436481200212) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1657386792527921232) (lf 1071947978161569800) (lf 1657386792527921232) (lf 1657386792527921232)) (node (lf 3391869) (lf 140750642348100) (lf 3391869) (lf 3391869))) (node (node (lf 7852171285) (lf 8855392013067104190508) (lf 7852171285) (lf 7852171285)) (node (lf 123709622493385) (lf 137999715434510) (lf 123709622493385) (lf 123709622493385)) (node (lf 136905775440087) (lf 891803990382395404) (lf 136905775440087) (lf 136905775440087)) (lf 1144024269602144328)))) (node (node (node (node (lf 1204359) (lf 1135039060579942512) (lf 1204359) (lf 1204359)) (node (lf 105015642742935) (lf 109962840309806) (lf 105015642742935) (lf 105015642742935)) (node (lf 794701) (lf 1130534358286712852) (lf 794701) (lf 794701)) (node (lf 8121147497) (lf 747678904554258446) (lf 8121147497) (lf 8121147497))) (node (node (lf 117110136283283) (lf 8265096193911231774748) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362592287) (lf 8855301946572114755638) (lf 4362592287) (lf 4362592287)) (node (lf 7986815079) (lf 1130522267014070342) (lf 7986815079) (lf 7986815079)) (node (lf 9482770506747171700928) (lf 8560172037099036901396) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 29140078370853) (lf 9371954882630858309662) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874311) (lf 8855392028460266979400) (lf 57729796874311) (lf 57729796874311)) (node (lf 68726792233005) (lf 118753161494536) (lf 68726792233005) (lf 68726792233005)) (node (lf 3342663) (lf 8707908128071660404772) (lf 3342663) (lf 3342663))) (node (node (lf 15906218149) (lf 8855392010868080934952) (lf 15906218149) (lf 15906218149)) (node (lf 972894631594852500) (lf 16844439560) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 68727597867093) (lf 127550328799240) (lf 68727597867093) (lf 68727597867093)) (node (lf 1080971123556745246) (lf 1153049061244076102) (lf 1080971123556745246) (lf 1080971123556745246)))) (node (node (node (lf 4630683653) (lf 7084324429206577840156) (lf 4630683653) (lf 4630683653)) (node (lf 991287) (lf 100067638165556) (lf 991287) (lf 991287)) (node (lf 193520556769360) (lf 1130538756467507222) (lf 193520556769360) (lf 193520556769360)) (node (lf 9445854497302812360920) (lf 1098968476816801806) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 100615985488019) (lf 7822176178857304195102) (lf 100615985488019) (lf 100615985488019)) (node (lf 1581121) (lf 9371900852629469298742) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 138004682096720) (lf 16577781959) (lf 16577781959)) (node (lf 3293449) (lf 7969732112650693017622) (lf 3293449) (lf 3293449))) (node (node (lf 1368103) (lf 7084360464600666636328) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 9298113888429124780108) (lf 128106595147973) (lf 128106595147973)) (node (lf 9298240007368015970476) (lf 1107966880112607240) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3342691) (lf 972868784883367974) (lf 3342691) (lf 3342691))) (node (node (lf 1433769) (lf 7379508371979579588652) (lf 1433769) (lf 1433769)) (node (lf 135804116066455) (lf 138003205521416) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641205941) (lf 1071986461069115400) (lf 136905641205941) (lf 136905641205941)) (node (lf 1080971124496269356) (lf 8781695132953935151192) (lf 1080971124496269356) (lf 1080971124496269356)))) (node (node (node (lf 11208417415) (lf 7527082315773431414812) (lf 11208417415) (lf 11208417415)) (node (lf 1548459) (lf 8855337974269622157364) (lf 1548459) (lf 1548459)) (node (lf 1876131) (lf 140748495478820) (lf 1876131) (lf 1876131)) (node (lf 1153060609606975676) (lf 1071965570347876366) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 5972877321) (lf 98966650126366) (lf 5972877321) (lf 5972877321)) (node (lf 97926681115943859833552900) (lf 7822338327135587500096) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 108807751456828358694338600) (lf 1130534363923857512) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309861) (lf 1153040261929697302) (lf 3309861) (lf 3309861))) (node (node (lf 8486322024707295297670) (lf 7527136365566029725736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129756131049668) (lf 131955757547606) (lf 129756131049668) (lf 129756131049668)) (node (lf 9372026984762366017710) (lf 1044925280483049480) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3277173) (lf 9076870032243798425638) (lf 3277173) (lf 3277173))) (node (node (lf 3691421747) (lf 9298059827641410191404) (lf 3691421747) (lf 3691421747)) (node (lf 6510288981) (lf 137999715434508) (lf 6510288981) (lf 6510288981)) (node (lf 66528440148023) (lf 882786895388639244) (lf 66528440148023) (lf 66528440148023)) (node (lf 13087801408) (lf 9076870070726705397868) (lf 13087801408) (lf 13087801408)))) (node (node (node (lf 1215997189164187654) (lf 9150485866255372320796) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 4362575901) (lf 139650057355316) (lf 4362575901) (lf 4362575901)) (node (lf 7315693605) (lf 107762542051396) (lf 7315693605) (lf 7315693605)) (node (lf 141304359002337) (lf 7969669061156398088212) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 999903581552459926) (lf 7822338308443889827870) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 98531217821732469624815622) (lf 8855401031261475225664) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150634525732254580904) (lf 140754334679156) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3350935) (lf 891802891542118436) (lf 3350935) (lf 3350935))) (node (node (lf 127554691580068) (lf 9371846801737359360040) (lf 127554691580068) (lf 127554691580068)) (node (lf 14295916691) (lf 9150666041026793046100) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363561) (lf 891820483057057800) (lf 141303419363561) (lf 141303419363561)) (node (lf 3441023) (lf 1153040265016705092) (lf 3441023) (lf 3441023))) (node (node (lf 134702322573461) (lf 8265105209906579554348) (lf 134702322573461) (lf 134702322573461)) (node (lf 1008925627905638600) (lf 138004279394318) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 140204310421687) (lf 972885277557686284) (lf 140204310421687) (lf 140204310421687)) (lf 954875284275494988)))) (node (node (node (node (lf 1597579) (lf 7822131141761518780444) (lf 1597579) (lf 1597579)) (node (lf 1107989974220161190) (lf 117659421818926) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1024085) (lf 140754333892628) (lf 1024085) (lf 1024085)) (node (lf 8121131097) (lf 82468740972558) (lf 8121131097) (lf 8121131097))) (node (node (lf 117110136283269) (lf 9298122869240100470812) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228243487) (lf 9150485880549023481910) (lf 4228243487) (lf 4228243487)) (node (lf 7449927751) (lf 1130533262130511942) (lf 7449927751) (lf 7449927751)) (node (lf 9482761497348356702400) (lf 972858889278717972) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 88255274414891845003001860) (lf 7084324435803647606824) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259986953) (lf 9150666034429723279432) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307900154029) (lf 134148203331592) (lf 130307900154029) (lf 130307900154029)) (node (lf 3293521) (lf 9076861023945032040484) (lf 3293521) (lf 3293521))) (node (node (lf 25841409253391) (lf 8265105207707556298792) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761367) (lf 137998775795720) (lf 1761367) (lf 1761367)) (node (lf 112434528969722038816768052) (lf 135247849717768) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 11275624488) (lf 1044953867785797712) (lf 11275624488) (lf 11275624488)))) (node (node (node (lf 13221798021) (lf 8264916049926136627228) (lf 13221798021) (lf 13221798021)) (node (lf 434217) (lf 7379562419573154644020) (lf 434217) (lf 434217)) (node (lf 140752589668568) (lf 1130511269615927332) (lf 140752589668568) (lf 140752589668568)) (node (lf 1153058410315186392) (lf 91264834125838) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 118208171532423) (lf 9297915704756752678942) (lf 118208171532423) (lf 118208171532423)) (node (lf 565315) (lf 9371954895824997842998) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 17181925456) (lf 1908841) (lf 1908841)) (node (lf 3211535) (lf 8707745990788493377558) (lf 3211535) (lf 3211535))) (node (node (lf 88859811120685952352403462) (lf 8264952085320225423400) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118760746303684) (lf 9298167931624653324364) (lf 118760746303684) (lf 118760746303684)) (node (lf 69826572574827) (lf 891795194289242120) (lf 69826572574827) (lf 69826572574827)) (node (lf 3342697) (lf 1098969576328790054) (lf 3342697) (lf 3342697))) (node (node (lf 12953428137) (lf 9150404810258172526636) (lf 12953428137) (lf 12953428137)) (node (lf 9076770979996205891734) (lf 138004547862536) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664330421) (lf 1108016358136594440) (lf 139104664330421) (lf 139104664330421)) (node (lf 900818892459933748) (lf 9076861052532334362712) (lf 900818892459933748) (lf 900818892459933748)))) (node (node (node (lf 2751537157) (lf 8264961085922410414108) (lf 2751537157) (lf 2751537157)) (node (lf 1564843) (lf 112162266251316) (lf 1564843) (lf 1564843)) (node (lf 1892515) (lf 137999850012710) (lf 1892515) (lf 1892515)) (node (lf 210015244697662) (lf 127550328799246) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 729097) (lf 100066161770526) (lf 729097) (lf 729097)) (node (lf 125908377247941) (lf 9371864829330008408128) (lf 125908377247941) (lf 125908377247941)) (node (lf 132506789404873) (lf 140754334580840) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227943) (lf 1153052356557783062) (lf 3227943) (lf 3227943))) (node (node (lf 57727112241189) (lf 8265006128515753967656) (lf 57727112241189) (lf 57727112241189)) (node (lf 15839371460) (lf 131956428636256) (lf 15839371460) (lf 15839371460)) (node (lf 1144045712696983726) (lf 1107975676205760520) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3252619) (lf 7969885260326791331908) (lf 3252619) (lf 3252619))) (node (node (lf 12282388627) (lf 9371864818334892130348) (lf 12282388627) (lf 12282388627)) (node (lf 8120967257) (lf 118757658394636) (lf 8120967257) (lf 8120967257)) (node (lf 69826975031351) (lf 747687700647411724) (lf 69826975031351) (lf 69826975031351)) (node (lf 1135012670153392192) (lf 1153056760375722092) (lf 1135012670153392192) (lf 1135012670153392192)))) (node (node (node (lf 14161191059) (lf 7896125283639350624284) (lf 14161191059) (lf 14161191059)) (node (lf 8389107757) (lf 8265105214304626065460) (lf 8389107757) (lf 8389107757)) (node (lf 15906709733) (lf 1044942876092203076) (lf 15906709733) (lf 15906709733)) (node (lf 141304358969537) (lf 7305649324896429572116) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1843359) (lf 116558836432926) (lf 1843359) (lf 1843359)) (node (lf 127008023044231) (lf 9298239982621621616704) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449976939) (lf 90162369495048) (lf 7449976939) (lf 7449976939)) (node (lf 3522881) (lf 9002902910864219226148) (lf 3522881) (lf 3522881))) (node (node (lf 11611234443) (lf 8265060171711282511912) (lf 11611234443) (lf 11611234443)) (node (lf 1744981) (lf 8855446079352376918102) (lf 1744981) (lf 1744981)) (node (lf 16175177961) (lf 1062957271447273480) (lf 16175177961) (lf 16175177961)) (node (lf 810737553593761820) (lf 1153051260133146692) (lf 810737553593761820) (lf 810737553593761820))) (node (node (lf 846776247694688404) (lf 9298167914032467279916) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1117015867454554312) (lf 698140415546802196) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 135805189939383) (lf 1071965570347876364) (lf 135805189939383) (lf 135805189939383)) (lf 14362632278))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 16107724912) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1499191) (lf 7379517380278345973806) (lf 1499191) (lf 1499191)) (node (lf 1728715) (lf 1130512368053829652) (lf 1728715) (lf 1728715)) (node (lf 9372063017957162926262) (lf 1062968266563715084) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 46731190509587) (lf 116558702215196) (lf 46731190509587) (lf 46731190509587)) (node (lf 12685058205) (lf 9372026952319524274228) (lf 12685058205) (lf 12685058205)) (node (lf 15906676933) (lf 1130537660042870852) (lf 15906676933) (lf 15906676933)) (node (lf 141304224686305) (lf 7231871355800711905300) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 303139) (lf 139648580960286) (lf 303139) (lf 303139)) (node (lf 1035945575395639430) (lf 116561655005256) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9224444023324234301610) (lf 17179967496) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293509) (lf 1071946878650286116) (lf 3293509) (lf 3293509))) (node (node (lf 8633859947400709554314) (lf 116559507521576) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12544308436063486509076) (lf 9298240000213807661152) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7986913395) (lf 1044943972181000200) (lf 7986913395) (lf 7986913395)) (node (lf 13087506460) (lf 140750776565830) (lf 13087506460) (lf 13087506460)))) (node (node (node (lf 872488965) (lf 7084306414808068325404) (lf 872488965) (lf 872488965)) (node (lf 4362526773) (lf 9298122879135705120814) (lf 4362526773) (lf 4362526773)) (node (lf 15101321431) (lf 137998776270870) (lf 15101321431) (lf 15101321431)) (node (lf 141303956300009) (lf 882795691481792526) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 7822230220957683957892) (lf 9371954881531346681884) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819292335) (lf 9371864823832450269238) (lf 12819292335) (lf 12819292335)) (node (lf 16040927463) (lf 140754334302278) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 8781623037976501747732) (lf 3350935) (lf 3350935))) (node (node (lf 99517413499013) (lf 7895981175048344272936) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166948361) (lf 131955086458956) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104127590605) (lf 882786895388639240) (lf 139104127590605) (lf 139104127590605)) (node (lf 3375457) (lf 7969876236634862157862) (lf 3375457) (lf 3375457))) (node (node (lf 16040452267) (lf 9150593959243499175976) (lf 16040452267) (lf 16040452267)) (node (lf 1540279456911376406) (lf 107762541953032) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 139104664576213) (lf 1098997064119549960) (lf 139104664576213) (lf 139104664576213)) (node (lf 1116985077504344104) (lf 1071984262045827152) (lf 1116985077504344104) (lf 1116985077504344104)))) (node (node (node (lf 2617319431) (lf 95667980976156) (lf 2617319431) (lf 2617319431)) (node (lf 991273) (lf 9150449850652492824628) (lf 991273) (lf 991273)) (node (lf 876611) (lf 972867689868099620) (lf 876611) (lf 876611)) (node (lf 2056427) (lf 891820483057057806) (lf 2056427) (lf 2056427))) (node (node (lf 963870386419851410) (lf 8855211861385427648542) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1728707) (lf 7527172407557188288576) (lf 1728707) (lf 1728707)) (node (lf 66528037642313) (lf 1130534362850115672) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408159) (lf 1062931982679932950) (lf 3408159) (lf 3408159))) (node (node (lf 127005875364007) (lf 7527091329569755938856) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980235) (lf 9372081008709192351820) (lf 13758980235) (lf 13758980235)) (node (lf 132507192090799) (lf 1098960780235292680) (lf 132507192090799) (lf 132507192090799)) (node (lf 3375473) (lf 9076770953051996094502) (lf 3375473) (lf 3375473))) (node (node (lf 1974445) (lf 8855301941074556616748) (lf 1974445) (lf 1974445)) (node (lf 66526426882133) (lf 135250333057032) (lf 66526426882133) (lf 66526426882133)) (node (lf 9298262528114529304756) (lf 91262015356940) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 12215148598) (lf 1153055659521900632) (lf 12215148598) (lf 12215148598)))) (node (node (node (lf 42334217805837) (lf 105563585773596) (lf 42334217805837) (lf 42334217805837)) (node (lf 2056371) (lf 9371864822732938641460) (lf 2056371) (lf 2056371)) (node (lf 1876069) (lf 1130533259983028262) (lf 1876069) (lf 1876069)) (node (lf 9445881521099734106334) (lf 140751984590862) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1269899) (lf 105563719991326) (lf 1269899) (lf 1269899)) (node (lf 8412670170696942895236) (lf 136352327729216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835899561) (lf 1108015261108060268) (lf 136904835899561) (lf 136904835899561)) (node (lf 3457325) (lf 8560036937906308562980) (lf 3457325) (lf 3457325))) (node (node (lf 7046766629) (lf 109962437656616) (lf 7046766629) (lf 7046766629)) (node (lf 12396716473473078755400) (lf 138555109113976) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129722695761) (lf 972868784883023880) (lf 62129722695761) (lf 62129722695761)) (node (lf 3187075) (lf 1044942872669454404) (lf 3187075) (lf 3187075))) (node (node (lf 4094074917) (lf 136350985551916) (lf 4094074917) (lf 4094074917)) (node (lf 123709622509769) (lf 138004682096652) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204444672231) (lf 1062939679260966924) (lf 140204444672231) (lf 140204444672231)) (lf 1080973874818842696)))) (node (node (node (node (lf 1335429) (lf 17046986878) (lf 1335429) (lf 1335429)) (node (lf 65424633159703) (lf 9150404811357684154414) (lf 65424633159703) (lf 65424633159703)) (node (lf 1663131) (lf 1130531059751780372) (lf 1663131) (lf 1663131)) (node (lf 66528440393817) (lf 140753058463756) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 46732801187861) (lf 136349911810076) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091037) (lf 105565330604086) (lf 16980091037) (lf 16980091037)) (node (lf 15369543845) (lf 108862053679174) (lf 15369543845) (lf 15369543845)) (node (lf 141303956250817) (lf 9076545763175022510100) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 1400995) (lf 9371909846634584522782) (lf 1400995) (lf 1400995)) (node (lf 57729259987013) (lf 136352864600136) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930637) (lf 107756703039496) (lf 68727060930637) (lf 68727060930637)) (node (lf 3227975) (lf 8560262117887677497380) (lf 3227975) (lf 3227975))) (node (node (lf 11611234469) (lf 136350717116456) (lf 11611234469) (lf 11611234469)) (node (lf 134704738771093) (lf 10401972232) (lf 134704738771093) (lf 134704738771093)) (node (lf 16309182643) (lf 1107994367903711240) (lf 16309182643) (lf 16309182643)) (node (lf 864780749256523806) (lf 1153040265150922822) (lf 864780749256523806) (lf 864780749256523806)))) (node (node (node (lf 2483134469) (lf 7895963154052764991516) (lf 2483134469) (lf 2483134469)) (node (lf 532535) (lf 7084369478396991160372) (lf 532535) (lf 532535)) (node (lf 17114587295) (lf 1130533258909286422) (lf 17114587295) (lf 17114587295)) (node (lf 141303956283609) (lf 1044925280483049486) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5838725143) (lf 6715371534432717832222) (lf 5838725143) (lf 5838725143)) (node (lf 17114325167) (lf 131953610063926) (lf 17114325167) (lf 17114325167)) (node (lf 16577847527) (lf 138004279394384) (lf 16577847527) (lf 16577847527)) (node (lf 3178761) (lf 9076870022348193775636) (lf 3178761) (lf 3178761))) (node (node (lf 8412490009117514285188) (lf 9297933724652820332584) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874249) (lf 7896161338824648720460) (lf 57729796874249) (lf 57729796874249)) (node (lf 9298240007368016167116) (lf 1044916484389896200) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3162467) (lf 8781541983078813581350) (lf 3162467) (lf 3162467))) (node (node (lf 1071961176664260774) (lf 9372080988917983051816) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804250415303) (lf 10402529288) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104933028053) (lf 1071984262045827080) (lf 139104933028053) (lf 139104933028053)) (node (lf 900827139401121836) (lf 140753326932048) (lf 900827139401121836) (lf 900827139401121836)))) (node (node (node (lf 2617434119) (lf 9371729701549977747484) (lf 2617434119) (lf 2617434119)) (node (lf 1414164371881738282) (lf 7822320306140008218676) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1925349) (lf 1062939682415673380) (lf 1925349) (lf 1925349)) (node (lf 139104664527037) (lf 108857020432398) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 188437) (lf 9150368773764572102686) (lf 188437) (lf 188437)) (node (lf 97926090784102505085681668) (lf 9150485886046581620800) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108807751488355205487820872) (lf 1062977065811017832) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3195173) (lf 8560262110191096102934) (lf 3195173) (lf 3195173))) (node (node (lf 8486322024707362447522) (lf 8855256902879259574312) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59928820162573) (lf 136353669906516) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203773485231) (lf 891802890870751240) (lf 140203773485231) (lf 140203773485231)) (node (lf 3178869) (lf 1153049059096592422) (lf 3178869) (lf 3178869))) (node (node (lf 1974465) (lf 7822320301741961707564) (lf 1974465) (lf 1974465)) (node (lf 5973401673) (lf 16844439564) (lf 5973401673) (lf 5973401673)) (node (lf 66528440377431) (lf 675621309442588684) (lf 66528440377431) (lf 66528440377431)) (node (lf 900825489529700416) (lf 9076897090125446414440) (lf 900825489529700416) (lf 900825489529700416)))) (node (node (node (lf 9887797121271134789636) (lf 9298023790048298139676) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 9224227824150015983770) (lf 131953475846196) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047258149) (lf 140754334040102) (lf 7047258149) (lf 7047258149)) (node (lf 9408965512754617893054) (lf 1108016358136594446) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 157234323775510) (lf 109961766567966) (lf 157234323775510) (lf 157234323775510)) (node (lf 12027736550504451858498) (lf 9150539929242110165056) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 9150666052579048063176) (lf 1130538762373087342) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359035) (lf 882795692287361060) (lf 3359035) (lf 3359035))) (node (node (lf 128104447402149) (lf 8855337967672552390696) (lf 128104447402149) (lf 128104447402149)) (node (lf 12396716473473078755400) (lf 9298122900026426048596) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192107241) (lf 1098969576328445960) (lf 132507192107241) (lf 132507192107241)) (node (lf 3416479) (lf 8560262135479863541828) (lf 3416479) (lf 3416479))) (node (node (lf 64324987297813) (lf 9150539918246993887276) (lf 64324987297813) (lf 64324987297813)) (node (lf 136904298930389) (lf 138001863180302) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905775440055) (lf 91264834125836) (lf 136905775440055) (lf 136905775440055)) (lf 13690830883)))) (node (node (node (node (lf 1335431) (lf 6198817663272125448220) (lf 1335431) (lf 1335431)) (node (lf 135802505322647) (lf 112161863598126) (lf 135802505322647) (lf 135802505322647)) (node (lf 1024097) (lf 1130537656821645332) (lf 1024097) (lf 1024097)) (node (lf 8121147481) (lf 1044916484389896206) (lf 8121147481) (lf 8121147481))) (node (node (lf 99516339626117) (lf 9298113862040845713436) (lf 99516339626117) (lf 99516339626117)) (node (lf 8523358271) (lf 9150449851752004452406) (lf 8523358271) (lf 8523358271)) (node (lf 7047274567) (lf 1044943975603830854) (lf 7047274567) (lf 7047274567)) (node (lf 9482770506747171569856) (lf 8707745989688981749780) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 88253503491431971867082756) (lf 9298239963929923944478) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535120453641) (lf 9150539933640156676168) (lf 44535120453641) (lf 44535120453641)) (node (lf 110016382146554406048989228) (lf 127550328258568) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3178833) (lf 8781695104366632828964) (lf 3178833) (lf 3178833))) (node (node (lf 15906349229) (lf 9150539916047970631720) (lf 15906349229) (lf 15906349229)) (node (lf 1098997070630109332) (lf 85222083428360) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 68727329300533) (lf 129749620490248) (lf 68727329300533) (lf 68727329300533)) (node (lf 900827139132686376) (lf 9076861042636729712710) (lf 900827139132686376) (lf 900827139132686376)))) (node (node (node (lf 4630814725) (lf 7527046286976412385308) (lf 4630814725) (lf 4630814725)) (node (lf 4362510377) (lf 8855256909476329340980) (lf 4362510377) (lf 4362510377)) (node (lf 15101321433) (lf 140754333909014) (lf 15101321433) (lf 15101321433)) (node (lf 1153058410315284712) (lf 140748494503950) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 118208171532435) (lf 7895963155152276619294) (lf 118208171532435) (lf 118208171532435)) (node (lf 175926223028284) (lf 9371909859828724056118) (lf 175926223028284) (lf 175926223028284)) (node (lf 16577781927) (lf 138005084799056) (lf 16577781927) (lf 16577781927)) (node (lf 3326217) (lf 9002749780780306956310) (lf 3326217) (lf 3326217))) (node (node (lf 88858040197222780681601030) (lf 7379508369780556333096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107668906183) (lf 9371900864724097204300) (lf 128107668906183) (lf 128107668906183)) (node (lf 9298226494919463764140) (lf 140747420631048) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3178857) (lf 1044926379995037734) (lf 3178857) (lf 3178857))) (node (node (lf 16174669993) (lf 9150395803058917769260) (lf 16174669993) (lf 16174669993)) (node (lf 9076798002144061571270) (lf 127553751547912) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641074869) (lf 1108015258624950280) (lf 136905641074869) (lf 136905641074869)) (node (lf 1135014320024813612) (lf 9003056061838852423768) (lf 1135014320024813612) (lf 1135014320024813612)))) (node (node (node (lf 13355901063) (lf 98966515908636) (lf 13355901063) (lf 13355901063)) (node (lf 1548443) (lf 9150485879449511854132) (lf 1548443) (lf 1548443)) (node (lf 1925351) (lf 140754334023716) (lf 1925351) (lf 1925351)) (node (lf 1153060609606910140) (lf 1107994367903711246) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 729111) (lf 9150395795362336374814) (lf 729111) (lf 729111)) (node (lf 117111747322053) (lf 7896125303430559924288) (lf 117111747322053) (lf 117111747322053)) (node (lf 108807751488355205487591464) (lf 1130537662458789992) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3326245) (lf 1153049058022850582) (lf 3326245) (lf 3326245))) (node (node (lf 1384489) (lf 105564391079976) (lf 1384489) (lf 1384489)) (node (lf 13758972100) (lf 136353804124246) (lf 13758972100) (lf 13758972100)) (node (lf 1080995317913796782) (lf 1062939679260966920) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3309941) (lf 1153052357631524902) (lf 3309941) (lf 3309941))) (node (node (lf 12282405043) (lf 112161729380396) (lf 12282405043) (lf 12282405043)) (node (lf 5973385289) (lf 138001863180300) (lf 5973385289) (lf 5973385289)) (node (lf 69826975260759) (lf 891794094777597964) (lf 69826975260759) (lf 69826975260759)) (node (lf 954868685058244672) (lf 1153052362329145452) (lf 954868685058244672) (lf 954868685058244672)))) (node (node (node (lf 1543675923) (lf 9298059818845317169180) (lf 1543675923) (lf 1543675923)) (node (lf 8389140541) (lf 8855392017465150701620) (lf 8389140541) (lf 8389140541)) (node (lf 7852564549) (lf 138001863278660) (lf 7852564549) (lf 7852564549)) (node (lf 141304359002305) (lf 1153003977911222292) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1302685) (lf 8855355976573503766558) (lf 1302685) (lf 1302685)) (node (lf 127008023060679) (lf 9150548936441364922432) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052579047833768) (lf 140754334695542) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3375425) (lf 7969885242734605287460) (lf 3375425) (lf 3375425))) (node (node (lf 1400875) (lf 112161460944936) (lf 1400875) (lf 1400875)) (node (lf 16309215443) (lf 9298239993616737894484) (lf 16309215443) (lf 16309215443)) (node (lf 16175194345) (lf 107757508788232) (lf 16175194345) (lf 16175194345)) (node (lf 3506559) (lf 1153049061109858372) (lf 3506559) (lf 3506559))) (node (node (lf 103915996881045) (lf 8855401020266358947884) (lf 103915996881045) (lf 103915996881045)) (node (lf 1117015867454570708) (lf 129752774836238) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 140204310323415) (lf 108857020432396) (lf 140204310323415) (lf 140204310323415)) (lf 1080976073842098252)))) (node (node (node (node (lf 1335443) (lf 8264852999531353325596) (lf 1335443) (lf 1335443)) (node (lf 1107989974220161174) (lf 123156980039726) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 696349) (lf 1130493676490096662) (lf 696349) (lf 696349)) (node (lf 8121032793) (lf 972859988789870606) (lf 8121032793) (lf 8121032793))) (node (node (lf 810733704834072708) (lf 9371909845535072895004) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8523341871) (lf 9371846809433940754486) (lf 8523341871) (lf 8523341871)) (node (lf 7449927719) (lf 1130534361642156102) (lf 7449927719) (lf 7449927719)) (node (lf 3187075) (lf 1044916484390387732) (lf 3187075) (lf 3187075))) (node (node (lf 88255274414894044026257412) (lf 7379472340983537303592) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933703852101) (lf 9372062992111659581512) (lf 48933703852101) (lf 48933703852101)) (node (lf 139104396091621) (lf 17179983880) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391829) (lf 1153051257985663012) (lf 3391829) (lf 3391829))) (node (node (lf 34637770711055) (lf 8855401018067335692328) (lf 34637770711055) (lf 34637770711055)) (node (lf 65426915254343) (lf 90170355646472) (lf 65426915254343) (lf 65426915254343)) (node (lf 112434676557187076642734132) (lf 17180524552) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 13087604776) (lf 1062968266563715152) (lf 13087604776) (lf 13087604776)))) (node (node (node (lf 107763146588293) (lf 8855211860285916020764) (lf 107763146588293) (lf 107763146588293)) (node (lf 991285) (lf 7527136372163099492404) (lf 991285) (lf 991285)) (node (lf 843877) (lf 891802896575283236) (lf 843877) (lf 843877)) (node (lf 1153058410180968664) (lf 1044926379994693646) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 118209782210711) (lf 6715389548831227346974) (lf 118209782210711) (lf 118209782210711)) (node (lf 581699) (lf 9150666024534118629430) (lf 581699) (lf 581699)) (node (lf 62129454243881) (lf 1044953871208480856) (lf 62129454243881) (lf 62129454243881)) (node (lf 3244303) (lf 8781532967083465801750) (lf 3244303) (lf 3244303))) (node (node (lf 100617059377319) (lf 8855247895680004816936) (lf 100617059377319) (lf 100617059377319)) (node (lf 127556839325892) (lf 9298239989218691383372) (lf 127556839325892) (lf 127556839325892)) (node (lf 69826572574767) (lf 82468740972552) (lf 69826572574767) (lf 69826572574767)) (node (lf 3195245) (lf 140748629082150) (lf 3195245) (lf 3195245))) (node (node (lf 1417385) (lf 9297978762848117375020) (lf 1417385) (lf 1417385)) (node (lf 9076798002144061472918) (lf 130852286480392) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9298276040563618513108) (lf 140753461166088) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 12080930868) (lf 1153051261475323992) (lf 12080930868) (lf 12080930868)))) (node (node (node (lf 4899282953) (lf 9297978754052024352796) (lf 4899282953) (lf 4899282953)) (node (lf 1564827) (lf 7822338320538517733428) (lf 1564827) (lf 1564827)) (node (lf 1990891) (lf 1130522264866586662) (lf 1990891) (lf 1990891)) (node (lf 210015244632126) (lf 135247849717774) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 1261056275651919880) (lf 8264961087021922041886) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 117111747289221) (lf 116561118134336) (lf 117111747289221) (lf 117111747289221)) (node (lf 136904835915977) (lf 1071986464089030764) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260711) (lf 7231871364596804927524) (lf 3260711) (lf 3260711))) (node (node (lf 2751782921) (lf 8855301938875533361192) (lf 2751782921) (lf 2751782921)) (node (lf 53331750395977) (lf 136354475212896) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974385) (lf 140748494503944) (lf 1974385) (lf 1974385)) (node (lf 3277175) (lf 8560181070686570725444) (lf 3277175) (lf 3277175))) (node (node (lf 16308953267) (lf 116559775957036) (lf 16308953267) (lf 16308953267)) (node (lf 8120901705) (lf 138003205521420) (lf 8120901705) (lf 8120901705)) (node (lf 113038991888536552793096246) (lf 882795691481792524) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (node (lf 918844288233209928) (lf 9076897093423981297774) (lf 918844288233209928) (lf 918844288233209928)))) (node (node (node (lf 12013723795) (lf 8265060165114212745244) (lf 12013723795) (lf 12013723795)) (node (lf 8389107741) (lf 9150548929844295155764) (lf 8389107741) (lf 8389107741)) (node (lf 16443580645) (lf 1130531062973005892) (lf 16443580645) (lf 16443580645)) (node (lf 141304358904001) (lf 738671708118220820) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1581213) (lf 123155906297886) (lf 1581213) (lf 1581213)) (node (lf 1035945575462789314) (lf 9298276011418640646208) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040960235) (lf 108856348868616) (lf 16040960235) (lf 16040960235)) (node (lf 3178821) (lf 1153030367264423972) (lf 3178821) (lf 3178821))) (node (node (lf 15772000427) (lf 8855355982071061905448) (lf 15772000427) (lf 15772000427)) (node (lf 64327403610181) (lf 9298167937122211463254) (lf 64327403610181) (lf 64327403610181)) (node (lf 17248952557) (lf 1098986069003108360) (lf 17248952557) (lf 17248952557)) (node (lf 864780749122306076) (lf 972886377069412422) (lf 864780749122306076) (lf 864780749122306076))) (node (node (lf 1098981675319574692) (lf 9372026947921477763116) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1827027) (lf 1130485979774369812) (lf 1827027) (lf 1827027)) (node (lf 9372063017957968363734) (lf 1098987168514752524) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 14362894422))))))
set_option maxRecDepth 524288 in
private def p25748 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c0c88380cca217060c1374303866a0c0a843d0870e01442601690daa20f436425582c3066e0c0a066cf051e063bd406690d8a20700ec88151058212129409d40cd8092176c03086b70dea1c5415f80cd1e16128417a839d21d243fe3198f0ca1d301242ed80610d621da438082bf01b239fc87490fb86fa0e341698eee819b033477190ef095a043410c84fb82e2054a066c0490bb6018435a87250dc21adc37a8715057e042425280cd1e16432409d8eb3040e13ea2edc025005a00a488244fb9e16129408482bf188a1ac435b86b50ed21bd439287310e2a1b8417a813b02720e742ed819b018e112c27d84fd1e0e129c2ab855d0aea0ac4217866a819b129408480490c5643fc75980cd0d6a43ec39282070dc204ea066c061019a009401691059cfe3bbc1c682c10902440e19c82e6a1ff129408480492206081c09d90ff0db1440e1d980d9019201ec73f50fb8952129408482bf0d621adc35a90fb0ed21bd439285770e621c543708f07220213f42c2844aa2030afc08484a502760bd4103839d0c0943ee2528109057e1ac435b86b50ed21bd439287310e2a1b8417a8139073a066c87d86048e173bd478080491e1643e438590ff8ece1abc87350fd8e2643b409c50fb88be16142ab844b09fa3c1a87cc2bf09420e7c17a50f7835640fa867d0cf0dc543d6004801909160e2c17350e9a1d20fda879c72b0e1943c602b90ef81a63aca876c7250dc143ae2008354a1d310ec78650e7a1960182872c46909a9438e257860908be1572870c4d521bf41ac39b50dd88be16fa86dc2bd08ee0dfc16950d981ba3c021dfc6010a9e11921dec3bd07fe0efa80ec0592039435e1b883baa1ab16242458464a1a70e04169472f85821cba868c20f05fd433e37a873d09a14336184833309aa11b477750cb8056009c6f150c989420e9417a42238e4a1ad2110c22104b6088a82fc10720bd0bfe08482fea18f042410581610276421426b407380e6431636e90c38eba1afa860c3b1060942fe00480c485ff1264027813a840b0b0c17f4203840a094c10150bd854242ee32e90b99fe203ba391c0590e45032e1d782fe818f032c00a80c6a16f17ac82145c9848e090452345c380f6027a29cc5c908a2170a29ac539089e14d23a6c25904a219d433646e78e9a1b9a85ac49709a942ce247813287130e2420850b18b121702857c58909161702856c2a7043542ae03d80c4a1531bd439e50a7890e4022852c7670e16425a08dc107005e062c08d50a381360802303c6430c821a5a301c60308b2181a3bac4b702a91bae3ba87650dd5428630085ff04320ee21b9c3730b211d463b48750a13f043c0be8022a1030124840509d841604ea84dc01708c942662529097857e0bca7e2c61b0c3e3f1284ac2bf00a60bd2849c6d30eab1d143aa509183ae09ba847c03b0141423608684b308c9422e2ad86ae875702041d5837aa1130184367c6cf210f1da435850858ab61cda38ec7250e39420e8358716a1030afc179907f80c21c2c3b386aea0fb0cbc18a8baca0f707a460b458b88ca19142c58410a0f30afc08486d90e1604ec2ea82f4a0ef0ce42775075894e13c2839c235048a2a32838c2770c9541be15e82d0a0db0afc177506b8ece1c2a834c40f06ad419e1058944a0cb041c08d5063857a11b419082d0a0c31aec368505f83d211bc019811ca0bb11b419284d4a0b716f432a505980f6028282bc42f056219b282ac2d706ad414e321842b0bf619aa828c299015a03ba2d3c5b90b4e1192827c6410b5e1962351c2a50cd9195e1d486a90d9102a632086550cae162424284648147028c00680a88d4300ec1714007800e1a8c350430780ae0c1a826c6430bc219ac1ff8590a0973fbc39346c38eca1b0a183c2c3076a12d41835049855e19ba823c48105c14116237811aa0870aac3345041871e0fda81fc10d095a05c40a8503d88fe13c281dc5b70c7540e60eb821ca06f00ec052503587220292813c0e1204d40ce03d80c88cdf190c33746ed8e8a1bb2818c2c1021600f4011475786e210423a1c7670e851a963528756a05f40a439c502d891e00f4172502b8e4a1c1a814c7690d9d1b5e25590248d4f1a9c36b406581ce0192813c41104b203aa180c2c3060140961618302a03b0b0c81246c5a03a1b12812c4b90605408e25b8152a04304340aa407f80fe030a80fc07b018540763b98726812702640498022a0370b0c1835019858612e41835017821a12e40aa501586e20e6235dc75d0d751d063ae8740a0270a24808c6410cad1cae3b487008e4712e40a946e58ede1b92390c72b0e451aa63548720a01f1c1c39286d4a01b13b41a146698c8619a2805c7010ed21ce2804c4ff0a611d1e3a3856aa00f12a427744f9889a180227bc4f7089a13e23b8c45908be154a3a5c44d089e154a3a3c7710ee61d1a1cdc09d05be0e6a355c6ab0e9540161128263035d400e087811104dd400636c87670dfd3ffe320828d0a5a19624eac27704e627527fec2c5058e10427fdc1d71ff305ec142826e8e5f122c17346fd8d9a156e3b386d88ab3156422b855a8d5b1ab437e469f8d3e1cbc22546e98ee61ba27fbc371072d1db63b7876c9feb1bdc7f9c7730d893fc63bb86cb8e561b2a7f7c7730ee13fb615b8feb8ee21dcc37b4fe9852a03ba7f3c34506a93f965b283631651) (q (ReplayFast.packedGroup 6 0x1a8e32186a2a0470b04823408381ca020a2c8c6450b21061e08781868ccf190c333466b8c8619aa336c6430cd905460868150829f04340a740eb81c203aa099c10b026504c60858130825b042c096412f821604ba0a6c10d02990b8e16082e285d30b0417445078c8e141a32ac6410ca9194e32086528ca31904328430585860c121bdc2c706f503d607180f48cb3190432c42e585820b92170c2c105c10b9e02a82e69e0712d478150178556414a7fdc64320ad3c3602c90169e170b048164f0984c6097410e47758046116c0a842ef892e0afc87082ee8d6b0c943ba413b8932042435a813a9e0f07d41374f018ac2133a77ac2a71ff53bbe08080a28dc71bd4371487582c221d2771c39d01913ace25791169bc710ac8244775806a4174805877485e70afc17986e29aa3058430a870b0d6b421426a42e7821a086481142d1a1be134a066c0cd1aa205ac16840cb896a032a168cd51019a1ad41948eef05820cc4780831d1dea0c246f1838d00760b9c22682d11d660ec48834e2b80b240926f1cde31aa11c7e3b7871e8eeb0af423690d28e7b0afc88646b58d6a443c78046b59aa23c3435a83b121dd0b4e15e82d28d6b354439e86b521ce354235acd510d6a1cf60218e2a8d6b3c3416180cd0d6e1ad437a87250e7a1b8488180570eea3c2c24a86150e16433477184b906091dd606684b51e063c24866849309323c1c3ba8ee29e1303348888f09040e08647838ee30926444e084813a90eb042424c88748eeb06ac3ba50fd8212430c0d090fc9e1b444c77a42f38dea0bca784c0cd0c16186c7848f0d0b12445e33085fea227354402491130dea1adc8735113819a125c15f82f38e2a0bca3bac055021a08643ba5111819a182c30d86050b123c22887c0dd1aa144361d082f4a20f015c1825103a1de3542880c4ff0cc2154a87fc73b0e4a1ad4030501980b24062878d00b216942a635b90a909a5436685486b6866f015c19b4f038586015c1da8304819b354486c90f101991d8e0af8047094618443b140cda1b2033418486d71e0543ee2bb84f28e7f1da439f50ed88ee0e142ce50d99dea033486c8f010636354286ccd511dea033478183111dde378c3b9c4810ee539fe371859d0dea1d626f1c0d91cfd1dce1c691028ddf1dcc377824e85a3034c6a840cd819a0b448788d508e0f139c232415589560552168cf0305a20332380c45709e1176e2c485fe89f7378c86142d19aa23bd486c8041001243bc02a8ee302be13ec06c8e7f094a057c08485db057e018416886b10d6a3c2c3b4872507661c043708707220a41641fb820701f2031a86ec5870ec11c1e38390faa187127484b50c188be155a066c0cd1aa11c8e0868722a13b431403a47638e16161c2ef87630dc541e62f882208ecf014c3b350778be20ef2782c2c105cd378e03a90c30e1d311622785569887101c20083b690eb082409d47618e261d842ef4707871a0e3c3838eee8ecf43e4181870b8212427236cc4fd0a2d0cde25582c3066e430235fc2bf041e43248828303a1da1c4a0aac4811889033678180cd02aa0c0c6f1830302ae119c25684f501ba3c0419b86be85a3011c105813b0db21d9c35782d100c11c1e23b8f088607436487f830288e317842324443809243e21fcc1710e0d0c0e883843f1dea0c0c254870b0bb64202181cef507f21c2c78580490bb6018435a87250dc20c0c771820b22090c0e181846702e243721fccef521b201241818467088610fc2ed80610d6e1ad437a87250e2a1b8417a839d07f23b8c880858908e10fe623383f908e33c2423b8eef221e41da1fcc58922261812181cf0508e63bbc16083f909560c0a1fccf0508e63bbc2388f0908ce10fc6218ef500920fe422c84ad09523b8c785870b0bb60ce41c5910300c216fc2e28e7f0d5e0a243b380eb20f221d40458b1687f3012478284731dde11c47848443087e0fe478090e70d6e1bd438a90f91e161624221843f0d6e1ad437a87250e2a1b8417a9101073a0e848868ee287f301242ed83390716018435b86f50e2a0bd41ce83f8819b3c0c88880cca22b0cd427947638dea1d8a398c7690e62112a3b0c7250ec11c1e2be84f082a704340a946a58d4a1c1a888d1070d7d378e0af8ee28d7f3bd402482bf02ae057c771810d095a054487b819b1e0e38ac24e82f30e1e1d7435f807500c6378a066cf03220e0332874c109008e4276251909c988b0cd427743bf857a00b416940cd819a0efc77147cd89fe155a27dc0490bb618ac0308f0b0d6a082c39286e122090efe77a90cb222d0eb62b784a70aad0b462ed90d8819b3c0c0668155a1fe4362066d0d91e0612b408680cd02aa081c27d41559dea01242ed80610d6e1bd438a86b10ed21c0416882bf02aa3c2c25082f5073a43a20aac5db095a043423e8c45222605543e68a9d06723bbc169837d075a3c241c28e7f01a6445475943ad8b1244443028601077e0eb4157866ca2070b0488142d185a23bd288bc4a52101437688784f085a3012406e8f010bb6018435b86f50e2a0b4484c8ee285a3012406e8f010bb6018435887690e0212b42ed860b057e11f488790771dde0b4c168837d0692445c78586111e123c3432690dd0a5d445e88980d301b23acc73f9115876640ca889c21921dd44462c4864d0b7d443e2bd8f0ca21b181410c8eb2819b) (ReplayFast.packedGroup 6 0x430281ac00b1ea212646db816322e600ec104861f1db2135403d846f08d63c747ec81fb20691b5e6db802722e600ec0058f510ee63ef436b8f97094a0c6c840815b229e3c7236bd173066a1dcc7de8db70dae015c06a8ed8a22f1bdc15b50a983d2045a812c48f23153f568238f969f5b36dc016837d071e45841694ead807212340fd81309c570ccc88b4ce9891e00f4174445f892e0c74015846f2151002e0058db708be33a42bb916c99d3002c0d584b3188a002c0d584b302ae0544004814f02ae36dc0058ce919ce059478e812f0262064c0c781d704de0aac2ac445f8016117c7e590f700aa1c268af8ed888bf002c2598e6d1b6e117c3848309063a38ac7cb47099b6e45a4708445f801606ac2598db71cda010c357906b08be3c740b6815100b23e5c18e90d288bf002c8a3800b035636dc259846f00561ac4814811d03c645747ec902d1d5a1c247cb8059001636dc80d90250aae117c227916f071e0fac2e2470984461cec0058db7063a125c85a84d30c16187c2af8fbd0aae0e3c22f844f0b89002e7ea800b0e123f2c8c291451e3a463c23784931f5a134a8c7d1851c22002c6db873b044645a4736517b844646228b4c027008601828a2cfd50e123f2c8a28fad8aca3eb28a2d18f1f7a45a4111873b230a38447ea87091f96124c0058db7219a134c7bd846708d600f47ec917b07163e5c8a28f04a31f03746db51699b6e45a48c28db71c22009c0058060a31b187c82e518b807a3c128c4c02700c1461e01384930aca42a68548060a30b1c247e58db723030cbc7d642d189261594168517f807644128aec1eb22b945c623f862d09dd1c260058fd522e2384438481711ea2127c736806303423c3a8bec0570dad45ae23d906e8e1336dc384916ea2bb11e408e4709a2ba1c2478e8fad061236dc708802722e2002c7ea80610d621cac7ee91851ef53f7623d90fc8e1345c40058fd522d645f47d6917f1ef645ac38484831b6e3844013917100160d3403086b1038e1cac278906f08ee3f743168fd8a2ff45ac38484831c22002c7ea8db722fe46048c2c3351f2e460e24e917aa303071c279517fa2d645c40058fd522fb12ac2568f971ea21d14736517b804e42028b5c30922d645747de5179868a141a8bbc4ab09e545d60eb821e8e13120c097803922e51ade38486b700c145ce75680d91b6d45c66db9169808639b28b2c49f008e0684030908b0271458e24e9080a2bb440c7ee400b9faa4594005915d1c21002e004800d001636dc8b48db72062458a8b0c3271f7945768ae8fcb001236dc8b08db7207e39b40cd804300c613ec7cb8db722e2034c76c51719b6e0cdc8b7c0dd1f7945b60b58fcaa2d736dc1968faca2d33dec8b3c3231f5945966db915d1f96453c8b1c1651e39453e0ab8db719d2339c8af8ed9229e45860af8f50a29f01548a7515f81a636da8aec16b1b6d456e19a82e4a2b312e40a842d185a2425a8abc04f0412444a8aac037061e047481790b4a293452439c515383ae0a9c10f5151890604ba8a7c4ad0906054c0a881311dea04ba8a6c48f0261452e247812ea29340a408e51478af23f728a2c30906663dec7d68565219943c623690f12185438687090c2a287078c051473d80a21cf28a0c5a108c91c162c390db0bbe1c6c38250ef80620d341b587190e2e1cac83590eea27f075c0fe513d896e054289dc1df06e544e62db85b505d144de8419096a26b0e441745133a016133a898c0ed225f10cc082512d88fa13c2895c34b20c544a683184d989b20daa893d04721060da273cc3811cf144962bb9074a2470aac13747718ee2182243ac04f10e944862c486211d65447e236861f02751c7638e84d6a23b420c1b5511b812a020a88cc46b0c361352861c031218523c623b82d291b7236c47880ad1535236e05880af11b5445e1c68f04a223120417251038c66440a887c209218d176e25486230bb543ce87982f4a21b0e54883c40706ad1366379870289af136421f84d6a20b0e44397475f8c2a1d7a881c58109ed310621780f480cb0d1c0324c3f987e31042085005854e401287ec34d20dd43be837843f212d439e3188398a1c3402c86650d5a19a11b401a87390e560b4a869c497212d1c7638e873aa19b11b426950c989620c121b6d08306d9431e82383038606414a861c34d20c542ce31f85890c791c5638a9046a143121c172509d89ce18ac318859108c93c3e03a90c502711dbe3b78ef7062a3c3a38ac7150dc604e282dc1ab09660542822c0630342427409e4d518c4e16423b7c32b06263be23b4c4b906091d9625583048ec712dc850475f8932431a3aec4991aa11d1624e90fc8e6b082c3b143f988fa0fe2399c2c121a91afe02986be8e4b0afc8644107820e411237ac64120b504660838118823f041c08f4117820e045a08ec10702390b3e15e82ce85ab0af416a413d821204f209bc109026d0bd615f82f48273042409c42f1857e0bc235bc6f50d6d1c4e392871280f31d9403c46c18ede1b0238dc7450ebd1bce3ae871a8d731da435c444b8e6a112a378c7330895093e379824e8d831bc412740798d8201e284cc45f0a61417e2588204a0af0134861505380a64412221c31b088511d608590b286e719141b9411b88ea046a1d5c2c70755411e02990988e9b10a43a6502d82ce417a350c2c10d41))) (q (q (ReplayFast.packedGroup 6 0x1a9635290ec985b12cc0d587cc982305940af8c38977705ac5dd4bf782d6057c6304be382ce05ac5cf4bbb976e059462546fd8dfa32b2491c57d095a46f237ecc7d192d1af62be847d0a6511162be847d22ed039e07280e708c2118c011443f895e155a19bc19522c1001e0038cb085ff01a40cfc6bb0d65030e37e9064800f001c5f140a781ca039c08680590045021e8449064800f001c5fb407782b60182003cbbb000e009c0218063081e0d6403b8cdf014e030c39586b9033e0bfc0b58ccf066e320415e834d06461fbc837806900d611dc043818919c64634608433781ca039c78590310672015466180d518590bfe207835901ca039c4bb834d19023c2c818830900b2460c64d419f84d2095c0708199189e05944bb882b00ce248a053c16d02e2313c7f88cce80ef001c01380e501c201dc0cf815702da05c48b48c4f199e1ac4237872b205204747ee915d205a078c6408ce3182200ec1c880a6833f470c82d40c38e1a1af402180750336456464d831720ad001e632815f18ca010c031849f19be01dc8b4908b000d01de207835906120c5c1978323065a326c6678c81198612048ad9023001243242bb83e502a9001e031804318ca127c66f80c3185a0424013840f06b2097c13291690d621abc395902920d6411c64d84b10412444c17f8445199e001c2bb80771822086c0cf8c4f02e607744a3834d1901067e20783591fba4574640819f0076456a061cc65004e010c8e4833722d21ac4357872b20d6411c64d843f0ab6444c10380c2887f10fc24c84a3199e339c781833521fa320219bc317065e0cb464d8ccf066e330a061c6af20d6039407190471936015c061449f8342127c78751c982be31928e3c46902c6134a8e2c4cf2016430a8c3c15d0199456602c91589fe30cbc2378169230d1b9e37386fa9cdb39b47f89050a38701540698c2ca3830c5c8c151bf89621f328dec47d09e546ee18a832118e10eb627f83aca37319c432a4c7d861631f28dbc6b900d5021e3958007010e0b3a8d2c5a10b21311e06e8c46a0c34184035416f84ae0994256816f09e20bcc8d285b1007208028c6c039231941fe024907f088546d62538552a367189c5e551b18c662f2a880d10106520cbc63a5101975e0c845d3445f8092117a2b8c571095e44028d7c03b0b8546b602482f4a35713fc8464613892a184c26a4933841624ca8d4c351065241ba35bc6b720dd469e5d3803d173d469607280e7025e042c22980228deb0a2437a51a38d0245128d0c6470a0610428cfc0b7017a008a8c6c1fb2319467616082c506a9466e28f851908c946662d485bb08c9465e1a1833d0956406a362c6c508694656075917f06b9464e7b38d9506223e028c8c323064236ca7bbcf6d1b020cbc7bb518f8d0616bc78ac28f0ca9355e6ab8f1502c63ba28c6c48d0265462e15791858bd210ac3355181827e08828b9cfeb0cb9053e25b814ea2df0a0c808516d8a7e459e150865ea2c31224097468b8d1640428afc4890259453e2f5866aa28f12342448658a28b0a3c80851438d0644562d88654a20b05148564721852e19721d4c72107513de61468f78a1b714fc32f50d983ae08027dec5af1f7942862008358a06b121c7824fd9872e3f5620383589f7b0a3434186548dd71bac32e4fad8966053a7bcc6871ef13e5e2e8865c9ef704840ff47478a7e1d1a7bcc52320211d1e3a3865e8ee312bc3b84f51896a081278ec371072522a628a88a89d73177432e4e6d8536174c32e4e118e9636de25384f29a7712b40a747218e421dda478c48d02591c2601d90a08daf0e3c29c46198156172c10f42f3890604b2127c4cd16c9079e02b8300808b01140f3805300a234ea0f3c0451ac6013c69e4045808a011c0248eb883bb120488a419f88fe12047bc419d806e457480790da826f129409c40f1870a23c203cc20705e6444a005c6d71faa36dc73680430c323dec01680610d5e156c35890290e560af48b9808500163d4408480f1049e081c110821d03ba444c09b80ab03a6075c21f819d033e0b4c1be80a50072384478e8063023a079c03c424f8e1243648b9807b1faa36dc73680430c323dec01680610d621cac8828f9700ae03241d88fbd21b63f6412790351f5a03dc05151059faa36dc73680430c323dec01680610d5e002c7a88fcba0d6411a76cc499231903c67ea8db71cda010c30c8f7b005a0184357855b00163d4406e80d31f7a3b6407890d9040e444c82984991f2e0cdc7e550d9a2e601ec7ea8db71cda010c30c8f7b005a0184357906b00163d4406180c700ae0e747cb84a505e940d61278fd51b6e39b402186191ef600b403086b1205245cc0f19034849f18647bd917308f611b478e8fcb02e63ab203cc24f00f2001a81ac11d03f63c727eac6191ef6459c6db46198c32384236bc00b1ea2057c6db4619a2e600ec0058f511cda36dc36b8fcb02c612647ea91051fb211ac81a8fbd066218648b490d909a940d636b8fcb22e600ec7ea91051fb211ac0058f511b6e058c7368063004e010c1c68f0505c6123c1a48f1d206a1ac48c08060a06b36dc01386b9205201a408e80e922853f560058f511b6e1b5c7e581631cda0c248b486af20d640d47de83331fa940d60058f511b6e1b5c7e584991cda058c18491690d5e156c021911304461cec81a50c188b2) (ReplayFast.packedGroup 6 0x16d42d28cdea217191c885520786e20f8c16b8392a40b11f4278920388ae14c2900c0bb016a008a7bdc6451ef547fe14485b1237143de070914521ee13fc7fd51fd8b6219c478a51fba022146c87b50db850e436a27cc58909f216fa7f5cfeb23f309cc15b51f38b6e47ca30cc2a11fe63fbc30c514f8556453a8fbc1fd091a08028fac057019105de0ff826f022605dc0c651f38136479a8f8c1ff091241fa8f7cfc504dd47b62908658a3d71ddc3658c10a3d30a5c15b51e787ca3fda8f2c42d01e9478e274863ea3c310b405f80f4a3bf12d430051dd8bf645d26b4cd4b02ce35a28edc409072947662178ffca377129c8dd51d78baa195a8eac047222543de3208bf71ff610bc25790f6934f269c4ae824715f1474e22d84610aa5474600880210141473e2598554a39b12b427850bb8b9602ac85d51cb86ee178c2d2908aa3930b9c78750b9854242e48b351c7861e360a8e1c1d7043546fe83a84f1237712a43375129a25235ca8d9cd0b02ce345a8d8ccdd02d62f328d3c4a90c01461e1bd8410a3070a8463c80b3217145de14f8f9683e307c4137516b9ae60594776515b9daa034c6d5515583ae17ac10e514b8bd62fda89ac2ad1ff144a66af815d1b652536120822f1299447e0d5821ca21317ec33749a7848a09044d351018d023c5241ec27504e620f287ec5230d022f1a661c285198607f287bcffd015143ce284864d031a044c0ff50f18a424042877c4ed0c7d1866623861901dd3fa60888fe88a9b15347fd50ed8c8e05fc13750e1850a04a42da81fe9feb3fd407750db812e03aa856c05502a142a60488097004542967fa82b6a14713b48a84c45889a311284dc26304aa07fa845c1db0b211a9635280f0a0ff07fc1009069807204ba4edc51113b521fe210842510fd40be04d80ea9bc717a46f14fe983b2008a671cce307253b662fc8ed89fbb002480d83409f8b0d141a381869ef7076c1374f39a30e3ce200dc01b01913c3e21782b10cdd3c062a884649db317d42324eb982fe45e2715c54f22f1339e15681ae99c7101c1aa4cdf88ca152c0a3821c999f075c6474cc384c606622f7c1f10331152e2f285ef08c9151e2a3854b08c91d1e14f8746997f0c2c87743d9861e0f625c9c3151725127e025849e996312648e34cad863641fa27dc04d09f50b4618a82d0995311ec8aa4c9b862a43c264bc32121c12ebe1928bae989716dc6254bb3853e436a5cdc49317651c462358b9a8dfb1c4437e4c9382c23b62647c2851ef5320601990a888bf05a422f4c7d805e3f7263cc29b1d712f1e1448bc698eb00dc8b5492382e2248a09bc053026d077625581dc98e30c9c88440f1806a03c2632c03b1c55032e16180ca87f312b41fc472580a21c92630c6151f892eee2458bba98ab00f48a5468b85061a2a3b4c0590ed111d601e8474989f0a847f98fef188e03bc2e580ab0775026604c80ea9897075c8514c4785421972620c13f215930e621482ab0cd52f7e0568fe897bb2f7c5ee84108caf195c0774c2d9fde197a608c0af01dd303614b874697ef10bc158866a97c70ea432e4bc78b62194a1c4c03b071240d25e1c52d202111c62f38470977f0ac4620435386a610421ecc497005a11b45df90b507b20f4487982d2977f00b439c87370e5641ac16983c923592eee01d9134976711a47804baf82c2447a470c0af016223825d5c573237d2e9e27f8b9f8962154a5cdc4950c1a13525c9c05305a12e3e8528736960f21cc0478b06941706841078a0a9557082409d47458b5e195238ac7151926323c18f8c708e2b1c5463c831318e91c56186830b1951102e23d840a8e2346ec647830f18e908a60298228881700dc205470180a61d12367c03708f6419235ec0192135102e837900f20c9097e202825f0cea19b2114c4a50e2905be3678106814f40bc0834025800e1c040128b9f004a055c19b8039175e11f40ca8b970afa029c22b90690a65029e23e8195025a2e5c2be84f10b6241a429a402582ae009419b8b97001241a40b74025804a1af40b28c46804b11f40ab857d171e12b4278860b12460c2435e8bb3080a102c1148b9b00aa0b9c87b8153178e2efc103849b0e220e741db82c3066a029c5d380250e0a2f0c3168bca8e232e4c256901b17560e7c87b8bbf0936182c5d5804d21f21c4438d8bcb0bbe18b42c38bc2845311f40ab857d171e12b427886bd1766095c2028265081602ac5558207045208343918153178e2eac1dc80090c460e8419b81ff14d52aae0558157171e1af45d9840508162eec3918bab07720e845554bbb82ae02ac23e857d171e12b4278825f04ca46cc10f4b8f82ae2e3c5cf8bb780720cda5cbc03d066d2e3e5cb86bd171d2ebe0ab825704ca2e7c100819505e51c063808006974715cc61647018e022eec5f18bb68e031af40ab833700721c045cb8b8f81b62eca380c16b01ba32fa35ec157081e095c1328c1109120cdc0ca8039007a04b41ab82010d7a2e3c5d146bd8afa1af4318870097472fdc5db816117452e3e2078c1102ae0cdc01e8357001200e4089905b02de2e3c0b580d918192e3e0128baf234e2e3c5df834d176e1594880912882df0654244857d02de14d2608c157173e30445f18bb708fa15f425691b109e130460ab8b9f02ca2eec23e857d095a13c43198c54973f30445cf81591745)) (q (ReplayFast.packedGroup 6 0x26ae120894e927f257c02f8231152a17c457a83cf1b5524a627184e7079624a45228241127d24a611e84e709c60f2c11c895e90ef09441298f030ed2086a1e9c3cb09ce138c57e824113550f2e240847d09c6120c27286230c56189c1e5892925260f4c07f835d10ee108c58243d3a5260f4c55d810306ba2c541b2836116792c5606681651b252aee949810307b60f3c5bf85f104622aea1e9d29302062e1c1ed929302062e1c1e98b7719c62cfc1af805f1b250f4e9498103170e0f4c02f8d7905960d7459f49298796120424186230c56189c494892113b60dfc6e181651e4524a678f89290796120423e84e309061394311862b0c4e24840e18f1d13a22c5487583db16e53c760e1929319c6105c0818b3a93b7276c6c049eb93d63bce0ac8d5e93d745ac6c08769061a36424e9c407072527464f685151661273e1c989cb87fe10f24bed0931fb524a61e5847d0906189c4be86270c56272c31184e508fa12044948511038643ac4f589d3079a0f544e88f1d139d27ae1ed83d7079e27ac78e89f493b7059477949cb9252138c2728f1f0206144428789db03860f6c4e549db8386276a78fc3cb08fa120c313897c934b3c7c0ac8f5292fb36e40b28f1e92530f2c241862b0c4e248678981651b550f2e273848108fa138c24184e50c4618ac3139295124243ac1e54927802a4892492c0d71b223c0c6a443cb8c4e18ac31184e50906138c23e848109ce4a544908467134a3f1c4be851112520f544be85111252070c48f892507963c744934929838624a27e3c3491eea3f1c94b8f750b323c4c1a48037023a1b548158c75253b36ac94dc3112533034c7c78f031da9269627184e7252a105c4d252979e263f1c01b915d201f403c16a492182064a5c4b789a507b64a5c4908fbf0a2a070c49552979242143c7df850f12fb3f6c78f8f7d033a0c347cc8f0301ae3b6a490c96512fa0f6c4bf8fbf0a22070c49050939f7e0dfc7be4995932a0f3c1c98371133d166e849859aa52b139c311847d0c4e4a4c4c850eba1d610f2949c2830ca53fde1f08ff68e5316c4938456b8ad61aac39452918a424a2a947c2830d1243c257cc68515f119a61578668a51b12ac102504ba09610d2945c681245d4a2626f833aa2f3146c8bc45b98a4e16e432c52418cee405a1ecc04907b109ee13a827a9c570a349204c4b830638aa43fc41710fd0de61438c4a83c307841bc4c2d853630b2382c60f0e094276270909ca46f039491b5287876249e24a1c9631286460c45852859af20c846d0427f83fe45fc0fe427b84f609fa941c4b50c111dd60868774a503122c174527f852a304293ec055215549ee159826ea4f3015c1825277897211923b5c6190ed53cde0b4815b1e6d3d060b5815f1e8149d62268304a4e7101c1cb527185121962937c25b04a207fa936c1db06e501f603e80a0a4d70fc41a049c9867e0b0416c846484ff09fc4e4511b801a076404a920c86eb0dd488d45ab83b616aa934c3291ec9499e20a841315a9286620a8413143147a613b91e8a4cb40941ae5263864e0672930cf0b05c21a842458202a4bf11fc24181fe95e3120478246eb882e104c57842118dd6084243dc419082a104c43d47f5882a104c3fa525d8512466432c525b841618544a85259814248328c3c1d904ce076c8c3525783ae0aac10d511b83b2446a92ac295056d494e20b8419082a22122d5c5ab06e549461ee83cd07b62c6244bc4170832104c44b524f84a219ba926cf7f1f3a0c746c9524b890e0b82924c27504e609dc42051239db219ba773c64303ae448a6b4cee702d605846b44ee79dce05640b28d689dcf3b9c0af8d54962f0f741ea83db162d491e20b841515b52db622c844d0b7d2cd620b841508262cd257bc3cd07ba0f545b645b3879a0f7457b401b8026006a2d1c5a30b6547ee15891fa922b0a5c14a8914a2df0a746084025a2de00922d3c5a70ca9491623e9008a48712342e050f785620384321828f200643da915c42b0cd946ce8d9816b2455490629485ad0ca548fe478915f0ca147ee0718643200647ea145c28b01d501fe02a807ea3d705746ca4af985061d12541c2b515f2091454146c18bc60ddc1db458b896a162a13cc17904f21b0285dc2a123d63e5a620c2a7027e0a8462090bb04392cee4ed8b3d13fa144c5c349db9676143c4ed4b3b967627ea5e1c28d178548f6146826ea477122429752398bd619ba1bcc3790b2148de32281e104dd093622e84630aa5068e12681d303452af61488297157948d67f7923522cd2be611c823f15f148d629d81aea2df14248b752338a4e16b43285109855644228a0d0110caa146c2939140a46312ac232522f8b5e19428a5c6712295478615491e0a00b04fc80241a3843a04d40d1522d83be168c1b9522b82ca38ba8a6c5e709e500f601e914ca45311fc2e045b38b6611922cfc40106ad166e2cf84410b350636139818c9e03153c780522788de0472912c0090141488e14491f10cb1488682c920ca43f080401c81fea43b0a840774a93851216f432c495d85be02741ca494d929a2a4c118895ca4370ffc07a4d7382c235ca90cc0dd1b712cee28a8b3aa42f0bdc1a0521583020192909c3e306e20b5c1ca40bb81764412908c4850a6104ae04b812b0405483e143902ea41b07f48fb812ea4171224298520983ae) (ReplayFast.packedGroup 6 0x31a4234887509aa1cdc8358725088121d618e84418882316a38dc55f0d7e185424a80470e16156c39b80d3186230bc872831d0882309235fc6470c8221d2220c6470c862e7a1ddcc9518f6331c2588aba809f05cc0ab8bb9174a2e7430a83bb009e2a7c5e084b1175a1afc55b83191769013e0ab90d10ab61cdc36f871b009e082c30a84990ebe1344184844108da11ac2ef8ba9178a0e8c812838b17692a7e32386410abe15845de8875832a482a1ddc15721a2156c39b84990c8e1914321810b15762ea423689db09a22eb42af82c308ca12245de85610aa62f02022c17304ce098410d81570c8a190c02283bb17722e945ce8bc9093221d425a855b15761824300873717520ebc305905d17690eee7b183bb096a2a7a1ddc0470586191c322864302162aec2328467091a3e646158aab0c120ebc1dd4aab986a33cc30d8aaa8777126402386450806190c20483bb0c02182c55584d5184630cc6148fdb0e7130ae0698c2a9fb71cac6384f998c8a190c7cc8cd918fe182419383af19813e66322864306620ca46448c7b140f0ebc304404582e6099c130821b02ae281c55d8045151a370c7cc8fc7863a0ca46394f99956e2eb2022c0450c8a190c7cc8fc717722e945e48ba904121804236860b02753f1e0698f998c8a190c6158c35184a308c54a86090c020e7430582f521be276a503ca07174a3d8e0698c20940f281c2578bc9153f034c61a4a07892201140b9826704c2086c0ab86430976281c1048b9d1856309418e8f630c062a7c39b906b21a53df606e80d918520e345ff4f63984a0c7422684910c8a100c3208409073a17b41dc82f50e1a1c4c395873b223230cc2df838b06fa308c23683be940f12440b981570806102488986e10e26281c1ce83b91ec630940698bac9ec70bd41848ab7063a30ac54680cf204a3c8e1c68c0e956f0c245dc8b9d061e033c5d48b99071a4092503c1570922444c2ad8737089a05cc32386410c86180c3058ab7153e281c0d881b70a62034c5dc8bc1177a3c76234856109a12ade248815719322adc88c8ca70c42328255bcbad06622ddc64a4a078c86180c30581570922444c2ad873702e62a7c503855f156e034c5dc831517612ade0ab84d701a62ee254fcb9d18560c7488c8c370c4230ca503ca070612443a503ca07153e034c5e04a9f8c86180c7918ab71e3a2a7a791c53f155d281e3218603140e283478ec3a11e3a18a478fccc1063a2ed278eccdd063a2f32779cca71d5332341888bcc9c571904321843b0d25370e6dc8bb5192a0c4463d4db99b722ea418d8c729b730c341938bac9b030e3c2df4ce380c6127a643c48f18c92e1e30a8cf696ff0ec40f34b778c52329a59fc4b5076a1822582cc5d00a63242566c62919b91576257855c9577191c322810b0582123c2324a95892e126462d4a8d993231fc1888bb893d711b42358c8693b711b418790b493830dfc23b859c9357126426a499f86160d2c2399097000241ba352c1ed0d492656883839892fb0a9c891406789ee019c25484f2927f0a248a1492b805a11cc169411f806611e408f4925850a3fe487685568dbb1aec36e459b924a24ac2cd8f8e92570c6c1968f86924b36ac6cf83131b2124864908dab01b634da490c0dd01b23aa248fd16b02be3bca1e5c3cb1f0e3d8c18f8f8e90ef189c31588770612247c94c8daa923f0c24313862b10ee0374313892490ef21dc189831b1b3d21de6d5859b862e3e8a1e5c3cb1eea0c2c7d143cb85d60c4c1e5407580c6068403a4077805601da1ebc4a521290f2e7b6830d1f0d0f16240862b0c4e0f147ba86270c560f146d586270c561394033929b078b0f2c03383c5090211f424184670c46189c30583d701ba21dc6e18d5f006e0dfc0f5859b22b921de313848101ba36021ebc3d71b720c9c7be43d781ba14442878d5f1b8636041bf86cf006e403a1e5c06709ce120424184e5095218ac31389db12420c9c18689eb1abe17c40ac916b1b2201640a942d585aa400409e4237806e047a033c3c50796139c23e848309ca189c1eb823715a2254c8a28bc71c5648cc4318a3d13822b1c08a80670a26379a11bc3d7078a139c240847d09ca188c3158627046e25cc9178e2b246625a448f887712c908de313862b0c46139423e848109ce0f141eb823712562f1c1208972925729649178e2b2466293c4da8a4b10ef144c4be43d7878a0f2c273847d09061394311862b0c4e0f5c5648877125624dc1168a30925721dc27284e707962b244958227128924ae27283cb046e2b2243bc3c50c4e18ac31184e5090611f427383cb07ae2b242e585eb10ee24ac11b8974925713941e58ac91253172c1e9487787a6296a1ebc3d710ee2a34118895290ef254c2f881d7159643840ff89c110ee14447df8f99134a0e841738eda87af08bc12085cb128a17ac4ba83d3852e45cc8f443c58796139c27184e5078a25bc1208acc878b189c315862309c6120427383cb07a63dd41e28241127d0f164af83c5133e17c4117894e878b0f144ca43d387a6189c31584e507ae4a721e9c4e70902138c311862b07a60c7c18689950c4e18ac27184e7079624fc11689ab0c4e188c2728483125217c40eb81ff10ee3e1a1e9c6270c56188c24184e308fa139c1e5865107a624a449f8467045e26ac0eb90e1048224ac7df8515252d)))) (q (q (ReplayFast.packedGroup 6 0x191c32282c3246101e602283bb00f22e945d480f100962e52078c0f1175a12640ab86450c86048439b855b0e16444c5e48207167d04860788bad00ae11b424c815719262ed41d88121179218543ae84d106122a7c8648bc08243191432184b51e0617fc184860b09a903c6236849902ae014c187875d179203c464990cd22322ed454f8bc5179a0ecc8908bc081e311b418780530eba2f2424c86430e6e156c835813922260bd40cd8207073a438c2a040798776055c03c80f100920c74090802d027743fc4ed4121863a012424b8c5902423224168813b09ad0b4618e8049092e190c39b855b20d604e488982f50336081c1ce90e3190a1c045f74121a1d2421416840f180f20eec0228157021603c462c8047024243a42ad873705a20cbc63b42d189321d7c09dd0e50abe1afc641412198e619143218c890e620ed425a8f0308ce18241848207027503c603c804502ae11b419482d107a603c4395873909aa26ac54a830718d903c60ab804500f20b441e98329024227ac2208c6b01e2300a220c32908da191432180470276081c06c8a0f180e0ecc941412188da00b4194906f06920efc1be8157008a01e416883d30c8e1904085803900f61d9c02380dd0276081c0528125024214dc3e58c9d08822f623e5c647081a09b420182c323ea162c1d88cca8ecf01ec01c8647081a09b4201810b18b631b4161858b024a02921e9c32908da098413385cb092a087426a87390e6e1cac2ad90e918b631ac02b8c7101e2317c60183b120650b46194846d02ae1914320848d05a2125426a87390e6e1cac2ad83bf21d20df42e381fb0ecd0b46246832908da191c206864504da100c320810b05a20b0c232858b0922135439c872b077e27ac1be81fb0b8d0b46194846d0c8a190462d8ca313561ce439583bf01ba0df43e58c9480f30eec02281570c8a1904321810b0c16187c30a861b05a212342df924306fa07ec8ed83d300f21cc419483bf0dfe156c4f583b30c0617fc1038491096a475462d49eb81b23062398c647081a09b42018c8918e60b0c2c543d388da11a46468c830afe1afa03cc157008a0eec305861f0c2a186c16886450c82490c0fd848d0b7e1d9c18e804923b6182c0ab807907a6072c21d860680f3125c3058643170e0ecc03c860287a7476c3058e2a85a3191432189eb199233cc67a8c6b07663acc02385ff19da12d465082d1196d0eee1e98731146e0eec522c61f0c3633221ddc3bb07a61cc451b815718622914542846b150f03746644a85863a26ac39d80dd044645a45f94a37941e0e4451b4a4587a61cc42068403081203745ee4a37891e191432085c703f6283e06e80d918151cc61dd83d3063a012424781570c8a19043988a0f18d60e2c2df862f18dd283e55d8491171e44623b3c0d918051cc61e983bb1576123c32286410e6212bc3b3838b0f9718942df476782ae0c7455d84910ece32d43808bf08ecf0c747e58737223233b48e08be88e630eec1e9831d00920bac55d8491097a055c32184bb0e621d9c67991190e6e156c09c819b039a15623b3c48f0c8a19041c585bf0c5e33da398c31d0092190c3ae875f08d211ac2af86bf0ab233940d8918d18410f4e1dd848f0c8a19045d2873107a60e2c2df862f17990f4e0298abb02ae09641338bc508d6186c3b3902506fa0e345cc820103da11d40e081bd07a62f2438585871cfd0f4e32086430b9612bc5e08a9f150a29141e98a868ecf014c184875d17622f245c984af17811cc655d8157176a0c643b38bc9095e15065e0870117290eee55d8491091e0b04323840d04da100c130826702160eec5d28bad0212162c258821d17922f0430a820b153e28dc5da8541155e07048c680db173115065e484bd02ae190c5e2863b08d6161c55f87cb158613440db8739141e15043984a3784b2099c6438333173240941c58bc5040207b423a81c1146d0eee5bb83bb193a1afc2bf8ca687772ddc1dd848f0582191c206826d0806042c2c58b9f1866073435f4c3398ce002c662804706621d7a5cfc25904ce321c19990250716080423a819518412dde0ab83bb008a2ddc02b8b9f1576100c247810b0582191c206826d0b1611a42488c29184a30c606e8c5e985303746654b7788d2055c1dd8abb0922011462d8047184a328c61487370ab6444c1038b7701ba32525bbc64307662ddc3014c29957612442348c25194612bc64f8cb11e3a0c24198861b204a32541c58ca0984b185486790e887772aec164855f0d7e308c62d8c9d008e11a42b08c9f095e328c3ae8309066240941dd838d01b2301a611cabb091e0b04323840d04da100c085858b0962308c67785610015308e55d84b10592308c6708c6908d2011c3ae83310776321c06c8c149847158406e8cc5190e308606c8c12973f0ec41998300956f190c8e94441804e11a48d4404f86a241ba022c173008a013c2208c2a8e370e2c2df4441808a013c2208f630e361afc30a8495009e055c874855b0e6e3c7443a471b8c2a013c0ab855f0e36135c184832f065231dc81280d31ef91c6e39b855b21d23d8a220c045009e055c38d8441155731a42bc8c6e88831104023875f065e034c613471b88821afc38d846910eb034c617471b8c2a125426887370ab61c6c874887518d11c6e7b180470eb9110630a84950abe1afc38d8c671842) (q (ReplayFast.packedGroup 6 0xcfa168c525008a25e429280450f3619044c1812312ca0bac323864502160b442ca8981067e120c26242d182620114292864102463ab432382d119ae125c2cc8ce5091214bc5f4855f192d166623684970ace134c39c87370e5641ac4cf42d1808a1e6c323864504c2099c085848308ca12b4254821d18d633cc1058946826304c4604873b0a4a048c02284090732476c246859905a2303a39dc34d17a11666318864312ca26044c283e312f6176c2e88c1885a3191c320849717a2325c2af85670a5e304a098c525181216641688c0b0c8a190409885bf0c5e3072098cc0905d6048c02286470c8a096432082670216305c100892b026200442328b99067e2f448e084a71829166602282590c82099c2048489091a47dc6098c1707320d2c4bc89830b3224e2168c2eb0246011412c864104ce042c1e191db05a2123424191f7182e0cec49542d187860bac32386450806102416883b718320e7c30b87a312d62684173d28908c90b4616883a1129e2ffc25282e718050b461e191db05d6191c3228403081226f41dc82e718060b441eb8c0f0e261cec64942d18c8e1914254846505a21e84311837f182d26f63d1896b08ca12a419d494f8c8a190c1ce83a117fe0b9c6018053212e431c38982070e76182464984a9181d1cfe246873e925725cc4b48599126d1f2e63185cb04c2099c10e815f0416253a3b3c6470c8606ac8e7475f82c631ba3aec16b17791d4e15d86988e9f057c874473f808a19143208ead23b616fa398cb130a7e2c32371c6931799131626f846482470c242628f0b02461b8c18b831118ed1b8e5d8830b1751048e18484c51e16048c5d68c7306463242262c309098a4094292c40d06ad131609186e31b86131402283090a4a13dc3198ef28dc71b8c26281230ee61c063808bad19220cb464a46e3898a0c2402286e30a4a13da380c70117620c4c5da4701862e0c6c6554525808a10342928c5506ad1b8e2628123008a1024371803d21ce370a371c25904ce16dc1004525881a14941ac44c5898a048c306cbb919320c5c65745179f8e2eb41878ba8898b048c223d07d17620c746484123888e1b8c0788309024631fc261cf0b098301142068b9706b1048e3718309065e0cc409184c30982058c262901d18b11316085848f0a1a3172261c1bd0c2a100c161810b0c8e1034136848f0b1632e20dec60b0c8a190c63d8615037a3222260cc77157612c465a8abb092201142618f1d0981130e7858349008a31540c487390e7e130c27e85610a2d130e02284c1972e32ca091c6e305860c24323840d04da100c0858467098a130c286858b18ba31dc022826104ce00f481281230b6e0e2c10e8ccb0893082c4a844478dc603c4184804517722ea462a803d1e16409422384c508d211ac26084c3177a2f1429285b71351111e3718ba9157612c45e084030586042c323840d04da123c2c58bc9061240941be8f0b0692011401e81e318aa06240788bb90e62111c2248bb1065615945da838b178a18342ce87530e82145c380473182161b8c5d4848f0a1a2e9455d84b11782100c1618647081a09b42c58bc901e22ee45d88109061240941be8abb0922011401e81e306562ed41c58bc50c1a161c2ce874f0d3e13f4380cb9717791bb65d284b117822f24135826104ce015c5ce8225035e282c5ca46e38dc60c841948bb08dc703c43718bb881e3042c24180f08dc70c8c65746df8c8a190c25a8a068d7f161c3524541805a44aa286c6470c8a0b0c93b404582da0112268c3b307a512ee80581b087a7191432184b7043218221dfc49722310eee322864323bd09265d8832b176906f625a83af0bfd06c62368329077d04e61948c76824711ac65b4079a01626aa022c26104ce011403c813902e6318c0de83d3043a092464c8123077610340ca81b108970d6478541b18666072a091c2c307a633641058647081a1914321810b18fe0eec0e08123032a06c42328cd106b62f84258835114123354553853f15450eee181807b231a18ec1d891f48493055c03c817318c604e40de83d319b243a43708223008e0bac1248c7f005a0eea124c17300f204e463181bd07a633640ab90e90dc21c4c2218cc105d6190c55d84bb089609240d885588493336487486df0dda082c30586410c8611d40f1824901b20ad4607918d0c6e10ec34c444b838215e431b918d060511062b986be87a703745668cc0837b05cc09c8079008a055c32386450c86042c1e98abb18fe0af40de82c308ca119c244848d0246334466b8441076a17fa220cc63021209843208267043a3364251820b21d218442c386e3158226f4286844a837b05cc03c83d3157631fc631813902ae0984320826719322a34168821d19b206f410590e90912123409286db19a2335c395861112562b042cc8a3885a3191432185ff0c020e7410382d087a704e403c817302ae11340de84b5095e326466a8be1238232ba1ddcc9902ae01841848a8d063603648128f23198101d602380748397037466041bd80f205cc631813904c2099c10e8cd9041606f40e58cdd0c0e32bc55886450c82184430b8cd7198216fc1f6838b20e60c8c63f41bd8c8a190435f8cd1037a184466b924303f60c0e06c8c0e837b19043218abf158214444de8cdd037a1a52168c30307ad04e603c8173177104861d985fe81e3) (ReplayFast.packedGroup 6 0x32f2167c647094e190c2a940518c8e190c02882cf094e15dc2a942cf85e20b3c1a5834d0a4a0b345f242cf80a20bc42928441059e0a7c668876718c611cc09190470e1a2f84395804e859f110429282eb02460b3c02884410ece149414f80350ace319c0b18bbc888301442bc84410abe048c66e8bcf223a04c2220c55f00a215e4178844117f5122624b846d238911de29282cc8883013465f40518882014401a84770b0233c223bcbc102d63352220c05105e2149414f8ce1069611cc091864117ce00c402787030d762fe40318b271656144403542cf867e2c0a028c52505e20bac1678051024612ec14f8cd10aca0cfc586429f8c8e190491d40518a4a0b3429282f1059e01420e2c1c50d2d01462af82f10a4a0bac091864308820d2c5968b010fde0cec1e1911d09fa11cc24e82bf133e425c83686ff00a21d0c34f85430bae0a7c5f1444185e21494175812317ca0d3419f8b00859f191c322810b09060b3c23287f306960d3422086470c8214bc5f242cf8906048c32386450c8212b4244852f0976319c823870d0e562f94018834d059e2c0483784df06fa11dc2df8ce489770d2c2b18b268913120c09186470c8a042c2af838506960d34220c7a317c90bc629286470c82110463f848305e2320c297857b19190bc62208c7f18ee191c32182f10abe158c8da8c84870b2c9c58087f309ba1192178c44118fe120c63b812317de0bc438786f307090bc602686470c8a190c823909705e2415c62c849109420e74642908d1912154c3f284e90bfd110663b852502462fbc098870f0de60b346418567070b2f5c1b5c34f06d50b363238641059904c602690d2806b00d429286470c8204c464182cd891214da098c03518ee1494091804502620efc4b241318b3200d42928123008a191c32286410216120c4b383850262322425484650f561e6c28787a48263120c01a8c77008a191c322810b070a04c41668563190a129c55b84648263042c0228035090631dc29282eb02620efe1a78bd6870b191c32284dd0f3e1192166c2cd0f4a13144d442cd89d213743d484648263182c2e586470c8a100c320864308121e6c4de8465076e0f9c25d8c8c806b149415f8123008a191c32286410c86042c0988035059a11cc1c28483077e0d2c4b289830f361e644c2906f08ca1bfc24884df094e12a426e898112fe158c2858cef0b9a1a7a1dfc13101b22ec21c2c2cd026200d40428525024601143208409077e12341cc8441092e134c65b8385133225e428790d489a744ac8058594888332bc66b834b070a25e21dfc2cd08e604c401a8525057e048c02286470c8a1904321810b08820efc657834b13061e6c3cc898520de25fc28584650dfe158c248855b19aa1a7c84684af18c633642ec9052877f11041668525008a0efc1a5856712fd0efe24b82cd08e604c401a8525057e048c02286470c8a1904321810b077e2f6c2b08351009e32d44c1879b0f32261437f872b0a16119439c869f095e276c2e68cb888830b3409880350246157c1df82cd0a4a0bac0918045129e32ba1dfc473092e134c39c872b22560b460278bda859b04c429281230c8e191432082cd19661224297855f05a232bc24b90d506fa0e041c28cab196e0b9e2df862f19790b3609880850a4a0bac09180450c8e191408582cd23b60efc246873f0c16110435a838112d21e8417346b58c8e19143208cc5198214bc26d84e90f2e1192220c40d0806102424b86b519362f721dfc131010a0b348ed852505d6048c022882917d20e1419e8968859b04c42928123008a0b341df844110522fa41c289690f42281c39d8cd0940f191c3228641021612245f0846509ba14ba414c085008a09641a680eb12f2022c41444418a4a0b341df8131008a125c503834d192e25e42b2838519da11046724a0782620b341df84bd05d6048c0228be9070a0cfc4b443bf8c8a190424685bf0c1618bc3188cdd19362faa166c131010a149409184090732123416680450246281c1df898f07e2259a503c3e312cd0efe02283bf1312190c2e88992937b26142e8897a877f12343238641077e14de0ca8536877f190c66885db00150b361be86470c82190c24b90d50abe14bc675862f02770aec34a41318a4a01141df8131069a25da098c3bf008a04c4756840902760e4c29282cc929f0d2c19f89648b2b125c2b390cc859b01147568be90b2a0df40918b91059a2f822cac73b0906048c02286470c8a1904321810b069625943cd898507e20f8c1f68465130225ec25484dd0ba21a4c67b43bf808a04c4756840902760e4c292812302160efc6578483140e32cc2ca835117b5165632386450c82190c4b2879b07e20fb42328cbd0977137434943bf826204ec1be80451d5a32dc0918bb1059b12ec1df413b808a04c4756852505d6048c32082cd196e2ec4024802d17b6253c657833f12d225cc2ca813a929f01147568cb70246191c32286410216120c5038cb306a226f44a74a07890627ae323864105a214ba4dec9830f3625e4232859509be26024a7c64112d225cc1bf8595195625c43198cbc809f00c402742d18af632f2166c1310a4a0b441a5834d0e760b323d1c57b17d51cee24181230c8e19045c88be5005a14bc2b7916317cd0b361a680451d5a048c2cc8969059a2fa45f08b910c36012409d459985d6))) (q (q (ReplayFast.packedGroup 6 0xc8c7ae430d85860b047b283111efd0b1e18682c3058a0b1c1df83d7087610dc1858ca5194e10421dfc2c305820f2c38a83be87970b0c1608dc2877f0b0c16083bf07950c3616182c505820b1c18683cb0872370c38a8410861b0b0421d8437191a322c7fe42f185e20b0c160830c88970ca48e34441865e35d2186c30d1aea0c4c6bb430d863e0c346c142f1864e0bc21ebc43b086e32ec65e8ffc877f10e47fe43af85820b0c19e43858fe60d8c403436b8c8610a47fe4333858a0b041ab42f185860b04196831b1eb50b9e0ac819c85a70cbc236802d20de421c15e42d1a1860c8489942cf889a115c29942cd811a022441642bf9276022c41142bd80860cbc030429f8092021e015808684d7018c27d420181b23a920e2c363160106f61af8365164d013e01b82d2806b013c01a8cab01ba2ec2091c61f19b901162018409076e2e945e48bad176a082c1cf8a9a806b013c01a8045196d00d60278035091e1914320838b05cd011601a8045007a0964133859304020e3414f410992aa08bc4a340f18c3e331203cc6150c3e332a027c079009e00d424782c1008a191c206826d0806042c2618b97193a2ef4078850d0b160ccc6688c23186501e602780351576011417584c309822e5c6748bbd17ca01e467091c10eba057c66884ad18cd01e65de826104ce129c25984af19a249ac633821d001605ac92d404f809e00d455d848f0246191c322810b098201e42538b9117820d3c2b1838480f300d42608ce90986013c03c826b037a04241a041bd87da0d02084c6410c860fc43714079806a130467480450986013c01e848f0582191c206826d0806042c286858b06662e945da8b91177240ec1a7861f02c22602027c035008a31540e3804f006a2aec26181090ac601e41a084b1037901e625380788213013c01a84c1008a130c0e28abb091e0b0420186410c86042c15e84df021204ec21e42bd8c8e10341368403068214342c587cb19b107160278045006a00f424782c10c8e103413684030c82190c08584bd057a0d040e2858b087a130415d8ce920761a5215ec4c30069071620180350582042c2478647081a09b425e804f0682162c2b38509008a00f4320864306b233a481d869323620af2027c035157601143208643009e0ce419981c5096609ac2608ce924d60fb434982bf057a1d7c66e42bf8ace337215ec97f069e2faa14fc4c119d109ae01a8045038e31520e2c035009e0ccc19c8509008a31543208643098233a493583ed037a04240e28582837b159c2b18cd48213190c320869317d60d3c593404f8a1200d4206844a806b048c022810b009e1494084803501e20a7c1359159097201642868467091a416c80e901b06860ebc1f583c3057a159c15f81bd03762d9215fc567069613642a042bd98fe335c66a8cd9057a00b41a5906f09fa126c2c3902b0fde1bc2135c29f006a03c4027852502160afc63f834b04d60b0c32386450c8612c4232874b0af23372135cbf518c609ac1308cd5035e068450b42bf853e042402781230ace0afc62c849902c6011c65887370ab6444c1df8207006a03c42928123008a190c4b2898506860f0c36f81bd191226042ee83eb12f50afe084816b0246042414f804f0ace1504395873919620d2c292804512fe43342498aaa853f013c14f847719060d345f2429f8a4a0a7c1668c82853f00d40788525053e0b34668429f821200b401a80f1009e0a7c1a18525008a190c83186ff0e56156c39c82bf130a11dc23682bf006a042409182cf18ce126402389ab2226081c2e986df00150b3e15f80350212048c085850d091a3394388800b09a221d215fc16b02110a7e01a80f102121494091804512ca0b346688163203a319a01ac525006a0a7c1668c9c853f00d4639829f1932013c084833f0a4a048c022834b02d6259214fc109006a31cc016804f0a4a048c02286470c8a042c241829f193a11cc1a5906f0e061d04167818905a2327c25382bf08ca157c3ef9075194e18cc19e42d18ac61b62167c03518e6013c14f8c9d06960424016812308e641bc37f855b090601143238645021645440088465095212b4651874f18b5042601a810901e22eb215fc6470c8a129c23287f70aea329a14fc03501e2149414f857b194d042601a8bad0a4a04241668bbc82130424161804f02460114323864502162ee45e08ba9096211942468bc50c362e442b3846921861cac39c84cf09322e9402c905a8213013c0918bb917522e4486187030de6158c1b5407981ba331a028c0dd1999013e292804f059a32ca027cc77006a32440788caf08da048c0288cb70c360b3c01a8c9101e232bc0288cb70c3631dc23681230c8e190c25882bf0212157c2aa81ab17b6317403c804e821300d464880f1195e0afc0288cb70c3631dc23681230212135a167ccb51736042639c872b05a1014601a8c9101e232bc1618c770c8e1034322826d0806042c246850d0b16119424884b1196a158465c8c5d08da05846128bb0806b00d40288109195e0afe0b58bb082130144292848313d6120c02882f10a4a0bac09186470c8a042c65982cf196a127427e844108ca12a42568cb918ba2c145ed810908e60afc3218351009e1bfc835869f07ae43e42c385cf0bae32ac65b8631168911060288cb305e214945ed83510fe50b3e02882cf0aea) (ReplayFast.packedGroup 6 0x33d430084f9089a10c20a5c14b0362329c25c8bcd01a6037461b9287199906c6003814b021a191c32281b119ba12b42328171077506c65e681b108d908261e5811c8363125c01a8c5708de2f3418e814b00b205940158219170e42d406e80d90e721cdc6668c1d205241ac03d915d023a46b467a81e3073a0e3c06283f501f2028a0a5c207006a315c5e6816500560984321826718de087410d8f03194e414c36d902922ba037467a8ccd07960ecc08e85db08de337202cc03518ae2f340b2802b04c2190c13381b1040e082402c8c6f0436030402b8ca720a61b6c814915d01ba33d466685db0796489c66e4059836200d462b8bcd02ca00ac3238645028201640a58ca70d7a0eec66e831d092e42021ddc03518ae2f340b2825904ce11fc240925f19ea3aa4136c1eb126d08261308267043a015410f41b1979a06c402a846c8363001c02080170c8e1034136840318de110c67b81b1194e015c36f83bb0b1630dc66683c50c7e122c1048cdd175e32320d8c44319ee31bc01a8c57179a0594323864303621b8409b819b17f606842ae8cf0836331bc252844319ee00d462b8bcd02ca00ac32286432056037466681b119ea4574366855b026e455c61b83b317f618240d084af19e106c632086430c4a13e487a843706fa32340d88cdc888731bc020803518ae2f340b2802b0e161b6c37090290e26457467a847300ae329c221904688e72f34236c0d3186d110e5e684431d5243d466641218c8a09843218267043a086c2548120858b00d432282590c82099c1624461806a315c322864103c607ac67a863124510b1623f82c52451116e308820b147110de3228643234d10c6858838f03f90f2e01a8c570c82078c0f581e919ea307431286d686d712e4943435f84c2099c2e5821d20cd0d36131825503f90cce27b84a9078a13ca178c535090e0d5a166c6410c8618cc34a42bf857e0b1e11f823912c10afe49a82451281071616682be837b003485f40a1837a0714581402186920d7c0e28b0c803300640108e01069637d2010c34f06a23d9200ccf9f1c0e0d347b840118d0243c2003c00701ee1e1c00380fd0832200a003c0a1000e0f2c01040078142004400c810505e2001c23640a180321f54163801105e20f9405042c78f261ffc17880110666200c1f783ed058e1fa485d87ec8667006421981050862123426240a1848a202a010c4d11005001e003825f06d50046010801106660bc4080843b086e028422d84730f0d116e60e8c1b1ff90cce40183330fe9114e21486668883073427a43bf855619b200cc1c3003108461508c11079a1b120eac1d504210e161519174861f19dc35142c385423042160d12902b605a47a7401d82d6059c6af40198666040c401838509820e1422d8453003207240e784f2803311842298019039e14ca00cc3bf070a3e941618f8305823da4187845300420064008801d037207243ba812f1e721e5a1dfc441070a001c28483bf0a82135c23b45418d12160a1dfc1cf077d1106284838508b6114c0e783bf09e613bc0b986850882033223bc7af0fbe144c3f3438585860b0419f82c305820e1419e444185823ebc23b84411c090e162aa846108a6073c29983850a861184229853308b64a4c31885408aab073c22d84530c6615060e484f08a5f367c0ad8f3e870b040c40181cf070911060c587b084af0c54220400789a2200c080800704ae15cc8ce42578a5e1e0c21282570ff114be21084230f16095e268880305e210dc21d80070c823ff412b8573202113063f9835f0fc90b2e6e7834d1ce10b166c081fc800f0ccc1628803070a001a162d1d307960ccc3c382f1058a0fcc081880b048a1f52162c2f123a6001c26082c50fca0d843f942c58fee0b143f382cb08b6114c16182c107de13bc37e836a85970f2c160881123a2022c1658c0506d50b163ca83cb004200641f683e723a220440628813011602bc5fe836a800f001c2ba854123a60b142aa836b04ae4042162c5750a820bc41e1853b100615ac16284190ef50b1616282c106b614ba2cac29523f115ae00385750a820b14160835b0ad515ee2bd861b0c223f4a2bdcfe30c2a3f422b5d1450a870efc7d744c18982474a003c5750a8615048e982f10cca001a297c52f084615ea297c7890ad614ba003c643078613047fe80e1000e46741df8675100610d439686ad0b2a1f6c3d685130fa116562bd85950f2a144c3c64595852a10648fc877a8af710643c145758a82118422983330a6515ae3c485130f051556321842908c2114c29882c505823ff40038355077f0efc40a87b70a261fe22a1c46108b606e42ab454188c2116c0d985568a6f19dc5e1452f8ad610d2292d1911eed145e14491148a17145c54644fd81b239d226bc2c30582135c8c9830f09f70c746bb44d98c6618ac5fb44d785860b047ad844b1f01134e15a810489a30ccc20a87f2898b0ccc26244c181c61302262c417082a1fe2261c4a12101130632191d889770a34291865289370a3c075448d8c8203847fe44779eda0d44702447381161fea236c2c707da1fac2128780875f0aac8aa42f1875e0bc2234c40508790f5e214867508790f2e070836a85e30bc43f243bf877e1fdc28a87b4877f143c28887b0861b109c21e42f185e20b0c160830d1af236141858d92861b0b0c160830d062e)) (q (ReplayFast.packedGroup 6 0x190c0db8a5b0c822964028851114aa1a3c51e82971fd61c82027c037036e03c40228035189211bc0b381cb192a01e485a8739205240b4605917f199245740158bb4806f06dc0788045033a31ec80e8035189200dc0b3846f0c8a190464a8079195242d40f181230e721cac027837d0b8e1214662912b195506760db80f1008a01440e58209033a03745d440798c8a100c32184090c161d8c03c419d88de191420186430812187c0b3819d04920f646508227006e11bc32286410e5640a4027811d06fa078c2e38485193a44ac648424988de1914201864108122eb45e28ca9216a078c39c872b2052013c63a86cf06fa171c29c84850c422ef41db8bc90a2a0e7c58d42278e72184c65186210ec5082601a840d0806102461e8c3f174205ac1ec41cba03a03c20dbc04501e206dc80e84bd1e3e32520dbc331063240745d640f1808a082402284bd006a05d40b08051036e072c2bf822712e203c42068a450c3e45fc6558c7b06aa0d7a113c1cb008a12f401a817502c219044b980510d1a105c4b641cb80a20aec02284bd006a05d432181610c8225cc028825904ce1a544a981cb126e07fc2db841d12d1072e02284bd006a05d4321816112ea19044b9826104ce089c4a28929043906de02284bd006a05d40b0864100a209641308267081207f449b81ed039606dc10e894504921a4410d424980a201140b084bd006a05d4320826704b207f449b81ed0396098420481b7043a251432187530d1e086e113895282c300d40b381611875072e32286410812170429c848b072906de3108539215e0e5209dcc27019e3022091c1eb199104860f58ca0808b06dc0288581006a09643208267081204ec5d08121176a011427b83330c5a2f240ff8bc503d6072c256892309e62ef4240839317520dfc0918a7a83972f2401a8ba104c2099c5d2821d02b224ca022c121176a160401a864504b20984320826702e2072c5e282f122e207f425484ab22fe08746dc80448397001c5d28bb5006a2e84323864504b2098413385930c3a07ac0ff81cb1792189c254821b14ae1f0c23284811b85072e00385cb041608743dd82491471048601a8ba104b2099c3199103058a05c40ff8bc5174a04840f581cb08b62f2209dc1b700a2160409d82bb059904ee01a8303036e0144136817102ae0dac09d83bb043630a41dd821b150e099c130821d006a09640ff80dd18be07ac1058a30843709841338f030436072a1ddc0dd0056332464a915d0092422209dc1b700a2160432086430c5a04ea1b5c701036e01442c086410c8604ec2c084ab22e209b40b886470c8a189c27386bd0eca0e7406e8cc919961cd462f426d8b02440c27b83330c5a0dac1dd826d0e020cb419181dd18f509b601a826704b207fc206840904da0f2c0ee844507260d540b2864112de25cc49589650a1e3392136c03504ce09640ff8cc902ca09b21e5c40908060edc01a826704b207fc0b2893712d607ac679839f19410eee01a830286d700d406685810666440c1b5848103ba13cc380816504ce0984256821d0812100c1db864312ea25ac4a285dd18510dae0b2858109ee18b48818cab196e498c63b435f86962592181c0dd18910bc6316922883db00d41788c5103da3002178c1eb20f509262708706843300d462981e91831072e3138436836f00d462680511772059401581cb18c6011c12481b705e2336438586db2052457466b8caf065a0c8c6608c7f0c5e0862178cf03185509260e58035189a2ee40b2817512cd072e5dc8c2b177209243b483b1039509265dc8249006a096413382f1060645fc0ff803b014a03741c68cc085e301ec1814249977232640248c7f0a162f8401a8c4d02ca32bc63e9087231101de0238076846f00d45d08647081a19045c8802f0236041c5de81890afe0bc4298413982720cbc1908ba8827304e45d842198c8a1904245871a841b00d4237846b18a10826124832f066232aa0dbc4470c1906c601b870482a72d6c50e853f16a9052e3988a148247161c23c860f138229e43ac84e30d4e29dc288823680b30d643504051979a052c091805119ba01640a98ca71e0611b20a9c03518ae11bc0b2802b063a42d406e8739199a40a41044059806a315c0288cdd08de052c0918059179a059467b849502a64074653831d216a034c06c8737186e3074835807b1dc646b20a9c05119ee054c31b8cdd006a315c5e6816518de05d43a7835f0db60ca48148c8d205a45fc60e415380a233740a58123179a00d462b8153041a329c10c810d036214343918f0d199a12140d581b7066233ac678856116390866091803518ae2f340b28c6f02ea1122106c46f02ca00ac18e90b5153a08ac8a441b1821a054c0288cdd0296048c5e684b90a1a4a1c2458c37191a08341948a9c82a7014466e814b024600d462b8bcd02ca09641338cf503fe07ac52b8a3912820c74198820d02ea329c666836b186d01465e680510296054c67b862b086d054e003814b00b200d462b8bcd02ca00ac3238267081206c43188cf522ba1b342ad874f18de0434256909d02a506c600384610296048c01a86470c8a096413382c503fe295c51c87c3041608346378c37095a4a1c2328ca709023aa2091c60b024610dc67b86110c2e33d41628ccc8247182c01a864504b21904321826719ba048c30d8b87199a) (ReplayFast.packedGroup 6 0x120e1478658819311fc23e8650801b003400480c8826f129c241817321f501d60d08075218a04da1c9c393082a25da1c9c4130726261a1ecc52106b90e4e15a839281431a1c1ec409f8532027a010c0210141122e071913488970c8422542b9851a0ae21b6c67306d90a6e088829a88ef15bc9224473854640e208fc1ef023d096633d82588497147475c41a38496068a0b0c2a702c111c6132918688db06549324393a2620e4c90782be87271124898828f0b5e3ffc1c986f704721654817891a872744c4224828f08ca264c14a8ff301de02ac7f784490b5e4a4462385cb08da0dc41f28393077a077431d446d852a3fcc07780af131111ae215904903060bba233c42b05e30a0c15282f0861f077c2c842f18cee0bc418744658ce21d12230c67321e1116e152867d2309112620b8990859b19d416644478c8248f2218c02f20c24192016c47b00590ae6087810b0861009615c80252005110e214866c801f24fc00744318a5a06621e5c251021e042c0cc81bf0796040421844379c82056c719443188ba1154086810b06aa1a0c3ce84f11ad10f2e40083cb0813105c40643cb8a5a10543f84305848a0c121aac35510190eee33d842908790d562128784860b08bc3e4401f81c6007a04fc0ad06a9023e1f0830c803f190c1589002802f0a9c91a400f8202040c00784310ef9003e081800f002e08e421287dc802f0eec007c08f07de0fa41f9809f0796005c22e830508aa003c782801f014a04041e3808b011a1df21e5c7bd020608e43e743c7878e0f2c74c83231d210f2e18883171d250f1e6948d27061634aa04fc08f07de110c3e0408f82020f2c007801f013e10241e38437011e110e08182390fad023e04783c90d06040c21e84270885023e3418103061a023c0768017003e031473a80af088708e43ec4437886e0f2a1e3c683078d10de081843184721dfa204c40907950f1e2d783c6881303f411c81030f1d0f6621e83d38a4242821e5c1010efa0f2c20f87c08797003c00f918f013e1a0c2d783ef078f272c1cb43bb884a1f121d0c69b20210e5631384f086db14641b6866d0802404412a850686db0944808436b8276410a168c5f705a104fe09f903886cf0d9c69f80d91ce50d9e06780d31a550d7e85d8ac486ab0f1c8eb4183830645e2181c4e102e90bfe2f385510cd10bd662786f685e3016433542ef8bee17cc0284099851e0262168c42b0ccd0b36214866b00b219b2061c02b02b6011c0619112858b273c21e83ff235e0e5a14dc4a90b1a0142136c4290ab1099e18a83672106434a016c02d0646011c35b426180c60bfc8b4413188ae075c22c844d02610166257901109fe016212cc5eb1871092613b9254846f3f241058f48844f1c941d287608433181477385fe841b122c32c4007800e25f2104c00724b907b60038fe883d3001c2d341d5800e42a20e5c0070b4506de0039200833b001c8a04161800e48220a6c0071e0104ee0038ed88273001c2384135800e46aa098c00719bd048e00385468243001c2a5411d800e467a08dc007233503c600391988127001c04940a9800e427a03cc0072119016600380a880a3001c2324023800e008a026c42b0bd2199a022c31506da04c2000c00100a203c403c8045009a000402882bb0c52103420182610c82190c204843b009e15fc223813916fe03d408d83e5020a0164813411b888e2dfc09c8301040a11343768c65065e04ea03cc04d008a12f401a8175008a01340b0800100a201e4022804d02c2190420b897280f310ec4b6404d806a099c12c804d03fa046c02880010c8201e40f68a590876105c529404d80a2000401a825904ce01340ff80798c5e03c2026c051008a000403c811b023a1904090820d0c86013c078855f0afe15e43058629009a133c39c9029024608340b38237005645748328be903163392091c035187a03341688bd4824318bc36b411d84c2099c01d838d1e0a113481b801500f6408410f862901e1046e022901d088d03c621d82bb0c0d01e602880010c82190c0dd804f88761d4a026c495092633ba000c001008a00d40b3816b174100de89e821f02990006078901d000e013c01b81b701e2043402284bd006a191c20686450806102403c8001187e125c08d811d096e119423390b50e6e41ac17a804d17d90476204840d006a100c61f811b076e2c6431d917f01b6300208dc035073a0e7c1d08c5307a6307a000c007008a03c403c8037036e043401a86470c8a0964201864304ce10242378001091645fc23281fd092212dc26a83b70e7240a408d893714b6294408e8143006628c42ee8c188237001c022846f01e201e40db86450c8e043401b8001091611948bf84b7009e086408d839f05dd046e0f48c068003001c022846f01e201e40278037036e043409a84bd006a191c32282590806190c133840903fe00042438465092212dc26a83b70c761cdc58c8971163e295c835814302421cf454e839f05360752000c03504ce09640ff804508de03c403c804f036e12f408d8c9d19ca125c85a81eb0e721cdc52b902920d618ec08e873d000230bc17a839d07a5046e022846f01e201e40db8123024242d439c9029023607ac5f44123806a099c12c81ff008a11bc0788079036e12f449b8a570c76172c0918119136a40a40e087390ece42d45cd8c9e8247))))) (q (q (q (ReplayFast.packedGroup 6 0x1492249c4512131019e31c849300ce18fa299c53313c115760b58d728aab063c0c9826e8a9718b4101454789d618da2a1c245047229fa2a0c297052a243a29ec3f323c514e61f983ba84333dec10c453393120454535452fa42a008a292c2971fda2eca094c12903fd14360eb8c408a17133c0284507860e2efa27cc1df2349138615c851f0a32135e2f685e300a1135616787cc89a30aac2fa866e899f0ddc845436d8a8a0db2087c42d021d11ae235849a80b3198402c44c585ae12e64e9835688d700ec8bf90350905119e15591dc85a31524168410f821e03d222ac549009910261a28050879716f47ff411b8b42046a180c68317850b961028301089a0024172437f8d0e10f41ff85af2516273c384839686d70b8c170800924e90d5613a9254860b0fcc050409b81363fda059c5d5053202cc32b420f85560752061c20f01850bbe6d9815f1e9d082e28d805083d708ac1178a46836300f42db902480a70dac0d880530c6618b418284e1095212b430581eb1e8e3a2c35f8f27041600f462a819321b208c4177420b9dca05946b341eb8c66118c0af86330c5a0c1427084a90c1636a469686bf041635e40f582ee860b12b47a2815f1b4d014e1b5862d0362014c06d830483d700f40f58c54860b12b4746815f1a6507ae0c990d880a706c41e5836b095212b4248860b01b6014c747815f1a69014e1828053073e161c10581ea860b037469241eb8ec243e20d8c3cb0c5a18cc1b584df095212b422684910c160c141aa8409046211546a58d671ade07ac1cf858708f206c42ef8d610eb600ec3a8837f0b3911560b280dd1dc90d5625384ad0c660c1422a8f4301ba35b2182c3cb0c5a18cc1b584a70922182c029815902be0d54105846708aa36941828dba88cf014c23183051ab51156270845486ab0dac0af815909c212a4253844d1aba36f41aa906888c705640af8d5288bb0594772437f86fa0dfc7828d6088133d1c06e8d70879712ac256836b08ba10240b28ee109c20f2c01c9151094e0d54797445d8812057c1b5445580720d548a84409895612b41b583cb09c2129c6c58d6302b2353c5db8d890ac6360a1e5c62d0c660dac26f84e1095212b4255860b0796358c7988f331d12059435f8ee11e4a3c2c8128b971fb10f2e316836b0952129c255860b079605640af8d8d1b1e34a46a786bf1aea13841aa8c548797057c6c543558576137c26d81b306aa19c40a5435589be0f2c204835508aa0a5c15b86f71fde2ecc50a445584ee2c421aac3cb0812137c26d8457089a06cc4ea853116220a5c15b86fb0d561be43b681b309be10844e684df0952124425e8511082e41c400585690ada0da42c3853d0e2e1f843f183550d3e0a9c09885971499102626f8ac88797137c58884df0952129c1e5837316250f2e26f841716150dce33d845286d7138426f896686ab0bbc26f84e1045a259a182c39f21ba43e2178c24112890bbe26f8a98859b2c1c429808b149d003e00784b88573003c1b9425f801e0bc2126c00f08cd090e007846a8413003c1b541e9801e0bba02cc00f00b1075600782cc8263003c0984007801e001a0e5c00f041106de00789c8833b003c0f4418b801e07520b0c00f0395053600781b68277003c0ce4139801e0582091c00f02990486007813a823b003c09c411b801e048a088c00f0241043e007811c821b003c08d40f1801e03c2049c00f0125042e007873280a3003c0284023801e008a00bc46f09e9003e00781cd002e1e7200fcd6d02d23d3200bc00f002e15fc2be84d6802f005c007810d003e04442c08f52803f005c007810f0aee042c0ad8d19003e36d2085c10d02163ba4718801f1e35044600b810f821a042c6ab810f1e96056c6d6410f82d205746b540258512171200bc00f09a2003c00b84cf0aee135a00bc10d0216005c7768e37003f003c0dd8024802f003c0e387b3021a062c683815b1be5003e231845d08aa0434085800f0372070c2ab8805003e043c00b84cf0a6213542b1852f0199043e00781c90f3900960d087b8803f0aec0074017801e0a0c012400f900a1f4c007801702020d5200bc4091001003e00b801f001e0414070828f098a08bc3e3400f88c6117422a800f0cea043c2ab81b509e2135c12287a6821f003c12f874d098a0c1200fc0170222007c144810e8223102407e8800821f08e43df4017901e1f4c14b824d021a043c088853f0f7206cc1e587b30f2247e411780170ded044608887d3101e040414b88010cbe1de4356841523d247e43f8880d05721eca088c1110486200420c87848487003c1aa4111901e1f4c088853f10121ee40da82430f390f2e086810f19cd005e00b87c68223093422e8455021e044440484f9037e13c43ce84c919a63f3434a83cb088d13e640487d30f6609cc14b82b70dee3fbc8b38f97185a1e443fe91e10f8d13d6031843089cf3ddc2928fab0652367a26bc10d02160b0226ac10d02162692268c10d021616046b444cf821a042c7ab8f2102b636fa160c2c122523bb40b18f18898b190c155900289830a147734443855e110a012c6410576009225cc1cb0126479a257cfad029e199a0f6c6830ca1049e09381ec894b3d143268f48833f067c0354495880241521b9c5af0d024a2c28f85190caa18d412984db06e60142249c63910ee18fa246c5af2201) (q (ReplayFast.packedGroup 6 0x4a60eb828d0bf2048407881288347068c377447f855648e221ac2ab207245d42d1866e875346ec1d484f083ab0a240ea43a9851a14a423f8658864f3d9c7ce83271b29029e23789ab005e029a1b6c0cd1b3205a47d34209868612ac19e409b8b26026a00dcbf700361812095c23b02561a24332854d06d904ae2b58209047610541d4828f01fe10d4232812b24cd10d610481ea8753082420a83a90456106442d43a988322152104c67d0a9a0824332823b0d120db68fe920f24ce09142f543638ce60db4355844d0975082620a88f30826105411d86650ad615341478209237216bc56a823914bd082601084150ad615341048b23079a0ea421a86ad06c50ea601084150a9a2c8c3938ff324fe28fc11f83a88413199411d867306da451478a84850ae608222b5c665082a03fc20b9247047229922a6c0ff0cc912ee2a4820887532b6493f88f884771a8c11d841500422c8c1bc841515410de61e683a8847708ec1bc8665097603dc20a8ad30a9a483c34b8597015e42e4120853f0726143450c454d882a15aa25dc41506f219940108ad7082a008411c8a61241e15fa246c5bd24450de607d80ff082a0de420c868709750de6010856c8477105411d866506f2162a14cc29923ad0de69078a67047203fc56e423b8cca03dc1bc84130cca105411d86810a2e123452f8239039e499a11dc66500421054591858d01fe1624907854d11f208ec469454da17615322c6c5eb2176165a2c4c8e521762b621bcc415082e2cd4332837901ee23ea1d4cc7901620ea21bcc021082a2ce41e680af0542195c2e885dd16862a941bc8a65047203fc56d454d8472298a25dc8832176206200dcffb0a8a15345fb82b101c6190c2c4858d097609bc00d81868df702c405788d88de3423c1014547851216c45e381d70a3e14648f881110a8d1b6e120892e8daf09145ab4691882e2d6200dc01b177d197e14080c7037a075c0e492208c1b08f436d45c981fe2b821a6c18f0699111e0eb82a901c6111c0be828521da17221d4c5dd075117262d890e1243e04440a691748af315cc2bc914485734a2c15c851f0a320442275c63d043e087427584db2159008620a85c90cbe00843068691017215aa2ecc241047224e2095c2390de102e62f882a701c20a1c09881d72396454c2ec910b00a202e409c91f70256008c0ff818103e11836306865e8b93105432f85c923c21064117885a8cbf1b5c32f46f1845e28ca342c6850a2d1bb62898afc8183030409946e3918e145448b46e1852e47e236fc2a7212104fe09f92228db706d445846d9955e08bc57245c98dae44ba15fc2bf047a172236bc1b900411b3e28988a88d1f14545c546878d0e494a010c4150042106407f88788d0f2be443d466988de0c7414f45a3896642b229ec50f0a262322130c413169900b60ad802c83ef009c13041f183ee07c227cc2850b45084e346853c80ff084c03f4291852a0a4222ac67908a913862f284f8827f0a9c09f4131854e04c2244c315091109c61498295119d008620a8687082a1a3c3348271004213842098b208bdb091458742718d12105432f8a170d1e0fac1388b2709d21a042f6856b84722972138c6910b8e2cb4292827304e209044eb8a5d0ad625da362c67306da1aaa35fc23914e51af612289e68d77091444746b7882e224235ac23914e91ab61228fe48c5318a456946ab851203c432a46a784562a3a2f6c5b123962f1c31a85ed02190d8e572836315a51a5e20a8413166119a63348415142d19a634b868f0cbe105c20a8b2b08261054351866908261054332828f0d4e2c9c2928c0d04e214248278a5e8d4f1ca48f98509181a2cc2351c41516591a7e1228b648d2f1a2420a865f0d1e171c348c22f15411a3e32f860d882a1832112c24514e102a607082ab0bf610ac884864303ae3b9c04b8091124a02a425980c104491a2620a8687882e2caa210c421112119f607b86648cd313845904667852647e2332c415083221e232fc41515a5022e0458a428c53108c43344e187ca13849454621951e08ac520461b93fe143c500461394222bac307c53f15c918361228b288c0f49bc2dad1cb0b6a0142099c18b093500e60998039093517fe6308fb68bef11bc14f40c38946030a2f7c01d1b6517ae20a841316650f561ee83d5132d178e21591088bbf0d0419e848120e9176e0698ec488c70be402d445d8bb6118c22e43818bbe176c2f181591a4a0e046b045e39a9a0e0469145df82ca057c7728e791dbd176e2318d668bb305140609078864b0cc41928d768baf12d425483408bab0dc41db805721ad0a4614b829111c5174e10b82b2844f128411345cf8246090a2e3c42b0ce2453a2e2c417083221ba0bdc66f088e12cc0bd855683d7171c0f585c5152d171e0f585c68b9b030405c80228b8f091411c8a388b8b08fc51741eb846a07aa2d1c2630bdd08960eb82248a3b14ac28e80508abb168c01142ef8aba0bba2e0c5b11ffd0e261ab838906b116fe0f9844683e300d40f844fba326112c27d8f5a89cb137c27280508b4f468412545a3815201921bbc3770b21162e209858a8b330f741ea8b4e8b2f104c20a88f48b17105459b458785f20cf2052c015001202922c0c11d0cd115fe2098415165d15d63388ffb17ee48cc2f081228adb106420a887c8ad716c4667456184e2) (ReplayFast.packedGroup 6 0x3c229bc5d102fd0936501824d0cba105c34280ff0a6d0aa687e8546849b006c32e8a2101fe232c12682a90cc914de20c884c8553070c07f86730a6e075c15445378832210c736884e849b105c1ee854d119610cc51180ff050219dc29b824d0dea404432f83f71daa02bc0568a0d0afe0e1214cc0af07ba0a6232ec01b0cb919ce20c84131091199620c84171099197632e920f225d19762098a1a8ca703640698e768bd735240678d368ba319cc37a45bf883a2b7a26acae9084a219a00dc01b083203ec07b8866881b10348f742b188262b7a00dc419003603dc42b417f851216fa00dc01b083203dc423409586ea025404083968037091400d417d8826221a00dc17d0256174400d8fff0b7a1354158817e89ab14b407b8bbf00f60d720bfc52d1ffe038c0bf401b8ba217ac00d82890b6219c43298ffb23f6135200dd1ff003519362098b508bd710642f540b5816a0dd20bec17d0ba10ad629683a082fb19340be82b50866197434d8bc3025519762e0812a8c9b071c0be45f197662abc63c889a82fb17c420c817c8be317c420c80f70c0b22342d185248be310642c485eb81ee223a0bec0f7112501960be80648ba303dc2e7c4190d6d16fe2de86f523da1a6a2d1c2731071165e1bc8ac08b1b1794916458b84e614922c4c6810a2d15d62098a68846708cc07f85748b031f3422690088aeb001c445842516c115b60b18e248a930cbc0fb44d387e20b5c82a834506ba484426244d186ba0d6416e8408886b0c9421a444783564722192c447064a0c9a223c31f06560cb46bd43199b2a493418c8d82886b4a146c943a99fba4a021b1c05701890d3623a901902e90a363b780cc84d30684135425d84ba036c06e8d3084bb3a9c06c8da482ff330c1a685be80f701ec847417b8a5a0a340cc817f04d209745e18673036642841d48d69029e05ea094c2ab051a3ab40cc817f025210d48ba8f09085649f2003c4d301f6001c269854906c61344223894c89a7001c0e184d3129a15260df800689a7001c0e1810509a2001c1b181d70b62120c146819503fd134600381bf134d0d8e00381c30467165c57141c98306072a003c00704661a0428b81c88467001c0e78232803719cc1b182891ff60b442a4801a899f483c0824411851243ca0e4c007039e2b8c0e48241047224f2119c9a703930734003c00716b905de8cb8057067902fe84d81ae813f15c49368122800f001c07d8176802b0fc4262400793c605dc0dc8177002a1a1400a800702ee244c05f881f039222e404f823311bd027e0eb848d083e2422003c1770372027c0bb86850822001c55690510d961ddc736916d145510460bb809f01fe075c445841f16960aa60e4848c800f001c5b1409f82ee06e400ac00702ee2d8c141809f0caa07244788a6d0ab200544c581151e41027e15d8176802b14fc50f400782ee0934003801502ee19dc37a80ff23fe027c20f8b4a802b001c14481d702ee03fc92081c9091a197c0dc9257070a44f400a800924b1001e0038a6d15c6072411e898a82ef001c57140bf800e03fc571400796ba278c00385d0817316f4903400789a202e459280bf000e0aa407182b50b2e0a240eb83a12216149c09f858a800f0aa4071842f02ee0a240eb8ee7221607a429381a7000d07a693881cb0b76154400341778aea2a0a05fc4d10ada02fc15480e3107a0ad43208a1f052647e437c86e503d2165c20f828903ae0e842848b4b0b7a05da05fc4d1085e02e459282a901c61904269828903ae3b9c7e28411099e2efc05f80b506f62a4c2dc851b0afe014478784b30439134e8a58a8289a315b426943a185121ca41d0405985120abc2dd8058899f4304268424386ba0d6416f8347004504fe2d881d7022204fa0f4c8a70a4a212a090c1210a36149c2e781e90b52133a090d2711896072c2dd8551048501662d48059024640e40c1814701e1016602c8183024104ee15786712466160409d82530b12048c0c180508b1319c42d0904c8b03115c2a885808aff146c29381208adb278c2c4857f01ee23fc07b891523f21bdc7f9856d01ee24548fc86f71fe603bc055858d143e485411c8a6d03ae4414099458d84e614945b145898b1647f42cb457f81722c9225dc527039502e605c84bb017215fc07b89108aff02e42bf822f157115fe2c580b90b122e2414789fb0b1a16c439481d70afe14240ff8a29022606360bc86670dce06322c6c23915011626147846508362dca05cc0b913c515fe0eb85b10a1a488a05cc58d01ee168c05c8abd23f21bdc7f988ff0adb414455640b98b1a03dc2b685a3122a0a3c289858b23f21be4372857f03ae16c405c81ff022606340bc8a1e8aff23fc2d1891523f21bdc7f9858b0ada17c413980ef015615fc8c0898b047a29b22b6c5a3122a0a3c070851304e6162c32091f90dee1be47f986e50ada075c2d8817703fe0a9c089818d02f228b446682c3144915b62d1891523f21bdc7f78ff304e623fc608856d0b1229f22d1c5a30b1517461178aac8b4747fc2cbc23914d91636211888a8adb15b4512458b848a2d7a2c4cb810cba48748b385cb015614ec11e9005133900e61479147007115fe50f8b630a4a2d722b6cb810a4a2df22a3c6810a8d027e40f885d1146225404f889885a319cc16886c48ad719348f8452983b6014225dc4231141))) (q (q (ReplayFast.packedGroup 6 0x13dc0258fc91b56382c7dd816b004e1c8c6d58f8f0b36130a010c073004102de1ce843324a20fec76a8f8f074a3f2204fc12b086600041ce81e3002603ec0da869d0d3602dc14482ad177e111c05e85bd152616e41e5809f035e098c91140bd977e111c2178289055a02f424580f70ad605fa05ec26303b611c40d783450aa212ec091405983ae016491140b78c861904349400181f6078c00981bb02f60004326407380ae0b5c82a835d20360d14226853080430b5c82a835d068a124c298844d08fa06da000c4330d3a078c00982ad01da038c0cd842d004247948f080bd016e485408781b30002055c0da8185076a1c8c0258b1707aa0bdc16d82ef225a0d72025ce671c163f247a4823700c6012c251807302790616219869d0b3606145878245159100060f18013004206cc21983b1036a061400083fd0eae090c04e82df068a484480a418585b60d74902833e82f705ec326417f83662efc2178289055a49c462585bb0b5203c40f48123001a3c3c82c84b7035e098c0da920c82f703dc0f1801308660084090817f02f9055e1b8895c81cb11442268608815313f46a040138152004c126801b01ca1a140a0c419082e03fc44840e5879a0a041ce8141053a02bc32b85cb02ae0a8c0eb8187070a11cc0de8055018a03940fe80350aaa05b49064157879a050414e80af0cae172c209841702560e7421980c702f64a3c0ab81850382165c5c641c185320d7a0c2c2a50cfe3b54335849507f505ee20c841702f6061437a8677241e0a7460886cb0eee10641ce85f110c20a64456418581fe217c14c88aa82f70a7460886cb0eee104c20b80af079a0e7421983f71daa055c33b817b16ea2ecc5bd417b853242ec55a415796f20a645594141828205ec15d86f4828303fc0e940b981622372009c0130152093400d80b882530a1c07540b9817204a414981571822105c7f986f70cce09042248141241e071c2084141838205020abc0b902ae05ee907826082af197405cc1c702561624144846123da16f405c829302ae30442098ff30d961bdc3bb866713de45dc4f9415782560a248f685bd03a604ac2c4828923da16f41ce843308a902e60c2829d1822104c3658aef15e61ddc8bb4013802602e409485cf241e105c2098241037e2662094c4f90b8902e600980a9049a006c219810501d20f341ce843302560d242e083cb0a5a3ffc14582b507ee06fc0fa81fb025205ec063825f0171004e054824d0036004c0ab912e831b2b441b28afc82af044c9078141853a30447f986f70826105c375866713e1044e907865c8027006c2198105241e0934089829d002602a460884131fe61b2c37b8777028247e44f68bb313e505065768bb315e5044e0a080130b6210cc1d08509051202a4126801b241e055c0eb81ff022606140c684131185061620988e882af006c1268185045e055a0c2c8d906f223b20abcaaf117e162c471414181520e7400984330d361bd41fb8af701d208ec0e8834902ae399c6d58e0b03ee456c18481e70b35004e00d8433020a006c054839d23fa0934009829d01c20a240e88157241e2bdc1688ee70282495c78480ab0b96195a0a0c1d7051205b40a0814303fe07f40c2818a85a304ac1ce80c701d210cc1a4920f15ee0fdc12fc29d015e30446ed8d411d8a387c36481f70d520c5c1d34187853a0e7405786570b9645d493e9038802747f40708289073a483c0e88157025603ac05c81d705563b9c20683590a3615fc0c39175002642aa05cc12b073a10cc1fb8af7018e02e41a480e91bb63b1470f8d4103ee0d9448040b991c2091437d40a9815202e420c80ff111102e605481cf049a097c20b80ff05a200840be80b91526142420c8873112622341b2874684bf03fc20b825e89c71094447425f8856097c16840c18182241a26ec81b084a2412060c53f120102a609580a9018213742c4869089bb030405484dd09c6151a29bc4251111138e907841708262dba26ec4330a6e05f422ac28923da14841fb8359232a0d1c1a2813303960bec26e83408823106442040c1882202a406091f30b121742060c01b015203042e8920f0b9d0b4620c8890818310cc168817f018205f620c817c8823006c89743c1a39619e42f48455009a15142da805109c618d2130c417083220820e9c41908262072060c0e1051247b4168852107b2071c075917f21420d640fa8407068e0d14206813303960acc17c85fd01820f02054c0a9049a09842a68af50256074c20b8b8283a70a4c14485b10b82196432a89f702f209cc33386f70df21bbc37281d30821153609582610152093457086910b8247fc2a68419113e162c41d454da41e104c4f4858b16e1133e84584e484c3133c13084191119098605484cf23e60982267c0a9049a006c2a680210866181420984cf082e2d42302c5c123fe104c3328419241e1814449466596a6162c4ef465f8832206a32ec4170826242a2a6c54d0832219a2a3c419082e2272054c01b049a02a48974467a36e1c32054c54708ce193490780a90ba113e690786ea81530a1c01080eb08660ad42968fff015215340df84f903f605ec1c944678a8e119c326c6d715c1174620b864c88cf153434f920f053a174437b8ff31fde03bc5d9841301562d4c2338bdf155117468fc86bc8a9b483c1584547a41e104c47e4185830a) (ReplayFast.packedGroup 6 0xa3c8a2851b033901fe150829d1425019e1b28ac880b3186c4ee404b85220ada00ec5ef02ca007478c400d83f23c1a000c00103c606cc0094001801a0002010c34509c9000620b8067016e04a4048920f0002436c14380e100b2012c03f81e3002610cc15381d7221604e401081ff0302008c0a29105075e40e405586990b9604441e282ef217a04944d7407f88261bac1178ab28003000403380590225019e000843300cd01ce1f2903a80b304ac02580b503c6004c14485b10cb2146c09f868500b2483c158822f08262aa202cc04b0d0a0004897404b825600040f180130866012c90781b90209012e02c81e3002648541a48001086601cc0dc810501d20a1c86d80eb031605140da807f07fa2c5c27b8fa31b56012c1978fba80ff10cc184807f07ee2bdc025ce0b1cce36ac02581f680ff1734231407380b20004219807307ee2bdc063915a80e7078c00992150866000405b8105050e03ac0c590db01d201641a48073055e48ac215854f0aa219ac2f981b50356012c1ea807f07fa13dc7058e671f4636ac2a48fba80ff10ac17c81b700fe177a039c59903c6004c0da807280d31b74034407383c6004c2198001016e04140748059069201cc1fe84f71c16399c7d18dab1f7605ec7a0854880e7000402c80b7086604140f18013242a0a1c075818b21b6038417c809f035206940d5807302923dec0f88601077a02740a681b70306112204fc04b0826027a02cc433000201649078067816e041202cc1e3002606d40f18013086602fc03381e30026016405d406783c6004c0da800101c6031c05d81e3002610cc0dc869d020a126c90a8133051202d407090db20d203b40c180e500ce052429440e58306485409982af00b603940d780f1213503b61578123034e3dea072c551096a0bec824846b0b3d038e21981e3002602ec09080bf83721a7205dc4330d3602de0f181b9002502d6226844f0975027e4a48997133639b445a407f80fe46fa04ed1cd00ff0ce423e835c80e7015403f901f2419019e2b5920d039605240c5402183ae1b7c01a81fe8003078c00981b3000200360f181bb0025000609581e30026000403981b5021e16dc156809d001a027c8ff8bbf088e008405a8067016e16ac787903b0aa211dc26840b78b6e179c2f0866109a206bc19b909a816b47fc2db84d9016a31541c68202816b0d7419b8d690891027e0f1801300e600042db809d036a043c07d82ad086602d405b80f3013e13140338e11237a072434c40b78b6e18fc34c80e3152502d60f18013055a01cc00085b7021e027400681b507e202dc0799151013e080c8de838d06b9027605a82df013a265205bc1e300260ab403980010b6e043c00681b501f610cc05b869901da18dc072812f0406426c1c681af096e1824249835c816f078c00982ad00e600042db810f001a0fc40da843305121bd454985b90a3615ac88d80bf066e098c0ed838d00a202ec05b901d096206ba05dcd69029214ba05bc0bb016e13ea006c2df013a003490d8398817706144b540b583ae02d405d852e81db03b40e0410f87ca055c08741c18ee218da039c12b03c6004c0dd8072830f0c5c7c44185928a0de44ba417f8c62080a0bdc19b0e4606ac2cd8f8f04d63f0a0a6c2c10e46066c16081ab029a341c6f581691c1d05360bd8db31a3e36446cf814d1b7d05ee0bd8f951cd63f347d5831704d505ee0b48e37019a3bfc790814d862a09aa087c2ad242a043a039c0f700e503d632985ea81e7098c12a80f280e700040398517112d03ce92f907e81db129c23b8e110ee2154c31c83391fcd02fe07d86990b620e848b0820280e700040f18013086603ec03980bf085e0ebc0d5847e817f075c0d9869905120e840da856a80e701cc07b800123fe225a05ec72f040501ce0f18013036603ec00082ad08661a6414483a10a4e06d405f807309e6027c131856a80e7078c009843301f61a641d08073055a00040d981b5017a038e2d882890ad618ec13181db0ae2182425b81ae817f078c00981b5086603ec34c83a10a360a240d98001017e13940ed856a817f10cc0f18013055a00040d980fb0d320e840da8073017a16c41a0834320322e9c62a80be817b16c4144864101ee18cc1fa856b03b607641bd80bd01ea10041ab8c550de102f607180f323ea0d4c19f40b786ca2632039c43301f61a641d0851b0a4e00048e5805109ae078c00982ad23ca10b40da85b1051206cc071856b04c6027c31d83b100e5027e26f8e11095a06ba039c4330d3219041f5863307560d4c03984fb06ca1b62039cac9045e0bc2000c1e3002606ec000812a80970bbc8a8891e8003027c000839d03c6004c15680e3033610cc0258ffb17ee2efc0d381ab0aa2141c10c8289050a06d4039802124a20fec27b8f491f1e166c177822880e710cc1fb8af71e923e3c2cd8dab02be08a2025c0f703c6004c0da809f00020e740f18013055a038c219804b01ea100420180731dea48541ac8357172e05f437a837520aa0b7c853925107f613dc0118fc31c1636ac7d18f131f7601047f84073873a078c009860303660d641ab848702fa1bd482a8531016e115c102404b813e00041ce81e3002610cc0be86f5009606cc90a814d013a0b7c01083fb2219012e0be809f00020e740f180130c0606cc37a80ed033610cc010925107f6)) (q (ReplayFast.packedGroup 6 0x12cc2684071848e2c3a02ed15909ee01746a78d0b1aaa0c5402284c9161d01768ac84f706920624038843b1c6e3bfc18b805c80e3456414682110432017471680d51c310176071820911de2c3450a8719097e017403886b900d6379210cd1591dee03547584211a2b242b48d9849102d60826021913701c507a60e381bf0036057c27b8d6903d107e66a581351a9d07de0668f3723d635920fac1d3030e0cac1898d86830f0cbc196818683d3070c0df81b883b3031c02d855c82bf0fb416b815f0989074e18c924d06620c6c7c0412982520412071c317025d006e0e1801b037e038a0e5c539229a0dca0e4cc450383449429c8db68373255c0dbc245131d05ae0db8d4f02d63be20dbc16702ca361a0d7c565008906a61cf81528303060427d844b04ad069e6938d2b064234ba0d2c09f104d06762128858833709041238231152d042619c9102813302640844127848a090411789508177049c05d418d884a21b20c2c2451351060e68283171bf5060627d818106460c2c6c341819af60c5c7af40cb8196417c229417d9fae3f342b38fb082bf082481e8342826708147a884b106e501a6034822f003503de07b80ea8243001c07d41158abe0452071c24101c5045609d85351f5e03fe1b0812081f336140af8f2c81df3e7c18d8d96815703f4060409193ca0244077893f13f202ac92480f901fa232207cc0ef127e14944d98297230626fc0eb82a70c32445a055c0ef127e27e405580f91192460c4df850d0db502ae05580ef800e0452055c93f13f226cc5d980f90eee2324365916e8123109441c80f7084a20e4048810101fd0246212883913ca092413b8525052e1bdc7f98fef01de1c8405585cb0266454c08080908267040409940a9889a480a04ec0a901ba036c690405980b205f4289809c82fb1a3c5a0417b906e144444241618a7a230428888fa82af1b8c47b414d907e1b3c440414986820e5c8124147810a03d20a2c1250a15048e43f812282571094211812a828315cc1ae413f893a012484b4001800208ca003c001000d04f60008266808b0004022413b80022cea09cc001129904d60009126826700044d8412f80020da2095c0011679048e00088a482430004592411d80020dba08ac00113f903fe00088c481f700045b040f380022d72075c001111503960008b4a81c700044c540c180022c2a05fc68308790296322864700a10266550822d15a5024e000871d06dd024600089bb0bba27d2034c0011559019e01c85ff18c2185c7e740398b261844630861d1f7100c621a80bf00620c9c1918f6e80630cbc934401b80022b8a00ac5e5061d004e4e885110a1e2762007c5110a1e270a000c0010832004c00788568027106400981b901c6003e007800101ee23540098015036a09041c94015800203fc520800f847203fc20b801303761a9c00a800f0476004c158801b15d2485414780990b72126c2d7904f0126146c088913b00a22b841f285cd05fa41da00dc415001e08ec00984330d3600c45749215040e03a40cd80911e2a451424d8491028e164c1c8838f0126010400d4031801e08ec1ee83db0b6604bc567401b9eea382c2528e6700c600c4034813c802b0294009822b003606cc07b88d921762a5c20980151521006e07b82b1014a004c00d81b30c1a0056007823b04220054269818c802b16bc00a806680370ac41be80a504560f341ce8001082a003c11d8013033610cc34d80c11e2a45145e18091051e00e42c98491028e4854075809320820e440208e0b1e2612947ba803108f60b52009c01301f6004c00d80e50832038a072c0f70027004c072865e8027039400988d501ca08e407f88e681cb1064072884701fe093411c8a1081cb105c20c80e502fa224400988570472219c57c811481cb004c09580ff023a03cc07286bf15d103ce08e80f3002604ac0908123026604bc11c8a6f149a2ecc1ed8365209504ce5aa856114d5048e0098239015e42e429f8a6e824303fc09581210b9204bc30780671592459c1ed904a824303fc057860f2171047608e8239002615d208ec0ff056103ce009800f0d6a029607f8aeb001f000400780f3014a04ac09d8121023a003c52040a58026029400780f3882e29ca052c0f3024604ac33884190026003c42b822f146a171c052412381e6004c090c00f044903ce007811d0026290204fc42515d1003e20c8239026608e4091812b013e03cc2f4842b01c2190c1b8875707ca0edc1a283470baa003c04984b1249e03aa079c11d0b7e04745748123013e078c08e85c70c41027e20b812301e6027c09040f3823a048c375812b023a19c409d80f315c104ce08e8866825f41541a3921307c60b5c2c38092824708fc11c811d15cd0486574811d8372047407f80130832215a08ec14101fe047457c817c823b03fc20c8115847e223a089ce5f1c3a0e94727408b81160236044808d10d1043e41a8851022a209a079c013073a1884052d0f7051e03ac04f80a52156451428d8f15090a04742d090b7026a0882076d05505ae0fc41a2816113a5039629083d909060e4424d40e38472219a060c23911d642ec57f406780ce2b92037d29100dd02fe1e18324817700d42aa407f852a01fa009c1e3002501be1f7837e80db01bc001806c816f030446540b58a2a1bb204fc28f08c902762888b468123) (ReplayFast.packedGroup 6 0xb41f989230052344c6888d1b1a1e0c2c0a54029869200a2016c35d075a0d2419e8923005a00a60148046805b344c68d8d0f1a2a0c7c0a54023836606fc0e3801b0202005c002860b0692120401785590496008c6898d111a3600b40a5813507e6137c2728d0d0b0a34ec81f90ad040e04440209077009100b61898d150212347a011c1b3038e06fc00d80170386040407e8005090200bc2ac824b00ca0d240c4802d00ba0fcc26f82db09ca161403585e50c4e135c69d82b3018e10f402d90a1004606440cb923680d7156430580471a7640fc8568207008241dc0248e571caa394470d83a302a501262ac80491cde089c7104049893a054c0358112808f012403180470199012671e8e451c761284024806ba26e04ba031c02b02b601dc3588957205208e408b405d8ab2259c279814b095a10da017c1c1039500b60168e4f065a39440848e58805b0c5c18d8e5b02123982014c30906920d744918029062e0c4472440299c5238ec727802d1c8d00760ee844506b900161a48189003a03346898dcb1cba00ac0b4846f0862419400286d50446018418480e3063a0fa411081e71ea24564061401d8692062400e915902be00a40178d171a36159458683f3068100be02e802f00da39a2017c049005e05a47198565027900be2fb802e80bb394c7148dc902d201aa014c029065e0c5c7294029844a344200ec01d030a00a468a843b1a3d00a61978e63087639aa00ec1af06920624017801d1a1a38fc0358dc6803b06bc305818900520072017c60b1c5e024c2b28e331c6e19ec2ac402986920624015840b00ee1ac4814810700c6392c16b8966803b342c67c80a71a2d005e1a481c7037e070c0c4801d02d60c2402e80171a2634346858cf9005e00a40d78d17010e041a014cd13069207a409a8d10802f01740e181bf038e00740b583090312005c06690cb1c7a056c0fb8076802f017400d81c3037e071c0808017003a05ac0c183090692062401481e9224a06e4023815b1c763904036c1f9027d011e71281351c5100a60d780630052371c6e28077005605ba014c06b1c4a011c8c480290d6501ae013846f020e10c436a800522f5018e71f8dcd1c5e01dc01386b10d7240a403681170112078c0518e1680bb006c0e181b3037e071c0808017003a05ac0c18309069206240b18211023a0354031805d0681018e278912509220824035802b00c6067c6f691651bf901ae77d81a11dc1018e015815b1bda018c03540d58086033486580d5224a08640ad8f2b1bde3cec031846720ad086603081f78d6240a41638116823b08440e181b3037e071c00d8101002e00740b5816303d2047206ac1f701a9047608e83090692062410c81891be235a40cf42198342383478b815b033d08460e181bf0372070c0df81c7003a05ac0c18309042207dc6b28d0103d244946c182691b31084600e8d69038606cc0df81c7003a05ac0c18309069207a48928211026a362c0d0c1a11442091450842119ac635b482b81f9a10604ba0c1c52b030507a60e381bf09560774278852b06b9058e1848189097a000c6b48119869204640668d4b19fa07e4031849f1ab2047662290c1175612c42048358823311bc27a8d01010e419408c803303c6028c67d40878da200a6379812e80070c241a481890086058c001846f010d000e184834903120334169819f1bbe377416c82db0932000c1048de0800706241a4819f17a604740018029093e37446f4807d04da430425885a700a1047615e91650d6637a43798bab023a159c6f3419f8086018c013819f2311058e25e81f702d2058c6ee8063004e01ae03586b90e3204ba0d7c1af1a2e38fc0ad8e2e835f06bc686815d1a1506be0b4856c830b0cb41958d1682d713dc6b481b881c7344c72e83311cb5030e71e8e5d1c3a397c23780c280e306144af405d88760b040dc401d80360d2407e81c7037e06cc0c4915902be01c400e8429045210ec02e84f702d613dc071405d83d20d0200ec15f22b200740f4834108763bfc7ca8f871f3606bc2b2898c803b057c8ac8349031213dc02e843b003a08841088967065e3e5202ec4f722b20d240c4805d01c70884108818712cd017627b9159045a0174071818702d2052c7c841af9b2205a47ca40718366071c00d81bf038606e40d7801d09ee4564038821902ca0332038c23303a601c2119c071046307d418a8da0845b15641b681d30295007627b843b003906be8ac8349061207a41a0843b02be06bc1168231041203340b48faa846339ac0b48e36845b127424b8fcc835f367c6d98d1f035e36fa114c3bf095d07a68e683f903070b641ae415f974612cc2ab850306b103568658e031cba0184031819e802f0d2400d80fd038e06fc0d9818902be13dc0f4915901aa259c0c081830422005c112cd13062a345a00bc0171b2a34146aa831309ea368423c838b1b61005e18a80cd002e3402108cd8719fe344400b8d4e830706041088221030e0cbc0c1838b1df2394c27a84791f2508860668f811c9e005c6fb421184220c5c18e8e5c8423084418b8966842303343348e0309ea11ec23c89671ece3ea41c581d281ab0354066816509ee365403884cd09962d9206ac05d01aa456427b81650421086618b80708423038c0388313062a368421d8db281c7361c6c58565049e01c206ad0c11746)))) (q (q (ReplayFast.packedGroup 6 0x6c21d81bf000606541ae803d038e06cc0e180151ffe0f5c0fd805a802b0194001819506ba006c1ac81bf007a007c21d801701fa070c00a88e6802f0d142078407091e064c0c7803501763dec13781f100a207cc939801d0291005600d843b03862ba400f8017000606541ac8407037e0d7485080650202096c02480530029007617d846c802b006c001819506b20d14203835d091e06fc01e80fd038e06cc0e18051002a007484540158cc6042c34a80150565014e0298ead00d6175c31d8067031901ae212886280a7020c04e9031015e014c1a083b91595014e17d82fd1595012600d843b003e005c001819506b20d14207840706ba123c0df803d031e03f40e381b3038601240fd801d00a6016e2ac861304b9014e26080c7242e2b22024c03f04b616440288047098219ec063921700ce2b3a023c63b0d2900fe33185d2803b000c0ca835d091e006c1ac834500a2071c20781bf007a063c08081c30b4a1a5400e81a4805f10f404783e708d900161f98004803f005c00d8003032a0d641a2840706ba06fc01e90a1038e06cc0e1803f003e13dc19c802f1ffe0f5c0fd8045837200ce024825c805f006c001819521420d740e381bf06b2101c1a28017003e13dc19c843d081e00f40c781c30d2a1304011c19b0371007e247803d003e409427983ef087a014c586401f87e6139421e81db0b4a354200bc003032a0d740df803d0036040418490250796018c0df8003032a0d7401e8309204a0f2c00d8359068a063c07e81c70366070c00b8309204a123c27b813703ba00bc1f7805f009236946cc83131b15005e184840f007a001400b801d8982066a00bc5590d2a017c0248dbe800b4094207848f007a06c41f79273077607c431d81110565000e00d8101038e06fc0d981c3002e0c04002801d0006008c00f84290cf609642578d691319007e4c68559008e01240198045065e362c6ac915902ba007a023c0cd02ce016a011c02300c6132c023805b80be3652023c4cb0ab20124019cf171b5e056c18b801f22b23e42011c4290cf609641dd84af07de008c014c82b083e261a011c67b0581000e00e80050036005c08081c7037e06cc0e1800312ce090456440038a720fcc1a0834322b20b5c6b48559069206244c6805b0046000c08c40239b5e067c706401d800a006c00b83010202071c0df81b3038600741848022803b00fc1a48333003a00cc014804700c720ac02ec4251321016e498853f1325011e1b9804700930904309402b89e646f40154047808e03346ac83171df5011e02381591ad9011e0ad8f2f062e3cea014c02912cd00fe0e4855880530dcc0a58028806712b449184f3005712041ae4029805200ac0ad8f2f1e76011c7aa402b80b6362a014cd5900ba3bea011c01b002e182c1a48101038e06fc0d981890a720fcc26f855901da092c27285850092028c01182c906ae0cf401f840122b210f4313862d03c2157402b802900561a9478880d71d6d00ae205845d01a20272014c0291a66348c69682e71a4900a601480dd1d0100a60b2840a8047005c26f80ed003604040d981c70a72156412584e5038606fc1f98049014600141a48189004600a4311862d087a1004213835703ba01ac0318033215a01b47428ea71d5e00ac0b28cac80db00b40a98e731d460e8c74e40638ab201da019c55900ba018c0b2819f1ba500a6011801709be03b400d81010366071c29c8559049613940e181bf07e6060c02480a3014a03f40c48029006610e4036826304ca077c2c78d3b010a094c1a98198810b3a1c69380631cf501b600b81c30366006c07e853907e6060c26f80a5038e156412581bf09ca00a431380ed020201240518005069206242c88377080e0d5c0ee806b00da01de6988d2d035234d2036c06d019a00b4742406d88f2059414f406b9cfa34a40358dd680930a140ed85a503fd008e0df81c70036005c1f981b30a72156412584e509be00141a48189004600cc311862d087a1004213835703ba051c856804901b23642024c0d9009101760668135005a3baa024c55900b6054c02e839f0092354a02ecd71026a367202dcd6d026a3662024d05702a61c341cf902908ba3202019c1c3037e071c00d801707e6060c0d985390ab2092c272858509be0294002860b069203f40c480290872189c0f08033040e0c3c203835703ba0124856805b00ba37fc77e806b82ca067a02ec05d1fbe00b47d9405d8942089c1048eca80b736346a382271b8101260248d8d1b3604d46b740498092018c06681351df9012679e8f591e62011e25082088067156412584e5031234ec01981dd05b61b040ec40339e523bc40318d7e805310f431c840521420a6c0888191032e49ea011c5850c16156401180d9005100b624e82088053036c6a94023810a11e408f81ef00661b3436886d30daa41ac3798755044616741c180230052361482b8da48053010c030812f1629008e8ac81dd070235e40cf8df4800b006c00b860b0202071c0df81b303860624002802322b20774255801d06ba0d5c076851d06120fcc20384010b0a10f4313862d2116028c014802d008e1a9471380631c71011e70980631c2900b671a80631c8500a66878d1d0d4a3422011c1c3036606fc0e3801b0202005c002818900460d741ab852b080200bc01486270c5610f2014c35d075a) (q (ReplayFast.packedGroup 6 0xc8c01b409d864200da04cc3cf006d025e18b803681270c4401b408f85da00da046c32f006d022e263803681130c5c104402d862e00b2039c01b026501b60ea800680d324fc003401f837a170a00dc01b003e0002026c42501d5007e00d804d08b6007c094404d8036116c00f8105003601341f583c108b6001c0368068809b01346f181ab009a006c22d83af036a04e2026c01b08b6007c082804d0cf2116c039842b0bd2190c07091f30112022c8e58389068a023417e80510c0e049403c408d988618cc317926f204a016a045c0730036025c8f9804d0cf2001c21585e90cde3114782835d00061602044c0e10c86062c1a3838880e7006c02686790bd2022403986a1006e03cc07f8007000614d409d8f691f4a0ca46cb40898036013433c80f3006e03fc003845b0c660224036808b22fa018a045c007027206fc29a813b01de3e0a044c12b02450136044918504a2096c8c5804d0036472c2f4808b0c6e45fc2738036811700dc0038631094e1dcc92f83ad00a2140c2a280f309e6323c1ad81148113013401b801b000e17a41e0863d0c7203cc253917f0b6a13fc0018fe70229020e2ad870a80f3000c0e84025a02200943284077888213ba038c4a9072901be0b0815680cf019c04e406380c603742ed403180620d0c01b406b86c200da033c0cf01ae034c6964035806e00d43b283c680c7364c06b8d3e80bf017c01b405d8682020c01b405b867e060401bc05b006e2b2202dc103018100f61f783ba806f00dc0608245045e00f201bc037162500ce01984d0807b2c3c12c8a98806f00dc00189cc806f17b40558037052e10948fc86f71fe603044778b111822016c5844037811a030201ac1a7006a3a4c1978e94806b0ca41918e9e8023192401e81211ef224fc07e805b018e00440e6803508ea00dc01a80110c920484050893f0202028c5dd821300dd00de02e8649007a048402d8f79127e01dc04e40358022192401e8121127e073408083d700b603f40638f7900d601bc051809d006a00c4179807700b90046324803d02420fbc1f9805b01fa031c7bc893f0d0200dc80880110caa018c31881cf037607348af8079020201c46b48f0d0302024c16688db00cd01e63248121127e3bba038c649024207340e780fd018e040403840378c9200f409083ef07e6016c07e80c71ef224fc01b8681051e0a0c05180790b061484925864f0376073431b814f22be35a4038c071013101e632481210c6215f40f64071838a019c03888af016222da038c0af015a252a033c2cb1ce500f634080670a3e14640888079011600f426d8631021a19540ef8251043a087c02a8070807b019c00380890a42022c1f9924b0552148c0e6915f039e06ec080808f030245646b480a7007a2552053c423083620b2047c0070552040404583f300ce14840e78093084621ca045c0670a3e14640888681000e10f41ff84e1021a136c31e407981fa001a033c0370d0206ec00381ed2022019c2c14037806e001a033c6310c46094c12884ea806f15cc03c81ed0aee1a04917803700b60c141a18067075101e634081ed0b5a468c2bb922f006e10f402d893f0c16417c1e982e1039a028c04182cd011d00de01b856f0c6207b201bc0370ae607b201bc1cd0c161a0449f805b07e60fbc2d685a10116189403c8573202215e47bc80fd07e6417c0c0812d04a2094c1f783f30e5e43d40de8037005335a401440798ae6404412882530d163de4053847505c20d642818079043a35a40ba8945043624da053c5730af2417c0a082cd01460734047c68b1ef2157c096808f0126029c6ec834b1ba9029e1a8834f1d25024e56382391495023e74d8eab1d063a8474b845f091233ea046c10110e5022e2d6811a81130fbc15c4087a04a09fa042c277052a429493f406d850e03840eb82ab1dce405c2fd85e31e121a7410f84b300da141402a81510b6a05140ff408383a607d40c382311b0901de29980af017101c61bb81e1018901b60d68f0880d71a34274833b0c7a42cc941406789d212c41a0406581160234428406385c2492c106405d80ba035c06e8d3880bb3ad40698d528093012476080d31b09012606b80dd1a7900ce293820a803f048421280f68007007c01981c30006027a00dc3e90775000e019801f0006006c0e180491f7a107c2118ad480b7109c1f480be809300cc0df81c30091014e12389568093255c022c24715cd00ce00f8003003606fc0198241084600f62ec8245127e2602019c01f037e00be120805c803f007c001801b0202108443c401f803604040df882b003604040e188670036040435d801b0386000c0808fbd0482219420d8868802f109443840158a4a2462002c24115cd000e00f801b000606541ac8345037e0d74850818f01fa071c0d981c3002a10f40178005032a0d641a2840f007a063c00b855902be10fc26082ef018e03d44c78ead0af5005e00b801d80e209041238afa802f05f401184c10c2609040dc4015803e006c001819506b20d14207835d091e06fc01e818f00ca03f40e381b3038610ec00b8015003a00cc02280478d2a0acc08880468067070c0d981bf038e006c0808003032a0d741ac843b007a007400a840f031e00cc022c4c10cf6049a01ac0c711b60272019c03d03f615640198062803b00f449f8fff07ae07ec2ac8044802b) (ReplayFast.packedGroup 6 0x13b485182e900f216dc15382032156015410e86272431004e00080190006036c0038069001214d40098015015e0e74068804d0042031c0de81d70052005c02e848109da428c17480790b6e0a9c10190ab00aa087400786271f7d00a61ce80db01a2001c00a80af00d2004c0048021000614d402b90ab001e08046d1400f8012004c06d800700d200541ce8003001e016493f80911fe61bdc3704021800614d46ed8ec51da20d3c02c803b164d0066004839d01b600540578007013200a402e80d1004206f4888800300d214d4000810100322c9c1ce80db000e0054057801300120264014800300d214d4015802d00b200ee2b190b8805b028c6d1402b800614d40378f9e80530b9401884ab24f23aec76280a11a81002606d8007002a02bc1ce80d10006000400483ef0b6e025425c82d7013200a41758363251a02b46a0808d1d9d00a616b809905ba0fbc2db8095073601a41ce80bb0042031c0628055040e163402080290056364c7d08f351efe396c700805f00e900ae015808f012e34546b38da5208a340a015cdf91ca23cb407c8ce31f1900a605884a709a100867608ec5012e350200bc3f30679002600080070202004c06d8069002a02bc068800300120fcc00b802105b20b6c014805d09da137c052802b01aa0d647ea862d00e20d14267402b80d202bc05885310692019c0318049124e01f407383530872388c6a4802d1db900a60008003009a034406d8015015e001c0098101001201a4010833505b2005c1f9802901aa0d642078345005631540da8fc500ce07c48c6804680570e7480c80af00ce35a40ba892700f2406c0988943052a012a014c39d00d202a480d892700cd00861f9835d06ae00c42498020802f036c000800301a2005405780070026040400483f3073a05dc003800102020e7406881bd20b2036c001804d002a02bc009800907e6005c62a81b500fe1564608825d1fe6184c37b80c924a9005e003800102020e7406881bd20b2036c06381d700060054057801300120fcc89f801700ba152c490401784a2031c1839019043900261a48069073a005c8128009037a416405e401786ba0d5c0548493068a08140608050801302641ce9025002e2bc4004803b0eca0d9c0bf8ec11a82387c0478088802f01a400b8ec5009e3b3200bc069002e3b3c0278ed6802f02346a0804f1a91004e06d8007073a000433d803d0172004c29c8017077606d422182ff019600ac0d5805b204a00a2009c39d01a2000406d8259018e19ec00a80af0006001c03485350026003c76d401f9a863b1c00f808d012e0dac8118ec28027000c06d800700d214d405c839d01a2000412c80c7007a005405780131a86037476883f300c9004e05a841f045e004c5594065a4c2007e75e8ec70142350a00bc017009a01e401e80010cf614e406a835d06b240941a2801f02be0c0c2ab401f8cf610a41b9866d0c4a49ba00bc03d000219ec2148069000614e41dd80730b020dcc336862b04b60944043805a800f02e403280150002000c02680db000e007c04280af017e184c85c8016817f0134000865b04b203ac115819c80cb000408080648147025c7c540658002000c02680db002a001c00f81b500ca090411c84251045019606d80010006013400a8007003e10940268866800f036c02680b9000e01940518629036a02fc00040a38002036c03283ef0d0616bc076865b000e02e400a80af009a01e4309855901ca02641628ed280cb03b400380db0172000400a804d0006019405183c307e6033c0da80ef054202bc16186c70d921c7c36186a901be0e9c0498387083e20e442880e11089033e1e1804d00ca02bc16186c90d86033c06f40a381b602e4003804d00ca028c076865b00021a0c00180f3036a48fc07a83c91d02107c08740f5948608f44ac40f3809a019405180ef0792184c2ac8ea681df013456f40ed81b602e400380eb009a2bac115804d0002096401e8859083e2a42075c04d10a2292401e80e9883e290a003c0b9002a000c93f80c9000d007e574927f1fe608bc11c86f7147626e412c86e11515005600a80b901a2206a00ac0db003e01a4074824101a200540da80ea802b000c026827b01a2107c21288fd122e234401e801481d7109445e40e9809a02de06888e6803f034406d801f083e23f200fc0e9003e034402688b30482239a00fc03d036a156400083ef073a000c00f84ed201a0d34935401f836a00f400083ef073a034404c80b701a209746d2801f01a63b4a072c5af00021a0c1f790ee807b00f400040db81b6034448140db81b6038e0268ae681b749fc7f986f701c6000c000859501b5038e93f8ff30dee0d52003cff3000d03860f2827881b7040441c40d58002428421e404b8192012a04ec09d006e365a025cff5009501be0688003001e01bc06482951fea0ada012c459089a0b3c01240d181fa0002067c05f12ad0336120822f104902d60a688390a2605ea007c04d00062ba400789c70a2202d459340c984ea168a061c1d702e605c4937821c818311f402d40bf8d0600441f785af0c7218fc4e784a905ae00aa05dc05d00b60fbc78240b982020002026c1030001001e37b92548003048420e80e5000e03ec000920f009902c62b990a6815b3b141b18f7e8157032480340618612018201bc329006d029e1ef80368143))) (q (q (ReplayFast.packedGroup 5 0xf840438003087636fc069801316fe016c0b9925f24de01dc2488b6d004a0d2400a8f611c9a02247b54015812602847c240139d92028475f400d8012003c00582ab036a0914068804d001a156430980130c2e035c06e8dbd1b7e00fc6a240139b4a399470480d30086009c7698061042a085c3578f4301063f02006c0a70ab2184c6d28fa1011a028404b8fb51ee605547c6400b83ae0134000800b001a470c81c83b30202004c34a830c80270a241da83b300ba05cc92f81ff03fa401c2de807b0679003600581d7036a0914026814302da05c40098ae9051207fc0788559048a0134000810100262ba40eb828903fe16f40fe800d002a005c06e843b009a184c7da4017809a184c6d7401583ae091402680010c3e005400b83e7011621ac20f8aec802f01343098da4802b07f4026800101a610ec018861300f63b4a006c6412026146c2808bbb001a11a466d8bcb19160f9c01b4013848a013432486950ab2184c7e68dbf0c2a187c0698fe11f860ecc76e400b83ae06d4122804d000617ec80b85e300da08740b889c5048a0134574800300022b9413e851100161d243b6864b087600e2005c53b0ad218542c0800a801f09140048007009a01e401182bf12b60a9c0eb800f0bf6447c2f1400f809a0afc01181d7001201e415382450006247406888b1000e256c00e800112c6003c574876b04fa144420e84250c96256404d8826801f075c0268003000212344ac841f0202209a004c009039a01344ab4009839a06da003c00f0012001c0e682450482263a007c009000e073400080110026090400781011061003e00482410026001c0e68001002a49fc7f986f723d2040400780cc802b002412080130002001c0e680d10202205a009c009000e00440e6802e801f09644194009800e00240e6804d00a5002600380b9009a038c00884d4800f001c122800f009a002404f400f809a02e44334009809a001c0048013001e42ec57540138026003c00480b9000e0f4402680b310b20aac036823f10a1004e0048007009a000400980150512083c20f82351521005611f80e880270f5c33a860b0dea0fb40f58c390bea17e411f803314de022c30580ab047e3eac0358a3e801f013405b8009848a001e00780db0002004c1f983ef0006001c03480090a6a0054057839d01a202e400f80c7037a4164171801700b6015c01a80d91afa02746d640178c5618c40bf80c322a1004e00980010032002406d8007002a03440268003001e01a429a80af073a005c06e8d42802f06f400b805706c642ac0408021006244e4101839719d1008619a9196802f031c0eb81bd00d214d400b805d0902) (ReplayFast.packedGroup 4 0x34400380090172000c00580c90a820adc37b8fef001a24345c18b8522da289a006c007001202e429b4001800204040048007001a107c5a4400d800e0024444400b8012001c0268ae08013002c1b880010202002400a800c8017002400580010202004c2718b668017006c00081010012002c21380d1009a000c26e80171072219c44982f50dc1005e001804d01a20024000810109ba109c005827b084a2ba45b582f524a9005620f841d112100365a88425110d00160268004801300040068683009a0054002c00500110056000800d0d06004e1238008801f0904004400d80160c34000400b80020fa4026800904820112004c00701a20134001800b001a00240da8023057e22ec49689a1054e075c2ca86f70c3226b42fd85e3035640e2004c00d0472002c004800701a201340018271001e150c53781eb136e235c502817904e6165437b8fef0dd245b454482ab0bf6178c29d81a2801f002c000800f1652108c080888e801f002c068890301a2001c0058009001a09c400180010202032415b86f716ae3fbc1178ab1001e28845b2916d16d1003e15585fb0bc6057c81c400d81c6002e0268245047e29041228007009a2b840058235048a0134547400b8012003c006800b055606d42ac8245036a013400582ab0c2600041f3825103ae)) (q (ReplayFast.packedGroup 1 0x2405c8889084a2d62000c00b0002000c01e800e8007002c0038009001e08e4001806914d5000e0058241017200240038003036a20bc21289a28007) (ReplayFast.packedGroup 0 0x43058012800300040028011000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25748 : (runProg 6 (evenMask 217) (s25748,get4 s25748 0) p25748).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h39 h46 h64 h72 h76 h80 h88 h103
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25748 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4630 u39 39) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1356 u92 92),Z5508,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2319 109),Z6180,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3047,(R (R Z7009 u70 70) u104 104),Z3047,Z3047⟩⟩,⟨⟨(R u65 Z447 65),Z5161,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1527 93),Z5643,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2551 113),Z6550,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3301,Z7208,Z3301,Z3301⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z5288 u39 39) u103 103),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R Z1813 u103 103),(R (R Z5753 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2714 113),(R (R (R Z6723 u68 68) u70 70) u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3633,(R Z7539 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u93 Z1082 93),Z5387,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2151,Z5856,Z2151,Z2151⟩,⟨(R u88 Z2884 88),(R (R Z6847 u64 64) u68 68),(R u88 Z2884 88),(R u88 Z2884 88)⟩,⟨Z4152,(R Z7770 u104 104),Z4152,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5071,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1410 u92 92),(R (R Z5563 u39 39) u103 103),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u46 (R u45 Z2337 45) 46),Z6244,(R u46 (R u45 Z2337 45) 46),(R u46 (R u45 Z2337 45) 46)⟩,⟨Z3079,(R Z7064 u71 71),Z3079,Z3079⟩⟩,⟨⟨(R Z507 u76 76),Z5183,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1569 29),(R (R Z5672 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2589 49),Z6592,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3319,(R Z7267 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z920,Z5318,Z920,Z920⟩,⟨Z1830,(R (R Z5789 u39 39) u103 103),Z1830,Z1830⟩,⟨Z2774,(R Z6748 u68 68),Z2774,Z2774⟩,⟨Z3719,(R Z7563 u64 64),Z3719,Z3719⟩⟩,⟨⟨Z1167,Z5405,Z1167,Z1167⟩,⟨Z2198,(R Z5976 u68 68),Z2198,Z2198⟩,⟨Z2973,(R Z6863 u68 68),Z2973,Z2973⟩,⟨Z4288,(R Z7799 u104 104),Z4288,Z4288⟩⟩⟩,⟨⟨⟨Z88,Z5100,Z88,Z88⟩,⟨(R u28 (R u12 Z1430 12) 28),(R (R Z5600 u39 39) u103 103),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u49 Z2492 49),Z6368,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7103 u71 71),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z558,Z5213,Z558,Z558⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5705,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2640,Z6632,Z2640,Z2640⟩,⟨Z3405,Z7363,Z3405,Z3405⟩⟩,⟨⟨Z970,Z5349,Z970,Z970⟩,⟨(R (R Z1869 u68 68) u104 104),Z5813,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2802,(R Z6772 u68 68),Z2802,Z2802⟩,⟨Z3813,Z7612,Z3813,Z3813⟩⟩,⟨⟨(R u88 Z1240 88),Z5454,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2241,(R Z6016 u68 68),Z2241,Z2241⟩,⟨Z2994,(R Z6881 u68 68),Z2994,Z2994⟩,⟨Z4442,Z7828,Z4442,Z4442⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5137,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1492 93),Z5619,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2516 113),Z6426,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3242,(R (R (R Z7151 u64 64) u71 71) u104 104),Z3242,Z3242⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5255,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1759,(R (R Z5726 u39 39) u103 103),Z1759,Z1759⟩,⟨Z2663,Z6676,Z2663,Z2663⟩,⟨Z3505,Z7492,Z3505,Z3505⟩⟩,⟨⟨(R u28 Z998 28),Z5370,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z2042,(R (R Z5830 u39 39) u103 103),Z2042,Z2042⟩,⟨Z2841,(R Z6808 u68 68),Z2841,Z2841⟩,⟨Z3856,Z7737,Z3856,Z3856⟩⟩,⟨⟨(R u93 Z1299 93),(R (R Z5482 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2269,(R Z6080 u70 70),Z2269,Z2269⟩,⟨Z3026,(R Z6950 u70 70),Z3026,Z3026⟩,⟨(R (R Z4557 u39 39) u103 103),(R Z7851 u64 64),(R (R Z4557 u39 39) u103 103),(R (R Z4557 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4638 u39 39) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 Z1368 28),Z5523,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u109 Z2323 109),(R Z6204 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3051,(R Z7018 u70 70),Z3051,Z3051⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z5166 u39 39) u103 103),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1533 93),Z5651,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2555 113),Z6564,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3305,Z7218,Z3305,Z3305⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5293,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1818,(R (R Z5762 u39 39) u103 103),Z1818,Z1818⟩,⟨Z2734,(R (R Z6731 u68 68) u71 71),Z2734,Z2734⟩,⟨Z3641,(R Z7543 u104 104),Z3641,Z3641⟩⟩,⟨⟨Z1095,(R (R Z5391 u39 39) u103 103),Z1095,Z1095⟩,⟨Z2171,Z5865,Z2171,Z2171⟩,⟨(R u113 Z2921 113),(R Z6851 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z4176,Z7776,Z4176,Z4176⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5079,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z1415 28),Z5577,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u109 Z2411 109),Z6268,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3084,(R Z7086 u71 71),Z3084,Z3084⟩⟩,⟨⟨(R Z511 u76 76),Z5188,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1591 93),(R (R Z5680 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2603 113),(R Z6602 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3333,(R Z7277 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z927,Z5322,Z927,Z927⟩,⟨Z1834,(R (R Z5793 u39 39) u103 103),Z1834,Z1834⟩,⟨Z2778,(R Z6755 u68 68),Z2778,Z2778⟩,⟨Z3761,Z7594,Z3761,Z3761⟩⟩,⟨⟨(R u88 Z1179 88),Z5412,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R (R Z2212 u41 41) u47 47),(R Z5992 u68 68),(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,⟨Z2979,(R Z6867 u68 68),Z2979,Z2979⟩,⟨Z4304,(R Z7805 u104 104),Z4304,Z4304⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5108,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u28 Z1435 28),Z5607,(R u28 Z1435 28),(R u28 Z1435 28)⟩,⟨(R u49 Z2502 49),Z6376,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3158,(R (R Z7129 u71 71) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R Z562 u76 76),Z5220,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1712,(R (R Z5709 u39 39) u103 103),Z1712,Z1712⟩,⟨Z2646,Z6644,Z2646,Z2646⟩,⟨Z3463,(R Z7373 u104 104),Z3463,Z3463⟩⟩,⟨⟨Z981,Z5356,Z981,Z981⟩,⟨Z1924,(R (R Z5817 u39 39) u103 103),Z1924,Z1924⟩,⟨Z2818,(R (R Z6778 u64 64) u68 68),Z2818,Z2818⟩,⟨Z3827,(R Z7617 u64 64),Z3827,Z3827⟩⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),Z5462,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u12 Z2246 12),(R Z6024 u68 68),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2998,(R (R Z6892 u70 70) u71 71),Z2998,Z2998⟩,⟨Z4502,(R Z7832 u64 64),Z4502,Z4502⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),Z5141,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1496 93),(R (R Z5625 u39 39) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2523 49),Z6436,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3259,(R Z7159 u71 71),Z3259,Z3259⟩⟩,⟨⟨Z671,Z5261,Z671,Z671⟩,⟨Z1763,(R (R Z5730 u39 39) u103 103),Z1763,Z1763⟩,⟨Z2671,Z6684,Z2671,Z2671⟩,⟨Z3536,Z7496,Z3536,Z3536⟩⟩,⟨⟨Z1005,Z5375,Z1005,Z1005⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z5836 u39 39) u103 103),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6812 u68 68),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,⟨Z3868,(R Z7743 u104 104),Z3868,Z3868⟩⟩,⟨⟨(R u28 Z1321 28),Z5488,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2274,(R Z6092 u70 70),Z2274,Z2274⟩,⟨Z3031,(R Z6955 u70 70),Z3031,Z3031⟩,Z4580⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4660,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1386,(R (R Z5534 u39 39) u103 103),Z1386,Z1386⟩,⟨(R (R u109 Z2328 109) u110 110),Z6214,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R u28 Z3056 28),(R Z7029 u70 70),(R u28 Z3056 28),(R u28 Z3056 28)⟩⟩,⟨⟨Z491,(R (R Z5170 u39 39) u103 103),Z491,Z491⟩,⟨(R u29 Z1554 29),Z5656,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2575,(R Z6572 u104 104),Z2575,Z2575⟩,⟨Z3309,Z7248,Z3309,Z3309⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5303,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1822,(R (R Z5766 u39 39) u103 103),Z1822,Z1822⟩,⟨Z2749,(R (R Z6739 u68 68) u71 71),Z2749,Z2749⟩,⟨Z3647,Z7549,Z3647,Z3647⟩⟩,⟨⟨(R u88 Z1125 88),(R (R Z5395 u39 39) u103 103),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2182,(R (R Z5956 u68 68) u70 70),Z2182,Z2182⟩,⟨Z2942,(R (R Z6855 u64 64) u68 68),Z2942,Z2942⟩,⟨(R (R Z4222 u39 39) u103 103),Z7783,(R (R Z4222 u39 39) u103 103),(R (R Z4222 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5086,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5588,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R Z2433 u103 103),Z6280,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3092,(R Z7090 u71 71),Z3092,Z3092⟩⟩,⟨⟨(R u12 Z522 12),Z5197,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1595 93),(R (R Z5684 u39 39) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2613 113),(R Z6610 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3352,Z7311,Z3352,Z3352⟩⟩,⟨⟨Z933,(R (R Z5332 u39 39) u103 103),Z933,Z933⟩,⟨Z1838,Z5798,Z1838,Z1838⟩,⟨Z2782,(R Z6760 u68 68),Z2782,Z2782⟩,⟨Z3767,Z7602,Z3767,Z3767⟩⟩,⟨⟨(R u88 Z1228 88),Z5426,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2224,(R (R Z6000 u68 68) u104 104),Z2224,Z2224⟩,⟨Z2985,(R Z6871 u68 68),Z2985,Z2985⟩,⟨Z4336,(R (R Z7814 u64 64) u104 104),Z4336,Z4336⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5116,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1484 93),Z5611,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2508 113),Z6392,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3205 u110 110),(R Z7138 u71 71),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u12 Z569 12),Z5233,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1735,Z5715,Z1735,Z1735⟩,⟨Z2650,Z6656,Z2650,Z2650⟩,⟨Z3491,Z7378,Z3491,Z3491⟩⟩,⟨⟨Z985,Z5360,Z985,Z985⟩,⟨Z1943,(R (R Z5821 u39 39) u103 103),Z1943,Z1943⟩,⟨Z2831,(R (R Z6798 u68 68) u104 104),Z2831,Z2831⟩,⟨Z3843,Z7625,Z3843,Z3843⟩⟩,⟨⟨(R u88 Z1249 88),Z5467,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u12 Z2252 12),(R Z6036 u70 70),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3005,(R Z6903 u70 70),Z3005,Z3005⟩,⟨Z4520,(R Z7841 u64 64),Z4520,Z4520⟩⟩⟩,⟨⟨⟨Z314,Z5147,Z314,Z314⟩,⟨(R u29 Z1501 29),(R (R Z5629 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2527 49),Z6534,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3291,Z7178,Z3291,Z3291⟩⟩,⟨⟨(R u80 Z756 80),Z5271,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R Z1787 u39 39),Z5736,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2676,(R Z6700 u64 64),Z2676,Z2676⟩,⟨Z3591,Z7528,Z3591,Z3591⟩⟩,⟨⟨(R u88 Z1022 88),Z5379,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u109 Z2110 109),Z5842,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2868,(R Z6816 u68 68),Z2868,Z2868⟩,⟨Z3880,Z7749,Z3880,Z3880⟩⟩,⟨⟨Z1341,Z5492,Z1341,Z1341⟩,⟨Z2282,(R (R Z6140 u71 71) u104 104),Z2282,Z2282⟩,⟨Z3035,(R Z6965 u70 70),Z3035,Z3035⟩,(R (R Z4590 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5064,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1406,Z5552,Z1406,Z1406⟩,⟨(R u46 (R u45 Z2333 45) 46),Z6228,(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,⟨Z3066,(R Z7054 u71 71),Z3066,Z3066⟩⟩,⟨⟨Z503,Z5178,Z503,Z503⟩,⟨(R u29 Z1565 29),(R (R Z5664 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2579 49),Z6580,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3314,(R Z7257 u104 104),Z3314,Z3314⟩⟩,⟨⟨Z905,Z5312,Z905,Z905⟩,⟨Z1826,Z5776,Z1826,Z1826⟩,⟨Z2762,(R (R Z6743 u68 68) u71 71),Z2762,Z2762⟩,⟨Z3690,(R Z7556 u64 64),Z3690,Z3690⟩⟩,⟨⟨(R Z1146 u70 70),Z5401,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R Z2187 u110 110),(R Z5964 u68 68),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z2965,(R (R Z6859 u68 68) u104 104),Z2965,Z2965⟩,⟨Z4277,(R Z7790 u64 64),Z4277,Z4277⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5094 u39 39) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5595,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u80 Z2471 80),Z6350,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R Z3101 u92 92),(R Z7097 u71 71),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z554,Z5203,Z554,Z554⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5698,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 Z2617 113),(R Z6624 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3373,Z7323,Z3373,Z3373⟩⟩,⟨⟨Z959,Z5343,Z959,Z959⟩,⟨Z1858,Z5805,Z1858,Z1858⟩,⟨Z2786,(R Z6765 u68 68),Z2786,Z2786⟩,⟨Z3794,(R Z7607 u104 104),Z3794,Z3794⟩⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),Z5441,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z2237,(R Z6008 u68 68),Z2237,Z2237⟩,⟨Z2989,(R (R Z6877 u64 64) u68 68),Z2989,Z2989⟩,⟨(R (R Z4390 u39 39) u103 103),Z7821,(R (R Z4390 u39 39) u103 103),(R (R Z4390 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5127,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1488 93),Z5615,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2512 113),Z6412,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3209 u110 110),(R (R Z7144 u64 64) u71 71),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z5247,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1750,Z5722,Z1750,Z1750⟩,⟨Z2654,Z6668,Z2654,Z2654⟩,⟨Z3498,Z7390,Z3498,Z3498⟩⟩,⟨⟨(R u28 Z991 28),Z5366,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u110 110),(R (R Z5826 u39 39) u103 103),(R (R (R Z1974 u70 70) u104 104) u110 110),(R (R (R Z1974 u70 70) u104 104) u110 110)⟩,⟨(R Z2837 u103 103),(R Z6802 u68 68),(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3849,Z7630,Z3849,Z3849⟩⟩,⟨⟨(R u93 Z1286 93),Z5474,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u12 Z2258 12),(R Z6068 u70 70),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3012,(R (R Z6909 u70 70) u104 104),Z3012,Z3012⟩,⟨Z4530,Z7846,Z4530,Z4530⟩⟩⟩,⟨⟨⟨(R (R Z429 u13 13) u41 41),(R (R Z5157 u39 39) u103 103),(R (R Z429 u13 13) u41 41),(R (R Z429 u13 13) u41 41)⟩,⟨(R u29 Z1505 29),Z5635,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2531 49),Z6542,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3295,Z7202,Z3295,Z3295⟩⟩,⟨⟨(R u80 Z807 80),Z5282,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1800,Z5744,Z1800,Z1800⟩,⟨Z2680,(R (R (R Z6713 u68 68) u70 70) u71 71),Z2680,Z2680⟩,⟨Z3615,Z7533,Z3615,Z3615⟩⟩,⟨⟨(R u29 Z1044 29),Z5383,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2128 109),Z5850,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u88 Z2875 88),(R Z6841 u68 68),(R u88 Z2875 88),(R u88 Z2875 88)⟩,⟨Z3886,Z7760,Z3886,Z3886⟩⟩,⟨⟨Z1352,Z5497,Z1352,Z1352⟩,⟨(R Z2292 u76 76),(R Z6156 u71 71),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3043,(R Z7002 u70 70),Z3043,Z3043⟩,Z4616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4632 u39 39) u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1357 u92 92),(R (R Z5513 u39 39) u103 103),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2320 109),Z6184,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3048,(R (R Z7010 u70 70) u104 104),Z3048,Z3048⟩⟩,⟨⟨Z455,Z5162,Z455,Z455⟩,⟨(R u93 Z1530 93),Z5644,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2552 113),Z6552,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3302,Z7210,Z3302,Z3302⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5289 u39 39) u103 103),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1814 u103 103),Z5757,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2719 113),(R (R Z6724 u68 68) u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3635,(R Z7540 u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u93 Z1083 93),Z5388,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2152,Z5858,Z2152,Z2152⟩,⟨(R Z2887 u104 104),(R (R Z6848 u68 68) u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩,⟨Z4156,(R Z7771 u104 104),Z4156,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5075,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1411 u92 92),(R (R Z5564 u39 39) u103 103),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u46 (R u45 Z2338 45) 46),Z6256,(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,⟨Z3080,(R (R Z7067 u64 64) u71 71),Z3080,Z3080⟩⟩,⟨⟨(R Z508 u76 76),Z5184,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1580 93),Z5676,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2590 49),Z6596,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3320,(R Z7270 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z922,(R (R Z5319 u39 39) u103 103),Z922,Z922⟩,⟨Z1831,(R (R Z5790 u39 39) u103 103),Z1831,Z1831⟩,⟨Z2775,(R Z6750 u68 68),Z2775,Z2775⟩,⟨Z3722,(R Z7565 u64 64),Z3722,Z3722⟩⟩,⟨⟨(R Z1170 u24 24),Z5406,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2199,(R Z5978 u68 68),Z2199,Z2199⟩,⟨Z2975,(R Z6864 u68 68),Z2975,Z2975⟩,⟨Z4292,(R (R Z7802 u64 64) u104 104),Z4292,Z4292⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5103,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u28 Z1431 28),Z5601,(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u49 Z2493 49),(R Z6370 u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7104 u71 71),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z559 u76 76),Z5215,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5706,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2642,Z6634,Z2642,Z2642⟩,⟨Z3434,Z7364,Z3434,Z3434⟩⟩,⟨⟨Z971,Z5352,Z971,Z971⟩,⟨(R (R Z1870 u68 68) u104 104),Z5814,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R Z2810 u39 39),(R Z6774 u68 68),(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3818,Z7614,Z3818,Z3818⟩⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),Z5455,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z2242,(R Z6018 u68 68),Z2242,Z2242⟩,⟨Z2995,(R (R Z6882 u64 64) u68 68),Z2995,Z2995⟩,⟨Z4458,(R Z7829 u64 64),Z4458,Z4458⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5138,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1493 93),Z5622,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2517 113),Z6428,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3244,(R Z7152 u71 71),Z3244,Z3244⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5257,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1760,(R (R Z5727 u39 39) u103 103),Z1760,Z1760⟩,⟨Z2665,Z6678,Z2665,Z2665⟩,⟨Z3506,(R Z7493 u104 104),Z3506,Z3506⟩⟩,⟨⟨Z999,Z5372,Z999,Z999⟩,⟨Z2044,(R (R Z5831 u39 39) u103 103),Z2044,Z2044⟩,⟨Z2843,(R Z6809 u68 68),Z2843,Z2843⟩,⟨Z3857,(R Z7740 u64 64),Z3857,Z3857⟩⟩,⟨⟨Z1307,(R (R Z5483 u39 39) u103 103),Z1307,Z1307⟩,⟨Z2270,(R Z6082 u70 70),Z2270,Z2270⟩,⟨Z3028,(R (R Z6951 u70 70) u104 104),Z3028,Z3028⟩,⟨(R (R Z4559 u39 39) u103 103),(R Z7852 u64 64),(R (R Z4559 u39 39) u103 103),(R (R Z4559 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4640 u39 39) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z1369 28),(R (R Z5524 u39 39) u103 103),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u109 Z2324 109),Z6208,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3052,(R (R Z7021 u64 64) u70 70),Z3052,Z3052⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z5167 u39 39) u103 103),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1534 93),Z5652,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2556 113),(R Z6566 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3306,Z7220,Z3306,Z3306⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5296,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1819,(R (R Z5763 u39 39) u103 103),Z1819,Z1819⟩,⟨Z2736,(R (R Z6734 u68 68) u71 71),Z2736,Z2736⟩,⟨Z3642,(R Z7544 u104 104),Z3642,Z3642⟩⟩,⟨⟨Z1114,(R (R Z5392 u39 39) u103 103),Z1114,Z1114⟩,⟨Z2176,Z5871,Z2176,Z2176⟩,⟨(R u113 Z2933 113),(R Z6852 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z4184,Z7777,Z4184,Z4184⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5080 u39 39) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5578,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u109 Z2420 109),Z6272,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3086,(R (R Z7087 u71 71) u104 104),Z3086,Z3086⟩⟩,⟨⟨Z512,Z5190,Z512,Z512⟩,⟨(R u93 Z1592 93),(R (R Z5681 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2604 113),(R Z6604 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3335,Z7278,Z3335,Z3335⟩⟩,⟨⟨Z929,Z5323,Z929,Z929⟩,⟨Z1835,(R (R Z5794 u39 39) u103 103),Z1835,Z1835⟩,⟨Z2779,(R (R Z6756 u68 68) u104 104),Z2779,Z2779⟩,⟨Z3763,(R Z7597 u104 104),Z3763,Z3763⟩⟩,⟨⟨(R u88 Z1181 88),Z5413,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2219,(R Z5994 u68 68),Z2219,Z2219⟩,⟨Z2982,(R (R Z6868 u64 64) u68 68),Z2982,Z2982⟩,⟨Z4308,(R (R Z7807 u64 64) u104 104),Z4308,Z4308⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5110,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1473 29),Z5608,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2505 49),Z6378,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7131 u71 71),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z5227 u39 39) u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1723,Z5711,Z1723,Z1723⟩,⟨Z2647,Z6648,Z2647,Z2647⟩,⟨Z3465,(R Z7374 u104 104),Z3465,Z3465⟩⟩,⟨⟨Z982,Z5357,Z982,Z982⟩,⟨Z1936,(R (R Z5818 u39 39) u103 103),Z1936,Z1936⟩,⟨Z2820,(R Z6793 u68 68),Z2820,Z2820⟩,⟨Z3829,Z7618,Z3829,Z3829⟩⟩,⟨⟨(R u88 Z1245 88),Z5464,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2247,(R (R Z6026 u64 64) u68 68),Z2247,Z2247⟩,⟨Z2999,(R (R (R Z6893 u70 70) u71 71) u104 104),Z2999,Z2999⟩,⟨Z4503,Z7835,Z4503,Z4503⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z5144,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1497 93),(R (R Z5626 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2524 49),Z6440,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3260,(R (R Z7162 u64 64) u71 71),Z3260,Z3260⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z5266,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z1765,(R (R Z5731 u39 39) u103 103),Z1765,Z1765⟩,⟨Z2672,(R Z6688 u64 64),Z2672,Z2672⟩,⟨Z3575,Z7497,Z3575,Z3575⟩⟩,⟨⟨(R u28 Z1009 28),Z5376,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z5837 u39 39) u103 103),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6813 u68 68),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,⟨Z3873,(R Z7744 u104 104),Z3873,Z3873⟩⟩,⟨⟨(R u28 Z1322 28),Z5489,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2276,(R (R Z6100 u64 64) u70 70),Z2276,Z2276⟩,⟨Z3032,(R (R Z6958 u64 64) u70 70),Z3032,Z3032⟩,Z4584⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4680,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1400,Z5541,Z1400,Z1400⟩,⟨(R u46 (R u45 Z2330 45) 46),Z6216,(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,⟨Z3060,(R Z7039 u71 71),Z3060,Z3060⟩⟩,⟨⟨Z492,(R (R Z5171 u39 39) u103 103),Z492,Z492⟩,⟨(R u29 Z1555 29),Z5658,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2576 49),Z6574,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3311,(R Z7249 u104 104),Z3311,Z3311⟩⟩,⟨⟨Z883,Z5304,Z883,Z883⟩,⟨Z1823,(R (R Z5767 u39 39) u103 103),Z1823,Z1823⟩,⟨Z2750,(R (R (R Z6740 u68 68) u71 71) u104 104),Z2750,Z2750⟩,⟨Z3649,(R Z7551 u64 64),Z3649,Z3649⟩⟩,⟨⟨(R u88 Z1132 88),(R (R Z5396 u39 39) u103 103),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z2183 u110 110),(R (R Z5958 u68 68) u71 71),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z2946,(R (R Z6856 u68 68) u104 104),Z2946,Z2946⟩,⟨(R (R Z4224 u39 39) u103 103),Z7784,(R (R Z4224 u39 39) u103 103),(R (R Z4224 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5087,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u28 Z1422 28),Z5589,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨Z2435,Z6284,Z2435,Z2435⟩,⟨Z3095,(R Z7091 u71 71),Z3095,Z3095⟩⟩,⟨⟨Z531,(R (R Z5200 u39 39) u103 103),Z531,Z531⟩,⟨Z1604,Z5691,Z1604,Z1604⟩,⟨(R u113 Z2614 113),(R Z6612 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3353,(R Z7312 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z934,Z5340,Z934,Z934⟩,⟨Z1846,Z5799,Z1846,Z1846⟩,⟨Z2783,(R Z6761 u68 68),Z2783,Z2783⟩,⟨Z3773,Z7603,Z3773,Z3773⟩⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),Z5429,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2225,(R Z6002 u68 68),Z2225,Z2225⟩,⟨Z2986,(R (R Z6873 u64 64) u68 68),Z2986,Z2986⟩,⟨(R (R Z4338 u39 39) u103 103),(R Z7815 u104 104),(R (R Z4338 u39 39) u103 103),(R (R Z4338 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5117,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1485 93),Z5612,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2509 113),Z6396,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3206,(R Z7139 u71 71),Z3206,Z3206⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z5238,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1736,(R (R Z5717 u39 39) u103 103),Z1736,Z1736⟩,⟨Z2651,Z6658,Z2651,Z2651⟩,⟨Z3493,Z7379,Z3493,Z3493⟩⟩,⟨⟨Z986,Z5363,Z986,Z986⟩,⟨Z1956,(R (R Z5822 u39 39) u103 103),Z1956,Z1956⟩,⟨(R Z2834 u103 103),(R Z6799 u68 68),(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3845,(R Z7626 u64 64),Z3845,Z3845⟩⟩,⟨⟨Z1254,Z5468,Z1254,Z1254⟩,⟨Z2253,(R Z6046 u70 70),Z2253,Z2253⟩,⟨Z3006,(R Z6904 u70 70),Z3006,Z3006⟩,⟨(R (R Z4522 u39 39) u103 103),(R Z7842 u64 64),(R (R Z4522 u39 39) u103 103),(R (R Z4522 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),(R (R Z5149 u39 39) u103 103),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1502 29),(R (R Z5630 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2528 49),Z6536,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3292,(R Z7180 u104 104),Z3292,Z3292⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z5277 u39 39) u103 103),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1788 u39 39),Z5737,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2677,Z6704,Z2677,Z2677⟩,⟨Z3593,(R Z7530 u64 64),Z3593,Z3593⟩⟩,⟨⟨(R u88 Z1028 88),Z5380,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u109 Z2115 109),Z5843,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u88 Z2870 88),(R (R Z6817 u64 64) u68 68),(R u88 Z2870 88),(R u88 Z2870 88)⟩,⟨Z3881,Z7750,Z3881,Z3881⟩⟩,⟨⟨Z1342,Z5493,Z1342,Z1342⟩,⟨Z2285,(R Z6144 u71 71),Z2285,Z2285⟩,⟨Z3037,(R (R Z6970 u64 64) u70 70),Z3037,Z3037⟩,(R (R Z4592 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5065 u39 39) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1407 u92 92),(R (R Z5559 u39 39) u103 103),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u46 (R u45 Z2334 45) 46),(R Z6230 u64 64),(R u46 (R u45 Z2334 45) 46),(R u46 (R u45 Z2334 45) 46)⟩,⟨(R u28 Z3067 28),(R Z7059 u71 71),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨Z504,Z5179,Z504,Z504⟩,⟨(R u29 Z1566 29),Z5666,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2586 49),Z6582,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3315,Z7260,Z3315,Z3315⟩⟩,⟨⟨Z906,Z5314,Z906,Z906⟩,⟨Z1827,Z5777,Z1827,Z1827⟩,⟨Z2768,(R (R Z6744 u68 68) u71 71),Z2768,Z2768⟩,⟨Z3691,Z7557,Z3691,Z3691⟩⟩,⟨⟨Z1148,Z5402,Z1148,Z1148⟩,⟨(R Z2188 u110 110),(R Z5966 u68 68),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z2969,(R (R Z6860 u68 68) u104 104),Z2969,Z2969⟩,⟨Z4280,(R Z7793 u64 64),Z4280,Z4280⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5096,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z1426 28),Z5596,(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u80 Z2480 80),Z6352,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R Z3102 u92 92),(R Z7098 u71 71),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z555,Z5205,Z555,Z555⟩,⟨(R u88 (R u80 Z1652 80) 88),Z5700,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨Z2626,(R (R Z6626 u64 64) u104 104),Z2626,Z2626⟩,⟨Z3375,Z7355,Z3375,Z3375⟩⟩,⟨⟨Z960,Z5345,Z960,Z960⟩,⟨(R Z1865 u104 104),Z5807,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2787,(R Z6766 u68 68),Z2787,Z2787⟩,⟨Z3799,(R Z7608 u104 104),Z3799,Z3799⟩⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),Z5449,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨Z2238,(R Z6010 u68 68),Z2238,Z2238⟩,⟨Z2990,(R Z6878 u68 68),Z2990,Z2990⟩,⟨Z4422,(R Z7822 u64 64),Z4422,Z4422⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z5129,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u93 Z1489 93),Z5616,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2513 113),Z6416,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3211,(R (R Z7145 u71 71) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z5248,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1751,Z5723,Z1751,Z1751⟩,⟨Z2659,(R Z6670 u64 64),Z2659,Z2659⟩,⟨Z3500,(R Z7391 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z992,Z5367,Z992,Z992⟩,⟨(R (R Z1975 u70 70) u110 110),(R (R Z5827 u39 39) u103 103),(R (R Z1975 u70 70) u110 110),(R (R Z1975 u70 70) u110 110)⟩,⟨(R Z2838 u103 103),(R Z6803 u68 68),(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3852,(R Z7733 u104 104),Z3852,Z3852⟩⟩,⟨⟨(R u93 Z1287 93),Z5476,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u12 Z2260 12),(R (R Z6072 u70 70) u104 104),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3015,(R Z6925 u70 70),Z3015,Z3015⟩,⟨Z4540,(R Z7847 u64 64),Z4540,Z4540⟩⟩⟩,⟨⟨⟨(R u65 Z434 65),Z5158,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1508 29),Z5636,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2532 49),Z6544,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3296,Z7205,Z3296,Z3296⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5283,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1801,Z5747,Z1801,Z1801⟩,⟨Z2681,(R (R Z6714 u68 68) u70 70),Z2681,Z2681⟩,⟨Z3617,Z7535,Z3617,Z3617⟩⟩,⟨⟨(R u93 Z1070 93),Z5384,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2133,Z5851,Z2133,Z2133⟩,⟨Z2877,(R Z6842 u68 68),Z2877,Z2877⟩,⟨Z4132,Z7761,Z4132,Z4132⟩⟩,⟨⟨Z1353,Z5499,Z1353,Z1353⟩,⟨(R Z2293 u76 76),(R (R Z6168 u64 64) u71 71),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3044,(R Z7003 u70 70),Z3044,Z3044⟩,(R (R Z4624 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4634 u39 39) u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1359 u92 92),Z5518,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2321 109),Z6194,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3049,(R (R (R Z7015 u64 64) u70 70) u104 104),Z3049,Z3049⟩⟩,⟨⟨Z459,Z5163,Z459,Z459⟩,⟨(R u93 Z1531 93),Z5648,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2553 113),Z6556,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3303,Z7211,Z3303,Z3303⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z5290 u39 39) u103 103),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1815,Z5759,Z1815,Z1815⟩,⟨(R u113 Z2720 113),(R (R Z6725 u68 68) u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3637,(R Z7541 u104 104),Z3637,Z3637⟩⟩,⟨⟨(R u93 Z1088 93),Z5389,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2156,Z5862,Z2156,Z2156⟩,⟨Z2893,(R Z6849 u68 68),Z2893,Z2893⟩,⟨(R (R Z4158 u39 39) u103 103),(R Z7772 u104 104),(R (R Z4158 u39 39) u103 103),(R (R Z4158 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨Z35,Z5076,Z35,Z35⟩,⟨Z1412,Z5572,Z1412,Z1412⟩,⟨(R u46 (R u45 Z2339 45) 46),Z6260,(R u46 (R u45 Z2339 45) 46),(R u46 (R u45 Z2339 45) 46)⟩,⟨Z3081,(R Z7082 u71 71),Z3081,Z3081⟩⟩,⟨⟨(R Z509 u76 76),Z5185,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1583 93),Z5678,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2591 49),(R Z6598 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3326,Z7273,Z3326,Z3326⟩⟩,⟨⟨Z924,Z5320,Z924,Z924⟩,⟨Z1832,(R (R Z5791 u39 39) u103 103),Z1832,Z1832⟩,⟨Z2776,(R Z6751 u68 68),Z2776,Z2776⟩,⟨Z3756,Z7588,Z3756,Z3756⟩⟩,⟨⟨(R u88 Z1175 88),Z5408,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2209,(R Z5980 u68 68),Z2209,Z2209⟩,⟨Z2976,(R Z6865 u68 68),Z2976,Z2976⟩,⟨Z4300,(R Z7803 u104 104),Z4300,Z4300⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5104,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u28 (R u12 Z1432 12) 28),Z5604,(R u28 (R u12 Z1432 12) 28),(R u28 (R u12 Z1432 12) 28)⟩,⟨(R u49 Z2497 49),(R Z6372 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7105 u71 71),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z560 u76 76),Z5217,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5707,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2644,Z6636,Z2644,Z2644⟩,⟨Z3460,(R Z7370 u104 104),Z3460,Z3460⟩⟩,⟨⟨Z979,Z5353,Z979,Z979⟩,⟨(R u109 Z1905 109),Z5815,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2815,(R Z6775 u68 68),Z2815,Z2815⟩,⟨Z3823,Z7615,Z3823,Z3823⟩⟩,⟨⟨(R u88 Z1242 88),(R (R Z5456 u39 39) u103 103),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2244,(R Z6020 u68 68),Z2244,Z2244⟩,⟨Z2996,(R (R Z6887 u70 70) u71 71),Z2996,Z2996⟩,⟨Z4462,Z7830,Z4462,Z4462⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z5139,(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R u93 Z1494 93),Z5623,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2521 113),Z6430,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3245,(R Z7154 u71 71),Z3245,Z3245⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5259,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1761,(R (R Z5728 u39 39) u103 103),Z1761,Z1761⟩,⟨Z2668,Z6680,Z2668,Z2668⟩,⟨Z3528,Z7494,Z3528,Z3528⟩⟩,⟨⟨(R u28 Z1003 28),Z5373,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z2047,(R (R Z5832 u39 39) u103 103),Z2047,Z2047⟩,⟨Z2846,(R (R Z6810 u68 68) u104 104),Z2846,Z2846⟩,⟨Z3861,(R Z7741 u104 104),Z3861,Z3861⟩⟩,⟨⟨(R u28 Z1311 28),(R (R Z5484 u39 39) u103 103),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2271,(R Z6084 u70 70),Z2271,Z2271⟩,⟨Z3029,(R Z6953 u70 70),Z3029,Z3029⟩,(R (R Z4560 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4642 u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z1370 28),Z5526,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u109 Z2325 109),Z6210,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3054,(R Z7023 u70 70),Z3054,Z3054⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z5168 u39 39) u103 103),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1535 93),Z5653,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2557 113),(R Z6568 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3307,Z7224,Z3307,Z3307⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5301,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1820,(R (R Z5764 u39 39) u103 103),Z1820,Z1820⟩,⟨Z2743,(R (R Z6735 u68 68) u71 71),Z2743,Z2743⟩,⟨Z3644,(R (R Z7545 u64 64) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R Z1117 u24 24),(R (R Z5393 u39 39) u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2177,Z5872,Z2177,Z2177⟩,⟨(R u113 Z2934 113),(R Z6853 u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z4196,Z7778,Z4196,Z4196⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5081,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z1418 28),Z5580,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u109 Z2421 109),Z6274,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3089,(R Z7088 u71 71),Z3089,Z3089⟩⟩,⟨⟨(R u12 Z518 12),Z5191,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1593 93),(R (R Z5682 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2605 113),(R Z6606 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3339,Z7285,Z3339,Z3339⟩⟩,⟨⟨Z931,Z5324,Z931,Z931⟩,⟨Z1836,(R (R Z5795 u39 39) u103 103),Z1836,Z1836⟩,⟨Z2780,(R Z6757 u68 68),Z2780,Z2780⟩,⟨Z3764,Z7598,Z3764,Z3764⟩⟩,⟨⟨Z1187,Z5416,Z1187,Z1187⟩,⟨Z2221,(R Z5996 u68 68),Z2221,Z2221⟩,⟨Z2983,(R Z6869 u68 68),Z2983,Z2983⟩,⟨Z4328,(R Z7810 u104 104),Z4328,Z4328⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5113,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1477 29),(R (R Z5609 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2506 113),Z6380,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3195,(R Z7133 u71 71),Z3195,Z3195⟩⟩,⟨⟨(R u12 Z567 12),Z5230,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1730,Z5713,Z1730,Z1730⟩,⟨Z2648,(R Z6652 u64 64),Z2648,Z2648⟩,⟨Z3488,(R (R Z7376 u64 64) u104 104),Z3488,Z3488⟩⟩,⟨⟨Z983,Z5358,Z983,Z983⟩,⟨Z1937,(R (R Z5819 u39 39) u103 103),Z1937,Z1937⟩,⟨Z2822,(R Z6796 u68 68),Z2822,Z2822⟩,⟨Z3830,Z7619,Z3830,Z3830⟩⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),(R (R Z5465 u39 39) u103 103),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R u12 Z2249 12),(R (R Z6028 u64 64) u68 68),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3000,(R (R Z6895 u70 70) u71 71),Z3000,Z3000⟩,⟨Z4504,(R Z7839 u64 64),Z4504,Z4504⟩⟩⟩,⟨⟨⟨(R Z271 u8 8),Z5145,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u93 Z1498 93),(R (R Z5627 u39 39) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2525 49),Z6444,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3261,(R Z7165 u71 71),Z3261,Z3261⟩⟩,⟨⟨Z724,Z5267,Z724,Z724⟩,⟨Z1773,Z5734,Z1773,Z1773⟩,⟨Z2674,Z6692,Z2674,Z2674⟩,⟨Z3585,(R Z7500 u64 64),Z3585,Z3585⟩⟩,⟨⟨(R u88 Z1016 88),Z5377,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5840,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6814 u68 68),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,⟨Z3874,(R (R Z7747 u64 64) u104 104),Z3874,Z3874⟩⟩,⟨⟨(R u28 Z1323 28),Z5490,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2279,(R Z6116 u71 71),Z2279,Z2279⟩,⟨Z3033,(R Z6962 u70 70),Z3033,Z3033⟩,Z4588⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1403,(R (R Z5543 u39 39) u103 103),Z1403,Z1403⟩,⟨(R u46 (R u45 Z2331 45) 46),Z6220,(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,⟨(R u28 Z3061 28),(R Z7040 u71 71),(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨Z495,Z5173,Z495,Z495⟩,⟨(R u29 Z1556 29),Z5659,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2577 49),Z6576,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3312,Z7251,Z3312,Z3312⟩⟩,⟨⟨Z894,Z5306,Z894,Z894⟩,⟨Z1824,Z5770,Z1824,Z1824⟩,⟨Z2754,(R (R Z6741 u68 68) u71 71),Z2754,Z2754⟩,⟨Z3651,Z7552,Z3651,Z3651⟩⟩,⟨⟨(R u88 Z1134 88),Z5399,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z2184 u110 110),(R (R Z5960 u68 68) u71 71),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z2958,(R (R Z6857 u68 68) u104 104),Z2958,Z2958⟩,⟨Z4240,(R Z7786 u64 64),Z4240,Z4240⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5091,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 (R u12 Z1423 12) 28),(R (R Z5590 u39 39) u103 103),(R u28 (R u12 Z1423 12) 28),(R u28 (R u12 Z1423 12) 28)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6288,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3099,(R Z7092 u71 71),Z3099,Z3099⟩⟩,⟨⟨Z550,Z5201,Z550,Z550⟩,⟨Z1606,Z5692,Z1606,Z1606⟩,⟨(R u113 Z2615 113),(R Z6616 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3357,Z7313,Z3357,Z3357⟩⟩,⟨⟨Z936,Z5341,Z936,Z936⟩,⟨Z1847,Z5800,Z1847,Z1847⟩,⟨Z2784,(R Z6762 u68 68),Z2784,Z2784⟩,⟨Z3774,(R Z7605 u104 104),Z3774,Z3774⟩⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),Z5433,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z2235,(R Z6004 u68 68),Z2235,Z2235⟩,⟨Z2987,(R Z6874 u68 68),Z2987,Z2987⟩,⟨Z4356,Z7819,Z4356,Z4356⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5118,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1486 93),Z5613,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2510 113),(R Z6398 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3207 u110 110),(R Z7141 u71 71),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z5239 u39 39) u103 103),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1737,Z5718,Z1737,Z1737⟩,⟨Z2652,Z6660,Z2652,Z2652⟩,⟨Z3495,(R Z7382 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z988,Z5364,Z988,Z988⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R Z5824 u39 39) u103 103),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z2835,(R Z6800 u68 68),Z2835,Z2835⟩,⟨Z3847,Z7628,Z3847,Z3847⟩⟩,⟨⟨(R u29 Z1255 29),Z5471,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u12 Z2255 12),(R Z6048 u70 70),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3009,(R Z6907 u70 70),Z3009,Z3009⟩,⟨(R (R Z4524 u39 39) u103 103),Z7844,(R (R Z4524 u39 39) u103 103),(R (R Z4524 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),Z5154,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1503 29),(R (R Z5631 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2529 49),(R Z6538 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3293,Z7181,Z3293,Z3293⟩⟩,⟨⟨(R Z776 u71 71),Z5278,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1789,Z5739,Z1789,Z1789⟩,⟨Z2678,(R Z6708 u64 64),Z2678,Z2678⟩,⟨Z3613,(R Z7531 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z5381,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨(R u109 Z2116 109),Z5847,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2871,(R Z6839 u68 68),Z2871,Z2871⟩,⟨Z3883,(R Z7753 u64 64),Z3883,Z3883⟩⟩,⟨⟨Z1343,Z5494,Z1343,Z1343⟩,⟨(R Z2290 u76 76),(R Z6148 u71 71),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3038,(R Z6994 u70 70),Z3038,Z3038⟩,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5066,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1408 u92 92),(R (R Z5560 u39 39) u103 103),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u46 (R u45 Z2335 45) 46),(R Z6232 u64 64),(R u46 (R u45 Z2335 45) 46),(R u46 (R u45 Z2335 45) 46)⟩,⟨(R u28 Z3068 28),(R (R Z7060 u71 71) u104 104),(R u28 Z3068 28),(R u28 Z3068 28)⟩⟩,⟨⟨Z505,Z5181,Z505,Z505⟩,⟨(R u29 Z1567 29),Z5669,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2587 49),Z6584,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3316,(R Z7265 u104 104),Z3316,Z3316⟩⟩,⟨⟨Z907,Z5316,Z907,Z907⟩,⟨Z1828,Z5783,Z1828,Z1828⟩,⟨Z2770,(R (R Z6745 u68 68) u71 71),Z2770,Z2770⟩,⟨Z3694,Z7559,Z3694,Z3694⟩⟩,⟨⟨Z1160,Z5403,Z1160,Z1160⟩,⟨Z2189,(R Z5968 u68 68),Z2189,Z2189⟩,⟨Z2970,(R (R Z6861 u68 68) u104 104),Z2970,Z2970⟩,⟨(R (R Z4282 u39 39) u103 103),(R Z7797 u104 104),(R (R Z4282 u39 39) u103 103),(R (R Z4282 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5097,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 (R u12 Z1427 12) 28),Z5598,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R (R Z2482 u104 104) u110 110),Z6364,(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,⟨(R Z3103 u92 92),(R (R Z7099 u71 71) u104 104),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z556,Z5206,Z556,Z556⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5701,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2628,(R (R Z6628 u64 64) u104 104),Z2628,Z2628⟩,⟨Z3384,Z7357,Z3384,Z3384⟩⟩,⟨⟨Z962,Z5347,Z962,Z962⟩,⟨(R (R Z1866 u68 68) u104 104),Z5809,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2789,(R Z6770 u68 68),Z2789,Z2789⟩,⟨Z3800,(R Z7609 u104 104),Z3800,Z3800⟩⟩,⟨⟨(R u88 Z1238 88),Z5451,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2239,(R Z6012 u68 68),Z2239,Z2239⟩,⟨Z2991,(R Z6879 u68 68),Z2991,Z2991⟩,⟨Z4430,Z7825,Z4430,Z4430⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z5133,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u93 Z1490 93),(R (R Z5617 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2514 113),(R Z6420 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z7146 u71 71) u104 104),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R (R Z5250 u39 39) u103 103),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1755,Z5724,Z1755,Z1755⟩,⟨Z2660,(R Z6672 u64 64),Z2660,Z2660⟩,⟨Z3501,(R Z7394 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z993,Z5368,Z993,Z993⟩,⟨(R (R (R Z1976 u70 70) u104 104) u110 110),(R (R Z5828 u39 39) u103 103),(R (R (R Z1976 u70 70) u104 104) u110 110),(R (R (R Z1976 u70 70) u104 104) u110 110)⟩,⟨(R Z2839 u103 103),(R Z6804 u68 68),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3854,Z7734,Z3854,Z3854⟩⟩,⟨⟨(R u93 Z1292 93),Z5480,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u12 Z2261 12),(R Z6074 u70 70),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3018,(R Z6946 u70 70),Z3018,Z3018⟩,⟨Z4546,(R Z7848 u64 64),Z4546,Z4546⟩⟩⟩,⟨⟨⟨(R u65 Z441 65),Z5159,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1509 29),Z5638,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2549 113),Z6546,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3297,Z7206,Z3297,Z3297⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z5285 u39 39) u103 103),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1811,Z5748,Z1811,Z1811⟩,⟨(R u49 Z2682 49),(R (R Z6717 u68 68) u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3619,Z7536,Z3619,Z3619⟩⟩,⟨⟨(R u93 Z1076 93),Z5385,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2136,Z5853,Z2136,Z2136⟩,⟨(R u88 Z2879 88),(R Z6843 u68 68),(R u88 Z2879 88),(R u88 Z2879 88)⟩,⟨Z4138,(R Z7762 u64 64),Z4138,Z4138⟩⟩,⟨⟨(R Z1354 u92 92),Z5501,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2294 u76 76),Z6170,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3045,(R Z7005 u70 70),Z3045,Z3045⟩,(R (R Z4626 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4636 u39 39) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1360,Z5522,Z1360,Z1360⟩,⟨(R u109 Z2322 109),Z6200,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3050,(R Z7017 u70 70),Z3050,Z3050⟩⟩,⟨⟨Z466,(R (R Z5165 u39 39) u103 103),Z466,Z466⟩,⟨(R u93 Z1532 93),Z5649,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2554 113),Z6560,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3304,Z7217,Z3304,Z3304⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5291 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1817 u103 103),(R (R Z5761 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2731,(R (R (R Z6730 u64 64) u68 68) u70 70),Z2731,Z2731⟩,⟨Z3639,(R Z7542 u104 104),Z3639,Z3639⟩⟩,⟨⟨Z1091,(R (R Z5390 u39 39) u103 103),Z1091,Z1091⟩,⟨(R Z2160 u41 41),Z5864,(R Z2160 u41 41),(R Z2160 u41 41)⟩,⟨(R u49 Z2895 49),(R Z6850 u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨(R (R Z4160 u39 39) u103 103),(R (R Z7775 u64 64) u104 104),(R (R Z4160 u39 39) u103 103),(R (R Z4160 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5077,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z1414 28),Z5575,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u109 Z2409 109),(R Z6264 u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3083,(R Z7085 u71 71),Z3083,Z3083⟩⟩,⟨⟨Z510,Z5186,Z510,Z510⟩,⟨(R u93 Z1590 93),Z5679,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2602 113),(R Z6600 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3328,Z7274,Z3328,Z3328⟩⟩,⟨⟨Z926,Z5321,Z926,Z926⟩,⟨Z1833,(R (R Z5792 u39 39) u103 103),Z1833,Z1833⟩,⟨Z2777,(R Z6754 u68 68),Z2777,Z2777⟩,⟨Z3758,Z7590,Z3758,Z3758⟩⟩,⟨⟨(R u88 Z1178 88),Z5409,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R (R Z2211 u41 41) u47 47),(R Z5990 u68 68),(R (R Z2211 u41 41) u47 47),(R (R Z2211 u41 41) u47 47)⟩,⟨Z2978,(R Z6866 u68 68),Z2978,Z2978⟩,⟨Z4302,(R Z7804 u104 104),Z4302,Z4302⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5107 u39 39) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u28 (R u12 Z1433 12) 28),Z5605,(R u28 (R u12 Z1433 12) 28),(R u28 (R u12 Z1433 12) 28)⟩,⟨(R u49 Z2500 49),Z6374,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7128 u71 71),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z561 u76 76),Z5218,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5708,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2645,Z6640,Z2645,Z2645⟩,⟨Z3462,(R Z7372 u104 104),Z3462,Z3462⟩⟩,⟨⟨Z980,Z5354,Z980,Z980⟩,⟨(R u109 Z1906 109),Z5816,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2817,(R Z6776 u68 68),Z2817,Z2817⟩,⟨Z3826,Z7616,Z3826,Z3826⟩⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),Z5460,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z2245,(R Z6022 u68 68),Z2245,Z2245⟩,⟨Z2997,(R (R Z6888 u70 70) u71 71),Z2997,Z2997⟩,⟨(R (R Z4482 u39 39) u103 103),(R Z7831 u64 64),(R (R Z4482 u39 39) u103 103),(R (R Z4482 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨Z267,(R (R Z5140 u39 39) u103 103),Z267,Z267⟩,⟨(R u93 Z1495 93),Z5624,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2522,Z6432,Z2522,Z2522⟩,⟨Z3258,(R (R Z7157 u64 64) u71 71),Z3258,Z3258⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5260 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1762,(R (R Z5729 u39 39) u103 103),Z1762,Z1762⟩,⟨Z2669,Z6682,Z2669,Z2669⟩,⟨Z3531,Z7495,Z3531,Z3531⟩⟩,⟨⟨(R u28 Z1004 28),(R (R Z5374 u39 39) u103 103),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R Z2051 u39 39),(R (R Z5835 u39 39) u103 103),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2852,(R Z6811 u68 68),Z2852,Z2852⟩,⟨Z3866,(R Z7742 u104 104),Z3866,Z3866⟩⟩,⟨⟨(R u28 Z1318 28),(R (R Z5485 u39 39) u103 103),(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨Z2273,(R Z6088 u70 70),Z2273,Z2273⟩,⟨Z3030,(R Z6954 u70 70),Z3030,Z3030⟩,Z4576⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4646 u39 39) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1380,Z5529,Z1380,Z1380⟩,⟨(R u109 Z2326 109),Z6212,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3055,(R (R Z7026 u64 64) u70 70),Z3055,Z3055⟩⟩,⟨⟨Z478,(R (R Z5169 u39 39) u103 103),Z478,Z478⟩,⟨(R u93 Z1536 93),(R (R Z5655 u39 39) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2558 113),(R Z6570 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3308,Z7225,Z3308,Z3308⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5302,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1821,(R (R Z5765 u39 39) u103 103),Z1821,Z1821⟩,⟨Z2748,(R (R Z6738 u68 68) u71 71),Z2748,Z2748⟩,⟨Z3645,Z7546,Z3645,Z3645⟩⟩,⟨⟨(R u88 Z1122 88),(R (R Z5394 u39 39) u103 103),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2178,(R (R Z5954 u68 68) u70 70),Z2178,Z2178⟩,⟨(R u113 Z2939 113),(R Z6854 u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z4210,(R Z7781 u64 64),Z4210,Z4210⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5082,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5587,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u109 Z2424 109),Z6276,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3090,(R Z7089 u71 71),Z3090,Z3090⟩⟩,⟨⟨(R u12 Z519 12),Z5196,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1594 93),(R (R Z5683 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2612 113),(R Z6608 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3351,Z7288,Z3351,Z3351⟩⟩,⟨⟨Z932,Z5325,Z932,Z932⟩,⟨Z1837,Z5796,Z1837,Z1837⟩,⟨Z2781,(R Z6758 u68 68),Z2781,Z2781⟩,⟨Z3765,Z7601,Z3765,Z3765⟩⟩,⟨⟨(R Z1200 u71 71),Z5417,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z2223,(R (R Z5998 u68 68) u104 104),Z2223,Z2223⟩,⟨Z2984,(R Z6870 u68 68),Z2984,Z2984⟩,⟨Z4332,(R (R Z7811 u64 64) u104 104),Z4332,Z4332⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5114,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5610,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2507 113),Z6382,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3202,(R (R Z7137 u71 71) u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z5232,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1734,Z5714,Z1734,Z1734⟩,⟨Z2649,Z6654,Z2649,Z2649⟩,⟨Z3489,Z7377,Z3489,Z3489⟩⟩,⟨⟨Z984,Z5359,Z984,Z984⟩,⟨Z1940,(R (R Z5820 u39 39) u103 103),Z1940,Z1940⟩,⟨Z2828,(R Z6797 u68 68),Z2828,Z2828⟩,⟨Z3842,(R Z7622 u64 64),Z3842,Z3842⟩⟩,⟨⟨(R u88 (R u72 Z1247 72) 88),Z5466,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u12 Z2251 12),(R (R Z6032 u70 70) u71 71),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3002,(R Z6901 u70 70),Z3002,Z3002⟩,⟨Z4514,Z7840,Z4514,Z4514⟩⟩⟩,⟨⟨⟨(R Z273 u8 8),Z5146,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u93 Z1499 93),(R (R Z5628 u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2526 49),(R Z6448 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3263,(R Z7168 u71 71),Z3263,Z3263⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R (R Z5269 u39 39) u103 103),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R Z1786 u39 39),Z5735,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2675,Z6696,Z2675,Z2675⟩,⟨Z3589,(R Z7523 u104 104),Z3589,Z3589⟩⟩,⟨⟨Z1019,Z5378,Z1019,Z1019⟩,⟨(R Z2056 u8 8),Z5841,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2867,(R Z6815 u68 68),Z2867,Z2867⟩,⟨Z3875,Z7748,Z3875,Z3875⟩⟩,⟨⟨Z1327,Z5491,Z1327,Z1327⟩,⟨Z2280,(R Z6132 u71 71),Z2280,Z2280⟩,⟨Z3034,(R (R Z6963 u70 70) u104 104),Z3034,Z3034⟩,(R (R Z4589 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5057,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1405,(R (R Z5551 u39 39) u103 103),Z1405,Z1405⟩,⟨(R u46 (R u45 Z2332 45) 46),Z6224,(R u46 (R u45 Z2332 45) 46),(R u46 (R u45 Z2332 45) 46)⟩,⟨(R u28 Z3062 28),(R Z7047 u71 71),(R u28 Z3062 28),(R u28 Z3062 28)⟩⟩,⟨⟨Z502,Z5176,Z502,Z502⟩,⟨(R u29 Z1557 29),Z5660,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2578 49),Z6578,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3313,Z7252,Z3313,Z3313⟩⟩,⟨⟨Z904,Z5308,Z904,Z904⟩,⟨Z1825,Z5771,Z1825,Z1825⟩,⟨Z2757,(R (R Z6742 u68 68) u71 71),Z2757,Z2757⟩,⟨Z3689,Z7553,Z3689,Z3689⟩⟩,⟨⟨(R u88 Z1136 88),Z5400,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R Z2185 u110 110),(R Z5962 u68 68),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z2964,(R (R Z6858 u68 68) u104 104),Z2964,Z2964⟩,⟨Z4276,Z7789,Z4276,Z4276⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5093,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 Z1424 28),Z5594,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u80 Z2468 80),(R Z6292 u64 64),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3100 u92 92),(R (R Z7094 u64 64) u71 71),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z551,Z5202,Z551,Z551⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5697,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2616 113),(R Z6620 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3359,Z7317,Z3359,Z3359⟩⟩,⟨⟨Z957,Z5342,Z957,Z957⟩,⟨Z1852,Z5801,Z1852,Z1852⟩,⟨Z2785,(R (R Z6763 u64 64) u68 68),Z2785,Z2785⟩,⟨Z3793,(R Z7606 u104 104),Z3793,Z3793⟩⟩,⟨⟨(R u88 Z1234 88),Z5440,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z2236,(R Z6006 u68 68),Z2236,Z2236⟩,⟨Z2988,(R Z6876 u68 68),Z2988,Z2988⟩,⟨Z4364,Z7820,Z4364,Z4364⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5119 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1487 93),Z5614,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2511 113),(R Z6400 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3208 u110 110),(R Z7143 u71 71),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z5244,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨Z1749,Z5719,Z1749,Z1749⟩,⟨Z2653,Z6664,Z2653,Z2653⟩,⟨Z3496,(R Z7387 u64 64),Z3496,Z3496⟩⟩,⟨⟨Z989,(R (R Z5365 u39 39) u103 103),Z989,Z989⟩,⟨(R (R (R Z1972 u70 70) u104 104) u110 110),(R (R Z5825 u39 39) u103 103),(R (R (R Z1972 u70 70) u104 104) u110 110),(R (R (R Z1972 u70 70) u104 104) u110 110)⟩,⟨(R Z2836 u103 103),(R Z6801 u68 68),(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3848,(R Z7629 u64 64),Z3848,Z3848⟩⟩,⟨⟨(R u93 Z1281 93),(R (R Z5473 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u12 Z2257 12),(R Z6064 u70 70),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3011,(R Z6908 u70 70),Z3011,Z3011⟩,⟨Z4526,(R Z7845 u64 64),Z4526,Z4526⟩⟩⟩,⟨⟨⟨(R u1 Z408 1),Z5155,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1504 29),Z5634,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2530 49),(R Z6540 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3294,(R Z7187 u64 64),Z3294,Z3294⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5281,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1799,Z5740,Z1799,Z1799⟩,⟨Z2679,(R Z6712 u64 64),Z2679,Z2679⟩,⟨Z3614,Z7532,Z3614,Z3614⟩⟩,⟨⟨Z1042,(R (R Z5382 u39 39) u103 103),Z1042,Z1042⟩,⟨(R u109 Z2121 109),Z5848,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u88 Z2873 88),(R (R Z6840 u68 68) u104 104),(R u88 Z2873 88),(R u88 Z2873 88)⟩,⟨Z3885,(R Z7758 u64 64),Z3885,Z3885⟩⟩,⟨⟨Z1350,Z5495,Z1350,Z1350⟩,⟨(R Z2291 u76 76),(R Z6150 u71 71),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3042,(R (R Z7001 u70 70) u104 104),Z3042,Z3042⟩,Z4608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5068,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1409 u92 92),(R (R Z5561 u39 39) u103 103),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u46 (R u45 Z2336 45) 46),Z6240,(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,⟨(R u28 Z3072 28),(R Z7061 u71 71),(R u28 Z3072 28),(R u28 Z3072 28)⟩⟩,⟨⟨(R Z506 u76 76),Z5182,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1568 29),Z5671,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2588 49),Z6588,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3318,(R Z7266 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z908,Z5317,Z908,Z908⟩,⟨Z1829,Z5787,Z1829,Z1829⟩,⟨Z2771,(R (R (R Z6747 u64 64) u68 68) u71 71),Z2771,Z2771⟩,⟨Z3708,(R Z7560 u64 64),Z3708,Z3708⟩⟩,⟨⟨Z1165,Z5404,Z1165,Z1165⟩,⟨Z2197,(R Z5974 u68 68),Z2197,Z2197⟩,⟨Z2972,(R (R (R Z6862 u64 64) u68 68) u104 104),Z2972,Z2972⟩,⟨(R (R Z4284 u39 39) u103 103),(R Z7798 u104 104),(R (R Z4284 u39 39) u103 103),(R (R Z4284 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z5098,(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨(R u28 (R u12 Z1429 12) 28),Z5599,(R u28 (R u12 Z1429 12) 28),(R u28 (R u12 Z1429 12) 28)⟩,⟨(R u49 Z2490 49),Z6366,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3104 u92 92),(R Z7101 u71 71),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨Z557,Z5210,Z557,Z557⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5702,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2635,Z6630,Z2635,Z2635⟩,⟨Z3385,Z7358,Z3385,Z3385⟩⟩,⟨⟨Z967,Z5348,Z967,Z967⟩,⟨(R (R Z1867 u68 68) u104 104),Z5812,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2796,(R (R Z6771 u68 68) u104 104),Z2796,Z2796⟩,⟨Z3811,(R (R Z7611 u64 64) u104 104),Z3811,Z3811⟩⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),Z5452,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z2240,(R Z6014 u68 68),Z2240,Z2240⟩,⟨Z2993,(R (R Z6880 u64 64) u68 68),Z2993,Z2993⟩,⟨(R (R Z4438 u39 39) u103 103),(R Z7826 u64 64),(R (R Z4438 u39 39) u103 103),(R (R Z4438 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5136,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u93 Z1491 93),Z5618,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2515 113),Z6424,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z7150 u71 71) u104 104),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5253,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1756,(R (R Z5725 u39 39) u103 103),Z1756,Z1756⟩,⟨Z2662,Z6674,Z2662,Z2662⟩,⟨Z3503,Z7491,Z3503,Z3503⟩⟩,⟨⟨(R u28 Z997 28),Z5369,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z2041,(R (R Z5829 u39 39) u103 103),Z2041,Z2041⟩,⟨Z2840,(R (R Z6805 u64 64) u68 68),Z2840,Z2840⟩,⟨Z3855,Z7735,Z3855,Z3855⟩⟩,⟨⟨(R u93 Z1293 93),(R (R Z5481 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u12 Z2262 12),(R Z6076 u70 70),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3023,(R Z6949 u70 70),Z3023,Z3023⟩,⟨Z4556,Z7849,Z4556,Z4556⟩⟩⟩,⟨⟨⟨(R u65 Z446 65),Z5160,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1510 29),Z5640,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2550 113),Z6548,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3299,(R Z7207 u104 104),Z3299,Z3299⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z5287 u39 39) u103 103),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R Z1812 u103 103),Z5750,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2708 113),(R (R Z6722 u68 68) u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3632,(R Z7538 u64 64),Z3632,Z3632⟩⟩,⟨⟨(R u93 Z1077 93),Z5386,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2150,Z5855,Z2150,Z2150⟩,⟨(R u88 Z2881 88),(R Z6845 u68 68),(R u88 Z2881 88),(R u88 Z2881 88)⟩,⟨Z4146,(R Z7769 u104 104),Z4146,Z4146⟩⟩,⟨⟨(R Z1355 u92 92),Z5505,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2318 109),Z6172,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3046,(R Z7006 u70 70),Z3046,Z3046⟩,(R (R Z4628 u39 39) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25748 ok25748)
