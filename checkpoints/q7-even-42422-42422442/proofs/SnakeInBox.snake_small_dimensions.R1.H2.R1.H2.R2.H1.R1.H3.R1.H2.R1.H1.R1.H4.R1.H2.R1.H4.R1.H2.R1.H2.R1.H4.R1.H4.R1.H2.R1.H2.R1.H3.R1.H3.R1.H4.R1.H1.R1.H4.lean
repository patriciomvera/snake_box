import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s34248 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309935) (lf 936825693675814920) (lf 57349)) (node (lf 103915460010125) (lf 1135019267223158860) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886822541) (lf 9371729702649489375262) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040730801) (lf 1008911876090347584) (lf 16040730801) (lf 16040730801))) (node (node (lf 42333143932939) (lf 878294296783290396) (lf 792723703766220812) (lf 42333143932939)) (node (lf 93091568025198314593222676) (lf 900812289282998288) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15101255893) (lf 8264961092519480180776) (lf 15101255893) (lf 15101255893)) (node (lf 860217) (lf 85221546491912) (lf 860217) (lf 860217))) (node (node (lf 1286299) (lf 819747502097350696) (lf 1098956382189060110) (lf 1286299)) (node (lf 2056363) (lf 116553870327824) (lf 2056363) (lf 2056363)) (node (lf 17114603743) (lf 918828887218683948) (lf 17114603743) (lf 17114603743)) (node (lf 3457297) (lf 11812429844) (lf 3457297) (lf 3457297))) (node (node (lf 100617059377319) (lf 1008905279020490804) (lf 8707908129171172032550) (lf 100617059377319)) (node (lf 117111747322053) (lf 9371756723147742019612) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257863) (lf 9297978767246163886132) (lf 15638257863) (lf 15638257863)) (node (lf 3522881) (lf 138001863180344) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 3506559) (lf 1044925280483049480) (lf 1335443)) (node (lf 97318524510375) (lf 139646433083459) (lf 97318524510375) (lf 97318524510375)) (node (lf 100949364644900102929465358) (lf 7379562407478526738462) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 8265060189303468556360) (lf 16443662515) (lf 16443662515))) (node (node (lf 918828892453707914) (lf 918820090991370268) (lf 936845488912203788) (lf 918828892453707914)) (node (lf 34638307581975) (lf 1135001672419213328) (lf 34638307581975) (lf 34638307581975)) (node (lf 680011) (lf 918826688195428392) (lf 680011) (lf 680011)) (node (lf 1139548161054572732) (lf 114359611817992) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10551960982613777399822) (lf 783720904101576748) (lf 891803990382395414) (lf 10551960982613777399822)) (node (lf 12953559197) (lf 6346391615862070296604) (lf 12953559197) (lf 12953559197)) (node (lf 1892581) (lf 7084360467899201519662) (lf 1892581) (lf 1892581)) (node (lf 3440927) (lf 138001863180310) (lf 3440927) (lf 3440927))) (node (node (lf 57727112241189) (lf 1144014371850010678) (lf 1098992670099800144) (lf 57727112241189)) (node (lf 1035937878814244998) (lf 900805692616146972) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638241449) (lf 9298077846437966217268) (lf 15638241449) (lf 15638241449)) (node (lf 3391821) (lf 138005219033144) (lf 3391821) (lf 3391821)))) (node (node (node (lf 107763146522757) (lf 107214463729680) (lf 129749620293640) (lf 107763146522757)) (node (lf 106114751783085) (lf 1144037461594194016) (lf 106114751783085) (lf 106114751783085)) (node (lf 12396644407632502259728) (lf 9298077834343338311710) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1135041812513980628) (lf 1008918473160114252) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 86871016292486) (lf 878294296917508126) (lf 9003056020057410568204) (lf 86871016292486)) (node (lf 35737953558581) (lf 954862082686615568) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956932425629850) (lf 6715398563727063498796) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1040449) (lf 96767426265100) (lf 1040449) (lf 1040449))) (node (node (lf 319523) (lf 1008913530458210348) (lf 96768029556772) (lf 319523)) (node (lf 4228243487) (lf 756690504540028956) (lf 4228243487) (lf 4228243487)) (node (lf 7315726437) (lf 7822284274044454305838) (lf 7315726437) (lf 7315726437)) (node (lf 3424553) (lf 96768164585510) (lf 3424553) (lf 3424553))) (node (node (lf 96768366002340) (lf 1008911876090257472) (lf 1108015258624950328) (lf 96768366002340)) (node (lf 114912455614661) (lf 9298113862040845713436) (lf 114912455614661) (lf 114912455614661)) (node (lf 13429720636300764741676) (lf 9371810780636921724982) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3473749) (lf 1130533262130511942) (lf 3473749) (lf 3473749)))) (node (node (node (lf 40134926016521) (lf 13086867472) (lf 1062977062656868360) (lf 40134926016521)) (node (lf 12148170899) (lf 1134992876326060048) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726246480931749908) (lf 7379472340983537303592) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140204310192311) (lf 1135024762163740750) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 46731190509587) (lf 954849988058832926) (lf 7674593210272011567118) (lf 46731190509587)) (node (lf 1007679) (lf 954868679756480528) (lf 1007679) (lf 1007679)) (node (lf 14832803997) (lf 7527091331768779194412) (lf 14832803997) (lf 14832803997)) (node (lf 3514795) (lf 1130493675953225742) (lf 3514795) (lf 3514795))) (node (node (lf 99517413499013) (lf 1008901984982138926) (lf 8707800041680603316260) (lf 99517413499013)) (node (lf 12953559217) (lf 6715398554930970476572) (lf 12953559217) (lf 12953559217)) (node (lf 15906676901) (lf 9371864819434403758126) (lf 15906676901) (lf 15906676901)) (node (lf 3424565) (lf 107763951951940) (lf 3424565) (lf 3424565))) (node (node (lf 1417261) (lf 1008916280780783688) (lf 9076843028238220197958) (lf 1417261)) (node (lf 1679437) (lf 6715389548831227346974) (lf 1679437) (lf 1679437)) (node (lf 61030076637231) (lf 9371954895824997842998) (lf 61030076637231) (lf 61030076637231)) (node (lf 3473761) (lf 1130538761970434152) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 78069083783176) (lf 1106053)) (node (lf 8707655931444491223180) (lf 1144026463994478659) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132620) (lf 810734799580200990) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638077617) (lf 8265096213702441074752) (lf 15638077617) (lf 15638077617))) (node (node (lf 42334217707533) (lf 783715955829489692) (lf 7674584201973245181964) (lf 42334217707533)) (node (lf 1098981675319574692) (lf 1134999473395925008) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1761481) (lf 864783492666884136) (lf 1761481) (lf 1761481)) (node (lf 1007731) (lf 16844488712) (lf 1007731) (lf 1007731))) (node (node (lf 1286173) (lf 900827139132686376) (lf 9076734911060837531662) (lf 1286173)) (node (lf 4362575925) (lf 139646433083408) (lf 4362575925) (lf 4362575925)) (node (lf 17114587295) (lf 9298077842039919706156) (lf 17114587295) (lf 17114587295)) (node (lf 3195157) (lf 138001997414420) (lf 3195157) (lf 3195157))) (node (node (lf 127005875314855) (lf 1144013269854871604) (lf 114361021104184) (lf 127005875314855)) (node (lf 8412670172896167502018) (lf 819740899323330588) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 864790089736650804) (lf 16040911015) (lf 16040911015)) (node (lf 3227973) (lf 138002668585016) (lf 3227973) (lf 3227973)))) (node (node (node (lf 872488965) (lf 89620801110032) (lf 1044926379994693640) (lf 872488965)) (node (lf 105015240155279) (lf 1008922877850550356) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535523156041) (lf 7896071241543333707806) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007157) (lf 1008916274136858696) (lf 2007157) (lf 2007157))) (node (node (lf 17043571204107) (lf 954848888547205148) (lf 882782497342423052) (lf 17043571204107)) (node (lf 93696104730989123407855638) (lf 864786790262095888) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810635) (lf 9298077839840896450600) (lf 1810635) (lf 1810635)) (node (lf 8523800687) (lf 129752774836232) (lf 8523800687) (lf 8523800687))) (node (node (lf 1302685) (lf 864785690951942188) (lf 1107976775717404694) (lf 1302685)) (node (lf 16980091061) (lf 7084261378811794538524) (lf 16980091061) (lf 16980091061)) (node (lf 1876131) (lf 9371756733043346669614) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 138004547862550) (lf 3178789) (lf 3178789))) (node (node (lf 31338833158153) (lf 918839888039215168) (lf 936856480001851448) (lf 31338833158153)) (node (lf 44535120453701) (lf 9298059818845317169180) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960491) (lf 8265096207105371308084) (lf 7449960491) (lf 7449960491)) (node (lf 3539277) (lf 1044942876092203076) (lf 3539277) (lf 3539277)))) (node (node (node (lf 2617319431) (lf 105564055535632) (lf 936856480001851400) (lf 2617319431)) (node (lf 12953460911) (lf 1144052852273938499) (lf 12953460911) (lf 12953460911)) (node (lf 15101206729) (lf 1008893184392675358) (lf 15101206729) (lf 15101206729)) (node (lf 1135041811574325428) (lf 8265096220299510841420) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 783713206178758790) (lf 878297595452440606) (lf 747675606019391502) (lf 783713206178758790)) (node (lf 4362543159) (lf 1144013269854748688) (lf 4362543159) (lf 4362543159)) (node (lf 8389402717) (lf 7895990184446622285868) (lf 8389402717) (lf 8389402717)) (node (lf 8389402689) (lf 137998104985612) (lf 8389402689) (lf 8389402689))) (node (node (lf 1368227) (lf 1144008871808360492) (lf 1044931881579905060) (lf 1368227)) (node (lf 12953575599) (lf 6641602571436743295004) (lf 12953575599) (lf 12953575599)) (node (lf 7852630117) (lf 9371810776238875213870) (lf 7852630117) (lf 7852630117)) (node (lf 3375405) (lf 1130511269750145062) (lf 3375405) (lf 3375405))) (node (node (lf 127555161366694) (lf 1135014321366990912) (lf 9076689904751377694788) (lf 127555161366694)) (node (lf 128107132035271) (lf 9298167905236374257692) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127639725) (lf 8265042165009354391606) (lf 139104127639725) (lf 139104127639725)) (node (lf 3424599) (lf 1044949473161969744) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740205152082650513412) (lf 123151745310736) (lf 6051171644292049518604) (lf 9740205152082650513412)) (node (lf 8929043885775664726162) (lf 783713199668314128) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269653364932) (lf 9371720700947792756776) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1112522164304265398) (lf 1144052852273938510) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10182981059645083369476) (lf 1008893184392585246) (lf 882802293517877262) (lf 10182981059645083369476)) (node (lf 1548467) (lf 1144019866924613648) (lf 1548467) (lf 1548467)) (node (lf 9298167940976408625308) (lf 7379562415175108132908) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3211529) (lf 96767426281486) (lf 3211529) (lf 3211529))) (node (node (lf 8412490009117514285188) (lf 1135002771931029550) (lf 9076861023945032040484) (lf 8412490009117514285188)) (node (lf 614467) (lf 783712102304301084) (lf 614467) (lf 614467)) (node (lf 9003074085041038983332) (lf 1135002771931119662) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408183) (lf 114361021718608) (lf 3408183) (lf 3408183))) (node (node (lf 11068532865973856059428) (lf 1144024269602144328) (lf 9076843033735778336848) (lf 11068532865973856059428)) (node (lf 44535388872717) (lf 7895981169550786134046) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718443) (lf 7896107289032050409536) (lf 17114718443) (lf 17114718443)) (node (lf 3162467) (lf 1130537662727225452) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 1098956382188716040) (lf 1597573)) (node (lf 1433647) (lf 117653516173379) (lf 1433647) (lf 1433647)) (node (lf 61028331806791) (lf 9371756724247253647390) (lf 61028331806791) (lf 61028331806791)) (node (lf 130857723101360) (lf 9298122889031309770816) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 95118293049483) (lf 819744752848519196) (lf 792724803277864972) (lf 95118293049483)) (node (lf 134153036538020) (lf 819749693805658128) (lf 134153036538020) (lf 134153036538020)) (node (lf 1843401) (lf 9371810772940340330536) (lf 1843401) (lf 1843401)) (node (lf 2056427) (lf 137999849668616) (lf 2056427) (lf 2056427))) (node (node (lf 10478164998020038606860) (lf 954855490918711336) (lf 936838887815544852) (lf 10478164998020038606860)) (node (lf 4094074925) (lf 1144030862041055248) (lf 4094074925) (lf 4094074925)) (node (lf 1843421) (lf 1135001672419491884) (lf 1843421) (lf 1843421)) (node (lf 3375389) (lf 129752774836244) (lf 3375389) (lf 3375389))) (node (node (lf 6715398561535624495238) (lf 900827140072210486) (lf 135251742343224) (lf 6715398561535624495238)) (node (lf 8412670172895966150788) (lf 7379562406379015110684) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266164902) (lf 9298023803242437673012) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211591) (lf 138004547862584) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483134469) (lf 94568939094032) (lf 108863462883336) (lf 2483134469)) (node (lf 131403384938639) (lf 1008923970718318659) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523123217) (lf 7527172388865490616350) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727329169461) (lf 9298113886230101524552) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 25840603750411) (lf 1008913529384468508) (lf 1062926485121597452) (lf 25840603750411)) (node (lf 135801968418983) (lf 1008901980485435408) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827019) (lf 1134999473396236328) (lf 1827019) (lf 1827019)) (node (lf 1148555360443678910) (lf 138005084798984) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1843359) (lf 918828892922937388) (lf 108856349229078) (lf 1843359)) (node (lf 1564735) (lf 7895918118056491204636) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 7822239238048180518958) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 747687708499165220) (lf 3309861) (lf 3309861))) (node (node (lf 10920724715757726105608) (lf 105558351306816) (lf 1044943972181000248) (lf 10920724715757726105608)) (node (lf 44535120453641) (lf 7896125283639350624284) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943787) (lf 9371954894725486215220) (lf 16040943787) (lf 16040943787)) (node (lf 3457359) (lf 1130534361507938372) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2617434119) (lf 109962102112272) (lf 936857579513495560) (lf 2617434119)) (node (lf 12953460905) (lf 783712100156669968) (lf 12953460905) (lf 12953460905)) (node (lf 16309199059) (lf 8265096195010743402526) (lf 16309199059) (lf 16309199059)) (node (lf 8523800631) (lf 9298122895628379537484) (lf 8523800631) (lf 8523800631))) (node (node (lf 44531361882121) (lf 864780749256523806) (lf 792723703900438542) (lf 44531361882121)) (node (lf 3825639465) (lf 100060793061392) (lf 3825639465) (lf 3825639465)) (node (lf 6241820701) (lf 7084360466799689891884) (lf 6241820701) (lf 6241820701)) (node (lf 3195139) (lf 936833944040112140) (lf 3195139) (lf 3195139))) (node (node (lf 29140078370853) (lf 864786790463569966) (lf 1107982276363206692) (lf 29140078370853)) (node (lf 12819292319) (lf 7527046286976412385308) (lf 12819292319) (lf 12819292319)) (node (lf 7852564517) (lf 7896107279136445759534) (lf 7852564517) (lf 7852564517)) (node (lf 3506477) (lf 1130531060959739942) (lf 3506477) (lf 3506477))) (node (node (lf 7181033515) (lf 918844286085726280) (lf 9076734940747651481668) (lf 7181033515)) (node (lf 15638012101) (lf 7084306415907579953182) (lf 15638012101) (lf 15638012101)) (node (lf 15906676909) (lf 8265060179407863906358) (lf 15906676909) (lf 15906676909)) (node (lf 3440987) (lf 1130534362313244752) (lf 3440987) (lf 3440987)))) (node (node (node (lf 80396297311661228071944203) (lf 138551552344080) (lf 7305550241306580729868) (lf 80396297311661228071944203)) (node (lf 29140480991253) (lf 900806791724777488) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104422856248672326) (lf 9371729708147047514152) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986913385) (lf 9371954912317672259668) (lf 7986913385) (lf 7986913385))) (node (node (lf 10256632915856606773254) (lf 1144003926154002462) (lf 1062946278613024782) (lf 10256632915856606773254)) (node (lf 1564851) (lf 1135017065582231568) (lf 1564851) (lf 1564851)) (node (lf 8523620447) (lf 8265006130714777223212) (lf 8523620447) (lf 8523620447)) (node (lf 3195149) (lf 137998239203342) (lf 3195149) (lf 3195149))) (node (node (lf 30239724216359) (lf 864790088998453300) (lf 1062946280223637542) (lf 30239724216359)) (node (lf 1663171) (lf 9297942725255005323292) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 8265105211006091182126) (lf 7047274535) (lf 7047274535)) (node (lf 3473723) (lf 129754184507500) (lf 3473723) (lf 3473723))) (node (node (lf 97318390292645) (lf 112163272900684) (lf 9076897092324469669996) (lf 97318390292645)) (node (lf 100344827939109294114947140) (lf 7084333437505344225310) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718383) (lf 918839882334961728) (lf 17114718383) (lf 17114718383)) (node (lf 3178857) (lf 1130538762238869612) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1597575) (lf 3539325) (lf 96768029392904) (lf 1597575)) (node (lf 11142328850567594852390) (lf 138549404860494) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 61029271330887) (lf 7896026205547059920926) (lf 61029271330887) (lf 61029271330887)) (node (lf 7986913395) (lf 9372081002112122585152) (lf 7986913395) (lf 7986913395))) (node (node (lf 112711552966797) (lf 878307490923020316) (lf 8781397853597086302220) (lf 112711552966797)) (node (lf 31339772698647) (lf 94563234840592) (lf 31339772698647) (lf 31339772698647)) (node (lf 761931) (lf 7896107275837910876200) (lf 761931) (lf 761931)) (node (lf 139104664527037) (lf 16844783624) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1302559) (lf 1008898681950724136) (lf 96768029392918) (lf 1302559)) (node (lf 8389107757) (lf 1135030259721961488) (lf 8389107757) (lf 8389107757)) (node (lf 827459) (lf 9371909854331165917228) (lf 827459) (lf 827459)) (node (lf 3490077) (lf 138005219033108) (lf 3490077) (lf 3490077))) (node (node (lf 8486322024707295297670) (lf 1008906383028650038) (lf 936857585956028486) (lf 8486322024707295297670)) (node (lf 98531217785703672605851654) (lf 7896071240443822080028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282128667113555558440) (lf 9371846808334429126708) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3342663) (lf 134148673929272) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630814725) (lf 95662008287248) (lf 107756703383560) (lf 4630814725)) (node (lf 8781505959783715651726) (lf 1144031961552699459) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750395921) (lf 9371846796239801221150) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104664461525) (lf 9371954905720602493000) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 81605370723237347941498886) (lf 1144003926019784732) (lf 8560181039900245147660) (lf 81605370723237347941498886)) (node (lf 135252682399922) (lf 864790088797028368) (lf 135252682399922) (lf 135252682399922)) (node (lf 2056403) (lf 9298167911833444024360) (lf 2056403) (lf 2056403)) (node (lf 1040509) (lf 1130481581190922252) (lf 1040509) (lf 1040509))) (node (node (lf 15101075613) (lf 954870334929666092) (lf 792724804888477732) (lf 15101075613)) (node (lf 8523358271) (lf 6346436651858344083484) (lf 8523358271) (lf 8523358271)) (node (lf 1990851) (lf 9371765740242601426990) (lf 1990851) (lf 1990851)) (node (lf 3227943) (lf 137999715598372) (lf 3227943) (lf 3227943))) (node (node (lf 97318121824421) (lf 963875879145463872) (lf 1062963868517138488) (lf 97318121824421)) (node (lf 57729259970569) (lf 963856087936253980) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792429613) (lf 864791189248278582) (lf 68726792429613) (lf 68726792429613)) (node (lf 3244369) (lf 1130517868967493702) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355835527) (lf 112155286855696) (lf 1044949469739221000) (lf 13355835527)) (node (lf 7717953587) (lf 918820090991050768) (lf 7717953587) (lf 7717953587)) (node (lf 64327135043605) (lf 9371909846634584522782) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310421719) (lf 9372081008709192351820) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1225023080250834952) (lf 918841536971112478) (lf 8707601871202370748430) (lf 1225023080250834952)) (node (lf 499755) (lf 1144014369366392848) (lf 499755) (lf 499755)) (node (lf 15101305037) (lf 9297969755648862617644) (lf 15101305037) (lf 15101305037)) (node (lf 3326211) (lf 1062934733606715404) (lf 3326211) (lf 3326211))) (node (node (lf 95119098552453) (lf 918841538044854318) (lf 1107975676205924388) (lf 95119098552453)) (node (lf 17114325151) (lf 8264916049926136627228) (lf 17114325151) (lf 17114325151)) (node (lf 15638241477) (lf 918829986730311726) (lf 15638241477) (lf 15638241477)) (node (lf 3457327) (lf 1130537658029604902) (lf 3457327) (lf 3457327))) (node (node (lf 15772000427) (lf 109964249645128) (lf 8707800060372300988486) (lf 15772000427)) (node (lf 5302231115) (lf 9297915704756752678942) (lf 5302231115) (lf 5302231115)) (node (lf 139104127590573) (lf 8265096208204882935862) (lf 139104127590573) (lf 139104127590573)) (node (lf 3318163) (lf 1130533264412213352) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13624270987) (lf 734173611149213724) (lf 96766418649100) (lf 13624270987)) (node (lf 64324987297813) (lf 963857187447488528) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134471) (lf 8264952085320225423400) (lf 14430134471) (lf 14430134471)) (node (lf 7986815033) (lf 9372081014206750490710) (lf 7986815033) (lf 7986815033))) (node (node (lf 1269787) (lf 878296496611885096) (lf 891790796243009550) (lf 1269787)) (node (lf 1466539) (lf 963882476215304208) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 7896107278036934131756) (lf 6376054815) (lf 6376054815)) (node (lf 3244303) (lf 1062934733740933134) (lf 3244303) (lf 3244303))) (node (node (lf 88858040197222780681601030) (lf 98961281540148) (lf 936839987327336486) (lf 88858040197222780681601030)) (node (lf 97926090784102505085681668) (lf 810733700068573212) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798631) (lf 9372080992216517935150) (lf 7986798631) (lf 7986798631)) (node (lf 3408193) (lf 134152231018612) (lf 3408193) (lf 3408193))) (node (node (lf 97318390243469) (lf 963882483530252364) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 7822203200455068467230) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960209) (lf 9298077853035035983936) (lf 16040960209) (lf 16040960209)) (node (lf 3195245) (lf 738667307118723080) (lf 3195245) (lf 3195245)))))) (node (node (node (node (node (lf 155653) (lf 3342703) (lf 738668406630367240) (lf 155653)) (node (lf 130303739076749) (lf 1135019264605519939) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 7084360459103108497438) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906709713) (lf 1135012667535769664) (lf 15906709713) (lf 15906709713))) (node (node (lf 15944059559941) (lf 774708756574732316) (lf 738667308461096972) (lf 15944059559941)) (node (lf 134702322573477) (lf 918826688060915728) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430150857) (lf 9371765736944066543656) (lf 14430150857) (lf 14430150857)) (node (lf 2056315) (lf 137998104625160) (lf 2056315) (lf 2056315))) (node (node (lf 1302683) (lf 864783498371137576) (lf 1107963581578018830) (lf 1302683)) (node (lf 2056347) (lf 117653516173328) (lf 2056347) (lf 2056347)) (node (lf 15101321375) (lf 7822338316140471222316) (lf 15101321375) (lf 15101321375)) (node (lf 3490065) (lf 16845766676) (lf 3490065) (lf 3490065))) (node (node (lf 96218610196615) (lf 1008913530995081268) (lf 9076861025044543668262) (lf 96218610196615)) (node (lf 125907840344261) (lf 7084369465202851627036) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638257831) (lf 9371765743541136310324) (lf 15638257831) (lf 15638257831)) (node (lf 3547567) (lf 108859906113592) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 89620666875920) (lf 96768163627016) (lf 1597587)) (node (lf 105015240155303) (lf 139651063988302) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364644900102929432590) (lf 7527136360068471586846) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880275) (lf 9298077857433082495048) (lf 16577880275) (lf 16577880275))) (node (node (lf 7527046286980775231620) (lf 918841536836894748) (lf 1044931879969292300) (lf 7527046286980775231620)) (node (lf 65424633159703) (lf 1144008871808172048) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608356753915930) (lf 7822338313941447966760) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1139548160517701820) (lf 138002668584968) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 86441664369572064459407374) (lf 878297596391964716) (lf 936839987327189014) (lf 86441664369572064459407374)) (node (lf 16980123837) (lf 6420178592157042720796) (lf 16980123837) (lf 16980123837)) (node (lf 1925349) (lf 7379508373079091216430) (lf 1925349) (lf 1925349)) (node (lf 3473695) (lf 138001997414422) (lf 3473695) (lf 3473695))) (node (node (lf 31338833174537) (lf 1144021519950659638) (lf 1099005864239333480) (lf 31338833174537)) (node (lf 8486466154191170060422) (lf 7822320292945868685340) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638012073) (lf 9371864822732938641460) (lf 15638012073) (lf 15638012073)) (node (lf 3440973) (lf 1130512371275055172) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1105927) (lf 100066497314832) (lf 134148203675656) (lf 1105927)) (node (lf 11879702701) (lf 1144037459110920259) (lf 11879702701) (lf 11879702701)) (node (lf 12396644407632368042000) (lf 9371864810638310735902) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1135041812513980596) (lf 1135019264605536332) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 95667109314694) (lf 774708756708950046) (lf 9003074034455920082956) (lf 95667109314694)) (node (lf 31339772813353) (lf 963869282075574288) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810525) (lf 7084333445201925619756) (lf 1810525) (lf 1810525)) (node (lf 8523620417) (lf 96766419492876) (lf 8523620417) (lf 8523620417))) (node (node (lf 352291) (lf 1135001675037114412) (lf 882802294994272292) (lf 352291)) (node (lf 8523341871) (lf 8264898035527627112476) (lf 8523341871) (lf 8523341871)) (node (lf 7852597349) (lf 7896071250339426730030) (lf 7852597349) (lf 7852597349)) (node (lf 3457321) (lf 138000521805862) (lf 3457321) (lf 3457321))) (node (node (lf 1044931881915957412) (lf 1008913531800387648) (lf 7674737355146901635140) (lf 1044931881915957412)) (node (lf 13490512069) (lf 8265105201110486532124) (lf 13490512069) (lf 13490512069)) (node (lf 16980484331) (lf 7527172402059630149686) (lf 16980484331) (lf 16980484331)) (node (lf 3539285) (lf 1130534361642156102) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9740061023700435124228) (lf 116553870237712) (lf 1099005860212703240) (lf 9740061023700435124228)) (node (lf 16308936883) (lf 1144000075715018768) (lf 16308936883) (lf 16308936883)) (node (lf 14295916741) (lf 7527046293573482151976) (lf 14295916741) (lf 14295916741)) (node (lf 1144050111280365782) (lf 1144031961552699470) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 29139004465157) (lf 954870333990141982) (lf 8560036925811680657422) (lf 29139004465157)) (node (lf 417835) (lf 963875879145439248) (lf 417835) (lf 417835)) (node (lf 16980353229) (lf 819749695416352812) (lf 16980353229) (lf 16980353229)) (node (lf 3547567) (lf 747682759824424974) (lf 3547567) (lf 3547567))) (node (node (lf 125906229502117) (lf 1008901980485607470) (lf 8781587017975575740452) (lf 125906229502117)) (node (lf 106115624304816) (lf 7084333436405832597532) (lf 106115624304816) (lf 106115624304816)) (node (lf 16443547845) (lf 954858784151945262) (lf 16443547845) (lf 16443547845)) (node (lf 3506485) (lf 138001864065092) (lf 3506485) (lf 3506485))) (node (node (lf 59926403964965) (lf 1135017065582231619) (lf 9076861042636729712710) (lf 59926403964965)) (node (lf 44535388921925) (lf 7084324430306089467934) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438094895) (lf 9372080996614564446262) (lf 69826438094895) (lf 69826438094895)) (node (lf 3490145) (lf 1071986464089030764) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 936826793187459080) (lf 1138821)) (node (lf 8707709976289488486540) (lf 1144026468625399884) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854107422429315212) (lf 7896017198347805163550) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130857723298000) (lf 9298113881832055013440) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 42334217805837) (lf 783712101566103580) (lf 8560027917512914272268) (lf 42334217805837)) (node (lf 134153036538034) (lf 1144006672784883728) (lf 134153036538034) (lf 134153036538034)) (node (lf 15101239497) (lf 7896071247040891846696) (lf 15101239497) (lf 15101239497)) (node (lf 2072827) (lf 16844505096) (lf 2072827) (lf 2072827))) (node (node (lf 10478020865789331144716) (lf 918826693899681832) (lf 9003056021156922195982) (lf 10478020865789331144716)) (node (lf 4362575917) (lf 963886874261880848) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 9371864818334892130348) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 138002668584980) (lf 3277077) (lf 3277077))) (node (node (lf 100617059360903) (lf 864791194952532022) (lf 127555160834104) (lf 100617059360903)) (node (lf 7822338331541218279556) (lf 7896026204447548293148) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781959) (lf 7822284277342989189172) (lf 16577781959) (lf 16577781959)) (node (lf 3260741) (lf 127553751547960) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1409359877) (lf 107212987154448) (lf 1062940778772611080) (lf 1409359877)) (node (lf 131403519221903) (lf 1135023665269669972) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750412365) (lf 8265006123018195828766) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389566549) (lf 1135017065582280776) (lf 8389566549) (lf 8389566549))) (node (node (lf 25840603766799) (lf 963856087936163868) (lf 891789696731381772) (lf 25840603766799)) (node (lf 93696104703966975552176150) (lf 900815587817930768) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056413) (lf 9371864816135868874792) (lf 2056413) (lf 2056413)) (node (lf 115457101795695841518534718) (lf 138004547862536) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12953313437) (lf 878307491996762156) (lf 11811618838) (lf 12953313437)) (node (lf 12684992669) (lf 7379409283991684235292) (lf 12684992669) (lf 12684992669)) (node (lf 1925351) (lf 7084369475098456277038) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 138004682096662) (lf 3195173) (lf 3195173))) (node (node (lf 57728185999397) (lf 918839882200670272) (lf 1044942872669356088) (lf 57728185999397)) (node (lf 57729259987013) (lf 9371846795140289593372) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960235) (lf 8265105214304626065460) (lf 16040960235) (lf 16040960235)) (node (lf 3359055) (lf 1130531062973005892) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764803079) (lf 105557613084688) (lf 1044942872669356040) (lf 4764803079)) (node (lf 106114751766697) (lf 1144052856904466556) (lf 106114751766697) (lf 106114751766697)) (node (lf 123159329734856) (lf 1134993975838097438) (lf 123159329734856) (lf 123159329734856)) (node (lf 2023543) (lf 9298113888429124780108) (lf 2023543) (lf 2023543))) (node (node (lf 9346855575561) (lf 810737553727979550) (lf 96766552883214) (lf 9346855575561)) (node (lf 3825655849) (lf 864791188308672528) (lf 3825655849) (lf 3825655849)) (node (lf 6510321693) (lf 8264925065921484406828) (lf 6510321693) (lf 6510321693)) (node (lf 794689) (lf 882790748511567884) (lf 794689) (lf 794689))) (node (node (lf 1400995) (lf 1144021519279570988) (lf 1062946280089419812) (lf 1400995)) (node (lf 12953575583) (lf 6715389547731715719196) (lf 12953575583) (lf 12953575583)) (node (lf 7315693637) (lf 7527172397661583638574) (lf 7315693637) (lf 7315693637)) (node (lf 3391789) (lf 1130512369261789222) (lf 3391789) (lf 3391789))) (node (node (lf 127555161366692) (lf 1144019869408149568) (lf 8560226106682844512324) (lf 127555161366692)) (node (lf 15638012103) (lf 9371954881531346681884) (lf 15638012103) (lf 15638012103)) (node (lf 130307900154029) (lf 9298059833138968330294) (lf 130307900154029) (lf 130307900154029)) (node (lf 3539287) (lf 1130531063778312272) (lf 3539287) (lf 3539287)))) (node (node (node (lf 9740205152083120300038) (lf 123158389325840) (lf 6124958620587021942796) (lf 9740205152083120300038)) (node (lf 1482805) (lf 810734797835190288) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 7527055300772736909352) (lf 1761367) (lf 1761367)) (node (lf 1144050110474928310) (lf 9298122900026426048596) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 30238650327059) (lf 1008913529518686238) (lf 891809492772634638) (lf 30238650327059)) (node (lf 1548459) (lf 918844280247222288) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 864785691690139692) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 96766553710606) (lf 3293449) (lf 3293449))) (node (node (lf 8412526037914533249156) (lf 1144009973803499566) (lf 96768163774502) (lf 8412526037914533249156)) (node (lf 680003) (lf 7822203199355556839452) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 1144009971320078382) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 138002669371472) (lf 3424567) (lf 3424567))) (node (node (lf 11068532857727317475340) (lf 112155421147171) (lf 9076861048134287851600) (lf 11068532857727317475340)) (node (lf 59929625501773) (lf 8264916051025648255006) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040943791) (lf 8265042170506912530496) (lf 16040943791) (lf 16040943791)) (node (lf 3195235) (lf 1108015258624950299) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 91262015422472) (lf 1138823)) (node (lf 61026049810471) (lf 123156241842254) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523106831) (lf 7084369466302363254814) (lf 44535523106831) (lf 44535523106831)) (node (lf 130857454665904) (lf 9371909865326282195008) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 95118293049477) (lf 819740898585133084) (lf 747674507715854348) (lf 95118293049477)) (node (lf 1499191) (lf 864785690750451728) (lf 1499191) (lf 1499191)) (node (lf 123159665344712) (lf 7527172394363048755240) (lf 123159665344712) (lf 123159665344712)) (node (lf 2072701) (lf 11812429832) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663780156267462668) (lf 954870334661230632) (lf 127555160834068) (lf 85837127663780156267462668)) (node (lf 4094074909) (lf 1008923970718318608) (lf 4094074909) (lf 4094074909)) (node (lf 15101305041) (lf 8265096202707324796972) (lf 15101305041) (lf 15101305041)) (node (lf 3391773) (lf 138004547862548) (lf 3391773) (lf 3391773))) (node (node (lf 8486322024707362447522) (lf 100066497511478) (lf 891820490170613828) (lf 8486322024707362447522)) (node (lf 1630279) (lf 7527136358968959959068) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 9371810779537410097204) (lf 1908841) (lf 1908841)) (node (lf 3227975) (lf 130852286480440) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630618117) (lf 94562496643088) (lf 114361021104136) (lf 4630618117)) (node (lf 7010555477762724118670) (lf 1008923977362178134) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750412305) (lf 7822320294045380313118) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104664576213) (lf 9298122893429356281928) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 43433863667727) (lf 1134996726765027356) (lf 1071933684510556172) (lf 43433863667727)) (node (lf 135802505322663) (lf 1135002771930857488) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056415) (lf 1144006672785195048) (lf 2056415) (lf 2056415)) (node (lf 1148555360443547838) (lf 138005219033096) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 15101075615) (lf 918841537910636588) (lf 134148203675670) (lf 15101075615)) (node (lf 4362592311) (lf 8264852999531353325596) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 7896026214343152943150) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 1130494776941264932) (lf 3326245) (lf 3326245))) (node (node (lf 10920940896786378440740) (lf 107215269249088) (lf 1098987168514752568) (lf 10920940896786378440740)) (node (lf 57729259986953) (lf 8265060165114212745244) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 9372080995515052818484) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539279) (lf 1130537660042870852) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4764917767) (lf 109955995164688) (lf 1044943972181000200) (lf 4764917767)) (node (lf 864788446912544936) (lf 810733698323546128) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8929188018558074372242) (lf 9371900839435329765406) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986667575) (lf 9371909871923351961676) (lf 7986667575) (lf 7986667575))) (node (node (lf 1224988445433233416) (lf 864777994370547742) (lf 738668407972724750) (lf 1224988445433233416)) (node (lf 4362543145) (lf 963870381587218448) (lf 4362543145) (lf 4362543145)) (node (lf 8389369933) (lf 7379508371979579588652) (lf 8389369933) (lf 8389369933)) (node (lf 3219847) (lf 1130517865075179532) (lf 3219847) (lf 3219847))) (node (node (lf 88255274378863047984037892) (lf 878307492130979886) (lf 936838887815708708) (lf 88255274378863047984037892)) (node (lf 17114325175) (lf 774704903049543708) (lf 17114325175) (lf 17114325175)) (node (lf 6778560549) (lf 8265042160611307880494) (lf 6778560549) (lf 6778560549)) (node (lf 3359023) (lf 1062940781927301158) (lf 3359023) (lf 3359023))) (node (node (lf 90068884478223274941366282) (lf 918844280247222339) (lf 9076843027138708570180) (lf 90068884478223274941366282)) (node (lf 15638077641) (lf 756691604051656734) (lf 15638077641) (lf 15638077641)) (node (lf 16980484301) (lf 9298077847537477845046) (lf 16980484301) (lf 16980484301)) (node (lf 3473755) (lf 1130537660848177232) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9597722763) (lf 139648916504592) (lf 7674485122781442850828) (lf 9597722763)) (node (lf 31339638464533) (lf 918821190502694928) (lf 31339638464533) (lf 31339638464533)) (node (lf 12617996332616565440534) (lf 7379508369780556333096) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7986913337) (lf 9372081013107238862932) (lf 7986913337) (lf 7986913337))) (node (node (lf 10256777031044682629126) (lf 1144001175226966046) (lf 1098975075632054286) (lf 10256777031044682629126)) (node (lf 1564843) (lf 1144024264971190288) (lf 1564843) (lf 1564843)) (node (lf 6510338079) (lf 9298023798844391161900) (lf 6510338079) (lf 6510338079)) (node (lf 3244301) (lf 936833944174329870) (lf 3244301) (lf 3244301))) (node (node (lf 25841275035655) (lf 900818886352986164) (lf 1098975077242667046) (lf 25841275035655)) (node (lf 1728707) (lf 9371729701549977747484) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 9298122879135705120814) (lf 7449927751) (lf 7449927751)) (node (lf 3506491) (lf 138004548419692) (lf 3506491) (lf 3506491))) (node (node (lf 97318390292621) (lf 954875276826345539) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344237589254090412032012) (lf 7379481342685233922078) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203773452463) (lf 7822338327135587500096) (lf 140203773452463) (lf 140203773452463)) (node (lf 3211625) (lf 1130538762373087342) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 90163711868936) (lf 1204363)) (node (lf 11142328842320922066958) (lf 138546787237955) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 61028197523471) (lf 8264961087021922041886) (lf 61028197523471) (lf 61028197523471)) (node (lf 111830139851395719213236274) (lf 918844280381472840) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 774704907278172292) (lf 900805692213452828) (lf 96766418944012) (lf 774704907278172292)) (node (lf 65424767508519) (lf 954857684640038928) (lf 65424767508519) (lf 65424767508519)) (node (lf 1007709) (lf 8265042157312772997160) (lf 1007709) (lf 1007709)) (node (lf 139104127525053) (lf 107762541953032) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10551816850382935736334) (lf 1008913530189774888) (lf 936838887815544854) (lf 10551816850382935736334)) (node (lf 8389107741) (lf 1144037459110920208) (lf 8389107741) (lf 8389107741)) (node (lf 843843) (lf 9298167914032467279916) (lf 843843) (lf 843843)) (node (lf 3522845) (lf 11812429846) (lf 3522845) (lf 3522845))) (node (node (lf 1384489) (lf 1008906378532118582) (lf 1044943977013116998) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 8265006121918684200988) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257865) (lf 918833285265195060) (lf 15638257865) (lf 15638257865)) (node (lf 3424585) (lf 138005084799032) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11074117765) (lf 107214061027344) (lf 108856349229064) (lf 11074117765)) (node (lf 8781505959783715618958) (lf 1135030262339436640) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750363153) (lf 918821190637289502) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104664461493) (lf 9372081006510169096264) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 96217938911371) (lf 1144000075715338268) (lf 8560226075896518934540) (lf 96217938911371)) (node (lf 135252212596902) (lf 900818886352863248) (lf 135252212596902) (lf 135252212596902)) (node (lf 1728667) (lf 9371954888128416448552) (lf 1728667) (lf 1728667)) (node (lf 8523849825) (lf 137998104690700) (lf 8523849825) (lf 8523849825))) (node (node (lf 1843393) (lf 963864884029186092) (lf 747687701855387684) (lf 1843393)) (node (lf 4228309039) (lf 6420223628153316507676) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 7379562416274619760686) (lf 1990819) (lf 1990819)) (node (lf 3260711) (lf 1044925283906158628) (lf 3260711) (lf 3260711))) (node (node (lf 128104447402149) (lf 963877535526600768) (lf 1107999865461932088) (lf 128104447402149)) (node (lf 57729796874249) (lf 1008892084881047580) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792233005) (lf 7896071254737473241142) (lf 68726792233005) (lf 68726792233005)) (node (lf 3375445) (lf 1044943973456347206) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13356032135) (lf 112163272884240) (lf 1062963868517138440) (lf 13356032135)) (node (lf 3691405331) (lf 85767141687312) (lf 3691405331) (lf 3691405331)) (node (lf 12544308438262509879364) (lf 9298167906335885885470) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140204310421687) (lf 963886874261880910) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1204243) (lf 89620801503262) (lf 9002749776382260445198) (lf 1204243)) (node (lf 1007677) (lf 900825483422728208) (lf 1007677) (lf 1007677)) (node (lf 16980386013) (lf 9371756731943835041836) (lf 16980386013) (lf 16980386013)) (node (lf 3350935) (lf 1130533258238197772) (lf 3350935) (lf 3350935))) (node (node (lf 125905692598437) (lf 95668451000366) (lf 7674728330355460833316) (lf 125905692598437)) (node (lf 1581121) (lf 9297933718055750565916) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 7822338317239982850094) (lf 15638241445) (lf 15638241445)) (node (lf 3506479) (lf 1130538757541249062) (lf 3506479) (lf 3506479))) (node (node (lf 11745452171) (lf 954873077803057219) (lf 9002947965552190685254) (lf 11745452171)) (node (lf 15772262603) (lf 9371702681051725103134) (lf 15772262603) (lf 15772262603)) (node (lf 139104127393965) (lf 8265105215404137693238) (lf 139104127393965) (lf 139104127393965)) (node (lf 3375457) (lf 1071984265065775208) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1155085) (lf 711654507528044572) (lf 96766418665484) (lf 1155085)) (node (lf 93089501971846011145191444) (lf 1008893184392282128) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14967038151) (lf 7379517376979811090472) (lf 14967038151) (lf 14967038151)) (node (lf 958569) (lf 9372081019704308629600) (lf 958569) (lf 958569))) (node (node (lf 237595) (lf 783718705078321192) (lf 936826793187803150) (lf 237595)) (node (lf 1466523) (lf 1008918473160097808) (lf 1466523) (lf 1466523)) (node (lf 8523604047) (lf 8265042159511796252716) (lf 8523604047) (lf 8523604047)) (node (lf 3375377) (lf 1130533258372415502) (lf 3375377) (lf 3375377))) (node (node (lf 88859811084653856798556166) (lf 954862087988478004) (lf 1044926379994841126) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 7896017197248293535772) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 7379517383576880857140) (lf 6912794663) (lf 6912794663)) (node (lf 3440961) (lf 138005085290612) (lf 3440961) (lf 3440961))) (node (node (lf 130304007577765) (lf 1008918477656555596) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301381) (lf 7895990176750040891422) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040960177) (lf 9371864829330008408128) (lf 16040960177) (lf 16040960177)) (node (lf 3244397) (lf 747674506507681800) (lf 3244397) (lf 3244397)))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 747675606019325960) (lf 90119)) (node (lf 6936768500368374268044) (lf 1135019269370642508) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8117504253868195217548) (lf 7379508364282998194206) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906709681) (lf 1144019866924728384) (lf 15906709681) (lf 15906709681))) (node (node (lf 24740957921293) (lf 774704902311346204) (lf 7231862344203410636812) (lf 24740957921293)) (node (lf 134702859460773) (lf 92364211552272) (lf 134702859460773) (lf 134702859460773)) (node (lf 1761493) (lf 7379562412976084877352) (lf 1761493) (lf 1761493)) (node (lf 1024123) (lf 85221680726024) (lf 1024123) (lf 1024123))) (node (node (lf 1269907) (lf 878307491728326696) (lf 7674728318260832927758) (lf 1269907)) (node (lf 9224227824150015983770) (lf 123151745400848) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587351) (lf 7896125292435443646508) (lf 17114587351) (lf 17114587351)) (node (lf 3522833) (lf 16844783636) (lf 3522833) (lf 3522833))) (node (node (lf 127005338443943) (lf 1135006073083625524) (lf 107763951239224) (lf 127005338443943)) (node (lf 125908377215173) (lf 7379517370382741323804) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577847527) (lf 7379562419573154644020) (lf 16577847527) (lf 16577847527)) (node (lf 3178821) (lf 138001997414456) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 85766403489808) (lf 91263223513096) (lf 7158066364012550996100)) (node (lf 97318524477583) (lf 1008922875703066708) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644899552838074382) (lf 864777995108745246) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577880243) (lf 9371864833728054919240) (lf 16577880243) (lf 16577880243))) (node (node (lf 918828892453707908) (lf 89620667285532) (lf 1062946278478807052) (lf 918828892453707908)) (node (lf 93694038668630720082395158) (lf 810743593928343568) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827037) (lf 7896125290236420390952) (lf 1827037) (lf 1827037)) (node (lf 9335178535360133824700) (lf 127553751547912) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12819095695) (lf 810742501865848876) (lf 1044926379994693654) (lf 12819095695)) (node (lf 12685058221) (lf 6641539521041959993372) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 810743595673223214) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 138004279394326) (lf 3490079) (lf 3490079))) (node (node (lf 57728185999399) (lf 900825483422752832) (lf 1108015262517346412) (lf 57728185999399)) (node (lf 1035945575395639430) (lf 7896107269240841109532) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1049465172316979368) (lf 963869282075787316) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3457357) (lf 936856485035114564) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1006706695) (lf 100060054863888) (lf 135247849521160) (lf 1006706695)) (node (lf 106114751783081) (lf 1144037463741677664) (lf 106114751783081) (lf 106114751783081)) (node (lf 14027432137) (lf 954849988058923038) (lf 14027432137) (lf 14027432137)) (node (lf 1135041812513849524) (lf 1144026463994495052) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 95668115988618) (lf 878296495940796446) (lf 9076861010750892507148) (lf 95668115988618)) (node (lf 3825655861) (lf 1008905279020367888) (lf 3825655861) (lf 3825655861)) (node (lf 6510321749) (lf 7527055302971760164908) (lf 6510321749) (lf 6510321749)) (node (lf 1024097) (lf 138000521592844) (lf 1024097) (lf 1024097))) (node (node (lf 417827) (lf 1135001672419401772) (lf 891809494249029668) (lf 417827)) (node (lf 8523341855) (lf 9297915703657241051164) (lf 8523341855) (lf 8523341855)) (node (lf 7047258181) (lf 8265006131814288850990) (lf 7047258181) (lf 7047258181)) (node (lf 3506473) (lf 91269867438118) (lf 3506473) (lf 3506473))) (node (node (lf 1044931881915957412) (lf 1135012670153392192) (lf 8560181070686570725444) (lf 1044931881915957412)) (node (lf 128106595147973) (lf 9298122869240100470812) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726093) (lf 900819986267308086) (lf 15906726093) (lf 15906726093)) (node (lf 3359063) (lf 1107994368239648838) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9740205138888510980100) (lf 117653516083216) (lf 1108013059601661960) (lf 9740205138888510980100)) (node (lf 12282388627) (lf 756691601501437968) (lf 12282388627) (lf 12282388627)) (node (lf 14832804037) (lf 774711500119310376) (lf 14832804037) (lf 14832804037)) (node (lf 1144050111280365750) (lf 1135030259721961550) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 46732801187861) (lf 963857187447791646) (lf 9002758783581515202574) (lf 46732801187861)) (node (lf 94905178124558540946620442) (lf 1008911876090232848) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14832738461) (lf 8264961094718503436332) (lf 14832738461) (lf 14832738461)) (node (lf 3383707) (lf 1130494775464869902) (lf 3383707) (lf 3383707))) (node (node (lf 6641602578041397330052) (lf 1008913530592428078) (lf 9002947946860493013028) (lf 6641602578041397330052)) (node (lf 565315) (lf 7379481341585722294300) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 963865983540903982) (lf 16443547813) (lf 16443547813)) (node (lf 3522869) (lf 108863463579718) (lf 3522869) (lf 3522869))) (node (node (lf 59926403915789) (lf 1135017070347386952) (lf 8707908152260916215888) (lf 59926403915789)) (node (lf 59928551710789) (lf 7527046288075924013086) (lf 59928551710789) (lf 59928551710789)) (node (lf 13503584176538450182222) (lf 900825483825446976) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3514795) (lf 1130534364192292972) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1044913185854963720) (lf 1204357)) (node (lf 8707709974640019669132) (lf 116559171977294) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898083468) (lf 8264952079822667284510) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130857723297968) (lf 9371900858127027437632) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 81000833945388945089052676) (lf 878297595318222876) (lf 8781388846397831544844) (lf 81000833945388945089052676)) (node (lf 134152566751396) (lf 783720896249823248) (lf 134152566751396) (lf 134152566751396)) (node (lf 1843413) (lf 8265006128515753967656) (lf 1843413) (lf 1843413)) (node (lf 2089211) (lf 90170355646472) (lf 2089211) (lf 2089211))) (node (node (lf 10478164980977407000588) (lf 918841537642201128) (lf 9076861011850404134926) (lf 10478164980977407000588)) (node (lf 4362575901) (lf 1008922871206674448) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457348688) (lf 963864884029276204) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162391) (lf 127553751547924) (lf 3162391) (lf 3162391))) (node (node (lf 127005875364007) (lf 864791188510081078) (lf 129754184122424) (lf 127005875364007)) (node (lf 8412634141899923931268) (lf 8264961085922410414108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 7896071253637961613364) (lf 16577781927) (lf 16577781927)) (node (lf 3342661) (lf 138004279394360) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483101701) (lf 92369915805712) (lf 11811618824) (lf 2483101701)) (node (lf 96218744414351) (lf 1135023662652096579) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523155985) (lf 9298023791147809767454) (lf 44535523155985) (lf 44535523155985)) (node (lf 8389566517) (lf 1144024264971239496) (lf 8389566517) (lf 8389566517))) (node (node (lf 43432789811215) (lf 1008895937198424092) (lf 936825693676175372) (lf 43432789811215)) (node (lf 93696104730989123407757334) (lf 954858784151683088) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810587) (lf 963862685006020648) (lf 1810587) (lf 1810587)) (node (lf 140204310388959) (lf 130852286480392) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 15100797085) (lf 900814488306475052) (lf 108863462883350) (lf 15100797085)) (node (lf 16980091053) (lf 7526983236581629083676) (lf 16980091053) (lf 16980091053)) (node (lf 1990887) (lf 7527091332868290822190) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 138005084798998) (lf 3227941) (lf 3227941))) (node (node (lf 57727112224777) (lf 918841539252813888) (lf 1098986069003108408) (lf 57727112224777)) (node (lf 40136939708425) (lf 918820091125661724) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726059) (lf 9371909858729212428340) (lf 15906726059) (lf 15906726059)) (node (lf 3408207) (lf 1062957274601717828) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2617368583) (lf 107215269134352) (lf 1098986069003108360) (lf 2617368583)) (node (lf 11879686313) (lf 711654505045000208) (lf 11879686313) (lf 11879686313)) (node (lf 5839167571) (lf 1144001175227056158) (lf 5839167571) (lf 5839167571)) (node (lf 7986896983) (lf 9371900864724097204300) (lf 7986896983) (lf 7986896983))) (node (node (lf 44531361898509) (lf 810734798842003486) (lf 891790796242731022) (lf 44531361898509)) (node (lf 35737953542185) (lf 900819985864507408) (lf 35737953542185) (lf 35737953542185)) (node (lf 6241820749) (lf 9297942734051098345516) (lf 6241820749) (lf 6241820749)) (node (lf 3162371) (lf 1130511268005314572) (lf 3162371) (lf 3162371))) (node (node (lf 1466531) (lf 819750794189783086) (lf 1071953479344177188) (lf 1466531)) (node (lf 17114341567) (lf 7084324429206577840156) (lf 17114341567) (lf 17114341567)) (node (lf 7315693605) (lf 900815588220796974) (lf 7315693605) (lf 7315693605)) (node (lf 3440941) (lf 1130517866820010022) (lf 3440941) (lf 3440941))) (node (node (lf 1400875) (lf 1144019866924638272) (lf 8707800059272789360708) (lf 1400875)) (node (lf 14027399365) (lf 9372080982320913285148) (lf 14027399365) (lf 14027399365)) (node (lf 16980484325) (lf 918834384776822838) (lf 16980484325) (lf 16980484325)) (node (lf 3359067) (lf 1062963871671484496) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740205152083120300036) (lf 138549404860432) (lf 792711609138135052) (lf 9740205152083120300036)) (node (lf 31339638579237) (lf 819741997224149008) (lf 31339638579237) (lf 31339638579237)) (node (lf 47834326425623) (lf 783718699374067752) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372058511608756486326) (lf 9371909876321398472788) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 47830836371475) (lf 1134996726899245086) (lf 936845489046421518) (lf 47830836371475)) (node (lf 1548443) (lf 954873077803057168) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 7822284272944942678060) (lf 6510338135) (lf 6510338135)) (node (lf 3326217) (lf 85221681070094) (lf 3326217) (lf 3326217))) (node (node (lf 8412526040113556504708) (lf 819754099167117364) (lf 936845490657034278) (lf 8412526040113556504708)) (node (lf 1614019) (lf 7895990175650529263644) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 8265096203806836424750) (lf 7449944167) (lf 7449944167)) (node (lf 3359035) (lf 127555161251944) (lf 3359035) (lf 3359035))) (node (node (lf 11068532865973856059404) (lf 112161125417036) (lf 9076861061328427384936) (lf 11068532865973856059404)) (node (lf 59928820162573) (lf 9297933719155262193694) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718439) (lf 9298059838636526469184) (lf 17114718439) (lf 17114718439)) (node (lf 3309923) (lf 1108015261108060268) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 108856348950536) (lf 1204359)) (node (lf 61026049777679) (lf 123151745400899) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806735) (lf 7379517371482252951582) (lf 61028331806735) (lf 61028331806735)) (node (lf 129757943038128) (lf 9298167925027583557696) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 112710479093893) (lf 864780749122306076) (lf 7305658327697637818380) (lf 112710479093893)) (node (lf 31339772796967) (lf 900814488306286608) (lf 31339772796967) (lf 31339772796967)) (node (lf 778333) (lf 900812289685913640) (lf 778333) (lf 778333)) (node (lf 8389566573) (lf 16845766664) (lf 8389566573) (lf 8389566573))) (node (node (lf 12684861581) (lf 1008898681950502947) (lf 129754184122388) (lf 12684861581)) (node (lf 8389107765) (lf 1135024762163740688) (lf 8389107765) (lf 8389107765)) (node (lf 1843409) (lf 8265105209906579554348) (lf 1843409) (lf 1843409)) (node (lf 3440925) (lf 138004682096660) (lf 3440925) (lf 3440925))) (node (node (lf 8486285992611741450374) (lf 100060793167926) (lf 936856486444400708) (lf 8486285992611741450374)) (node (lf 47834058006599) (lf 864776895597117468) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731139051561) (lf 8265042163909842763828) (lf 57731139051561) (lf 57731139051561)) (node (lf 3260743) (lf 138004682096696) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483200005) (lf 107213926793232) (lf 127555160834056) (lf 2483200005)) (node (lf 8781505959783715651750) (lf 1135024764781297750) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750395977) (lf 8265042151815214858270) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104664576181) (lf 9371909869724328706120) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 81604190059559036492267526) (lf 1134992876326379548) (lf 1107962482066391052) (lf 81604190059559036492267526)) (node (lf 104465887019174) (lf 1144009971319816208) (lf 104465887019174) (lf 104465887019174)) (node (lf 1826971) (lf 8265105207707556298792) (lf 1826971) (lf 1826971)) (node (lf 1148555359906676926) (lf 698136016963354636) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1581213) (lf 94568939372588) (lf 1044943972181000214) (lf 1581213)) (node (lf 4362592303) (lf 9297870667660967264284) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 8264961095818015064110) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 96768030367780) (lf 3162407) (lf 3162407))) (node (node (lf 10920940888539839889416) (lf 954868679756505152) (lf 1107994367903711288) (lf 10920940888539839889416)) (node (lf 57729796874309) (lf 9298077833243826683932) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941613) (lf 7379562420672666271798) (lf 1941613) (lf 1941613)) (node (lf 3178833) (lf 1107993268728021060) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4765048839) (lf 109964249595920) (lf 1098987168514752520) (lf 4765048839)) (node (lf 1466419) (lf 864776894657298448) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 8265105202209998159902) (lf 1744981) (lf 1744981)) (node (lf 65428660084791) (lf 9298167931624653324364) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1225023080250851340) (lf 878307491057238046) (lf 7674584203072756809742) (lf 1225023080250851340)) (node (lf 516157) (lf 1008906378532012048) (lf 516157) (lf 516157)) (node (lf 6241755165) (lf 7527082324569524437036) (lf 6241755165) (lf 6241755165)) (node (lf 3260675) (lf 1044920335097200652) (lf 3260675) (lf 3260675))) (node (node (lf 88255274414891845003001860) (lf 900815587818102830) (lf 1044925280483213348) (lf 88255274414891845003001860)) (node (lf 12819226783) (lf 7822194192156302082076) (lf 12819226783) (lf 12819226783)) (node (lf 15906709733) (lf 9298059828740921819182) (lf 15906709733) (lf 15906709733)) (node (lf 3408175) (lf 1130533259983028262) (lf 3408175) (lf 3408175))) (node (node (lf 11745468587) (lf 918844288233209928) (lf 9076861041537218084932) (lf 11745468587)) (node (lf 1044949476249747652) (lf 7895963155152276619294) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16980484269) (lf 1008906378532208694) (lf 16980484269) (lf 16980484269)) (node (lf 3490139) (lf 1130538760359821392) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11476770955) (lf 139646432993296) (lf 8707502790911056789516) (lf 11476770955)) (node (lf 64325255864357) (lf 86866653331472) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104422856248672278) (lf 7527082322370501181480) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 974953) (lf 9298167937122211463254) (lf 974953) (lf 974953))) (node (node (lf 10256777044238822162438) (lf 1144021518340046878) (lf 1107982274886811662) (lf 10256777044238822162438)) (node (lf 1564827) (lf 112155421147152) (lf 1564827) (lf 1564827)) (node (lf 6376054863) (lf 9371810775139363586092) (lf 6376054863) (lf 6376054863)) (node (lf 3162383) (lf 1044920335231418382) (lf 3162383) (lf 3162383))) (node (node (lf 56628540153895) (lf 918833285130903604) (lf 1107982276497424422) (lf 56628540153895)) (node (lf 1613893) (lf 7084360458003596869660) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 9298167915131978907694) (lf 7449927719) (lf 7449927719)) (node (lf 3350935) (lf 130853696135278) (lf 3350935) (lf 3350935))) (node (node (lf 95119232770189) (lf 954875284275494988) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 7527055295275178770462) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1144045712696983726) (lf 7896125303430559924288) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3309929) (lf 1130538762775740532) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 891802890870751240) (lf 1335435)) (node (lf 11142328850567594852366) (lf 138551552344142) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100949364644900102929465414) (lf 9297978755151535980574) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577896691) (lf 7822338331533634011208) (lf 16577896691) (lf 16577896691))) (node (node (lf 918820095354028164) (lf 900827138327379996) (lf 882802293383659532) (lf 918820095354028164)) (node (lf 65424767508503) (lf 963864884028997648) (lf 65424767508503) (lf 65424767508503)) (node (lf 778323) (lf 9298059825442386935848) (lf 778323) (lf 778323)) (node (lf 1139548161054703836) (lf 138001863180296) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10551960965571011592206) (lf 1134999476013858856) (lf 96768163627030) (lf 10551960965571011592206)) (node (lf 12953559221) (lf 1144052852273938448) (lf 12953559221) (lf 12953559221)) (node (lf 843811) (lf 9371954890327439704108) (lf 843811) (lf 843811)) (node (lf 3359007) (lf 16845766678) (lf 3359007) (lf 3359007))) (node (node (lf 31338833174565) (lf 1008913531129298998) (lf 1062958375522631750) (lf 31338833174565)) (node (lf 1035945575462789314) (lf 9298023790048298139676) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257833) (lf 7896125296833490157620) (lf 15638257833) (lf 15638257833)) (node (lf 3490121) (lf 135247849521179) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13221601413) (lf 98966985670672) (lf 114354578456584) (lf 13221601413)) (node (lf 8781505959233624260750) (lf 1135030259721961539) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396644407632502292552) (lf 7822338308443889827870) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 139104664330421) (lf 954875276826361932) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 96217938911367) (lf 1144021518205829148) (lf 8707800028486463782924) (lf 96217938911367)) (node (lf 135252682399910) (lf 918833285130780688) (lf 135252682399910) (lf 135252682399910)) (node (lf 2056395) (lf 9372080988917983051816) (lf 2056395) (lf 2056395)) (node (lf 8523849793) (lf 1130493675819008012) (lf 8523849793) (lf 8523849793))) (node (node (lf 123158188507292) (lf 1008900885470511148) (lf 7674593222366639472676) (lf 123158188507292)) (node (lf 4228309023) (lf 7084306414808068325404) (lf 4228309023) (lf 4228309023)) (node (lf 8929278100447367282850) (lf 7527136368864564609070) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309863) (lf 1062939682415673380) (lf 3309863) (lf 3309863))) (node (node (lf 128104984289447) (lf 1008911876090232867) (lf 1062977062656868408) (lf 128104984289447)) (node (lf 12101532530700077023300) (lf 1134992876326469660) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 13429788191944845590604) (lf 8265006136212335362102) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3391829) (lf 1130531063107223622) (lf 3391829) (lf 3391829)))) (node (node (node (lf 108862792384647) (lf 10939383824) (lf 1098992666072973320) (lf 108862792384647)) (node (lf 7717969971) (lf 963856087935844368) (lf 7717969971) (lf 7717969971)) (node (lf 12544200348022960848916) (lf 9371954882630858309662) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140204310323415) (lf 1008922871206674510) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1543675923) (lf 86866653634590) (lf 792724803412082702) (lf 1543675923)) (node (lf 516147) (lf 918839882200645648) (lf 516147) (lf 516147)) (node (lf 14832804045) (lf 7084369473998944649260) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 1130537656284774412) (lf 3449251) (lf 3449251))) (node (node (lf 99517145063557) (lf 107214061289518) (lf 7674737337554715590692) (lf 99517145063557)) (node (lf 1441187619047702584) (lf 9371720694350722990108) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443613413) (lf 8265060175009817395246) (lf 16443613413) (lf 16443613413)) (node (lf 3522863) (lf 11812429880) (lf 3522863) (lf 3522863))) (node (node (lf 15772016811) (lf 963880284506996808) (lf 9076734941847163109446) (lf 15772016811)) (node (lf 13758980235) (lf 6420241643651337650206) (lf 13758980235) (lf 13758980235)) (node (lf 9298226494919463764140) (lf 9371909859828724056118) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3408225) (lf 1130534363923857512) (lf 3408225) (lf 3408225)))) (node (node (node (lf 15944059559947) (lf 878288799225069596) (lf 76969572220940) (lf 15944059559947)) (node (lf 93091568025198314593337380) (lf 1134993975837704208) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16577650887) (lf 7527091329569755938856) (lf 16577650887) (lf 16577650887)) (node (lf 958521) (lf 129752774959212) (lf 958521) (lf 958521))) (node (node (lf 253979) (lf 878297596123529256) (lf 1044913185855307790) (lf 253979)) (node (lf 2056371) (lf 1135019264605519888) (lf 2056371) (lf 2056371)) (node (lf 6375989279) (lf 9298059827641410191404) (lf 6375989279) (lf 6375989279)) (node (lf 3408145) (lf 1130534357884059662) (lf 3408145) (lf 3408145))) (node (node (lf 88859811120682653817520134) (lf 1008905279020367907) (lf 1062940778772758566) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 8264952078723155656732) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 819754093462863924) (lf 16040927463) (lf 16040927463)) (node (lf 3473729) (lf 135251742646390) (lf 3473729) (lf 3473729))) (node (node (lf 103915728511117) (lf 1008918473160097859) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323589) (lf 8264925058224903012382) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040927441) (lf 954868679756595264) (lf 16040927441) (lf 16040927441)) (node (lf 3211631) (lf 96766418583560) (lf 3211631) (lf 3211631)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 96766552817672) (lf 77978150488493595035746308)) (node (lf 8707709976289488486564) (lf 1144026466477916236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707800064226900869260) (lf 7527082316872943042590) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906513073) (lf 7896161332227578953792) (lf 15906513073) (lf 15906513073))) (node (node (lf 42333143965709) (lf 878296495806578716) (lf 7305649320498383061004) (lf 42333143965709)) (node (lf 103366241173668) (lf 1008898681950502928) (lf 103366241173668) (lf 103366241173668)) (node (lf 1843415) (lf 7527136365566029725736) (lf 1843415) (lf 1843415)) (node (lf 1040507) (lf 137998238859272) (lf 1040507) (lf 1040507))) (node (node (lf 1269899) (lf 900812295390167080) (lf 9002947934765865107470) (lf 1269899)) (node (lf 1548349) (lf 138546787237904) (lf 1548349) (lf 1548349)) (node (lf 14967038111) (lf 8265060173910305767468) (lf 14967038111) (lf 14967038111)) (node (lf 3178773) (lf 138001863180308) (lf 3178773) (lf 3178773))) (node (node (lf 100616656707719) (lf 1144013272338382900) (lf 108863462883384) (lf 100616656707719)) (node (lf 125908377247941) (lf 7527091322972686172188) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911047) (lf 7527136372163099492404) (lf 16040911047) (lf 16040911047)) (node (lf 3195205) (lf 114359611818040) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 107212852920336) (lf 891803990382395400) (lf 1089541)) (node (lf 131403519221927) (lf 1008922871206674499) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712209) (lf 7822284265248361283614) (lf 1712209) (lf 1712209)) (node (lf 9224480056519836713138) (lf 963880277192065096) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1171471) (lf 85767142006812) (lf 1098975075497836556) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 819750793317302288) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810643) (lf 8265060171711282511912) (lf 1810643) (lf 1810643)) (node (lf 2089087) (lf 138004279394312) (lf 2089087) (lf 2089087))) (node (node (lf 999903581552459918) (lf 864785697394393132) (lf 1098969576328445974) (lf 999903581552459918)) (node (lf 12685058205) (lf 6715326497336932417564) (lf 12685058205) (lf 12685058205)) (node (lf 1876163) (lf 8264952088618760306734) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 129752774836246) (lf 3522847) (lf 3522847))) (node (node (lf 57727112241161) (lf 900827140743299136) (lf 891820483057057848) (lf 57727112241161)) (node (lf 1646665) (lf 8265042150715703230492) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 1008905279020580916) (lf 7449976939) (lf 7449976939)) (node (lf 3490125) (lf 1130517868833275972) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1543577607) (lf 107214597963792) (lf 891820483057057800) (lf 1543577607)) (node (lf 11879702697) (lf 1144052854756982908) (lf 11879702697) (lf 11879702697)) (node (lf 15101206733) (lf 963857187447881758) (lf 15101206733) (lf 15101206733)) (node (lf 1103514964915290292) (lf 7896161338824648720460) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 95668115988614) (lf 783715955963707422) (lf 96766552866830) (lf 95668115988614)) (node (lf 35737953558569) (lf 1135006070465789968) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510321741) (lf 7822203208151649861676) (lf 6510321741) (lf 6510321741)) (node (lf 1024065) (lf 85221546852364) (lf 1024065) (lf 1024065))) (node (node (lf 1351843) (lf 1144008874291871788) (lf 936845490522816548) (lf 1351843)) (node (lf 12953575607) (lf 6420241642551826022428) (lf 12953575607) (lf 12953575607)) (node (lf 7047258149) (lf 9298023799943902789678) (lf 7047258149) (lf 7047258149)) (node (lf 3326251) (lf 137999849816102) (lf 3326251) (lf 3326251))) (node (node (lf 127554691580068) (lf 1135012667535679552) (lf 9002902928456405270596) (lf 127554691580068)) (node (lf 14027399367) (lf 9371909845535072895004) (lf 14027399367) (lf 14027399367)) (node (lf 15906726061) (lf 7822320307239519846454) (lf 15906726061) (lf 15906726061)) (node (lf 3408215) (lf 1130538759688732742) (lf 3408215) (lf 3408215)))) (node (node (node (lf 79791760605864921497911300) (lf 123156241842192) (lf 1108015258624950280) (lf 79791760605864921497911300)) (node (lf 16308953267) (lf 774706000279355408) (lf 16308953267) (lf 16308953267)) (node (lf 16443416773) (lf 8264916056523206393896) (lf 16443416773) (lf 16443416773)) (node (lf 1144050111280234678) (lf 1144037459110920270) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10182836931262867980292) (lf 1008895937332641822) (lf 96766553161742) (lf 10182836931262867980292)) (node (lf 1564861) (lf 1135012667535654928) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 9297978762848117375020) (lf 16980353181) (lf 16980353181)) (node (lf 3178761) (lf 96766552924174) (lf 3178761) (lf 3178761))) (node (node (lf 8412526040113757855906) (lf 1135002774548742190) (lf 9076734923155465437220) (lf 8412526040113757855906)) (node (lf 581699) (lf 7527055294175667142684) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 1008901980485697582) (lf 15369543845) (lf 15369543845)) (node (lf 3359031) (lf 138001998282822) (lf 3359031) (lf 3359031))) (node (node (lf 11068316684945203691532) (lf 1144024264971190339) (lf 9003056057440805912656) (lf 11068316684945203691532)) (node (lf 59928820162629) (lf 774706002561171486) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503516619794991923246) (lf 7822320312737077985344) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3539297) (lf 1099008061853302892) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1062927584632881160) (lf 1335429)) (node (lf 8707709976289488437388) (lf 116553870327875) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 61028331806795) (lf 9297969747952281223198) (lf 61028331806795) (lf 61028331806795)) (node (lf 1071986469257216176) (lf 8265105220901695832128) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 81000834017446539126980612) (lf 810737553593761820) (lf 9076536751577721241612) (lf 81000834017446539126980612)) (node (lf 1098981675319574692) (lf 810742494416699408) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1745097) (lf 9298023796645367906344) (lf 1745097) (lf 1745097)) (node (lf 2056435) (lf 91269867290632) (lf 2056435) (lf 2056435))) (node (node (lf 10478164998020038606868) (lf 107213658636328) (lf 96768029392916) (lf 10478164998020038606868)) (node (lf 8389140541) (lf 1135023662652096528) (lf 8389140541) (lf 8389140541)) (node (lf 1843423) (lf 1008900880974069804) (lf 1843423) (lf 1843423)) (node (lf 3277079) (lf 138004279394324) (lf 3277079) (lf 3277079))) (node (node (lf 127005875298439) (lf 878307492667850806) (lf 134152230699064) (lf 127005875298439)) (node (lf 8412670170696942895236) (lf 9297978754052024352796) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 8265006135112823734324) (lf 15503777959) (lf 15503777959)) (node (lf 3162439) (lf 129752774836280) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630585349) (lf 107213658325008) (lf 107763951239176) (lf 4630585349)) (node (lf 131403384971431) (lf 1144030862041055299) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750412361) (lf 9371810767442782191646) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852433461) (lf 8265096218100487585864) (lf 7852433461) (lf 7852433461))) (node (node (lf 43433863553039) (lf 1008892084880957468) (lf 1044912086343680012) (lf 43433863553039)) (node (lf 93696104730988573316399126) (lf 963865983540641808) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827027) (lf 1008898681950814248) (lf 1827027) (lf 1827027)) (node (lf 1148555360443678942) (lf 138004682096648) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1581215) (lf 900827139401121836) (lf 135251742343190) (lf 1581215)) (node (lf 16980091037) (lf 711654508266242076) (lf 16980091037) (lf 16980091037)) (node (lf 1892547) (lf 819750794927980590) (lf 1892547) (lf 1892547)) (node (lf 3260709) (lf 138005219033110) (lf 3260709) (lf 3260709))) (node (node (lf 57728185999369) (lf 105564055650368) (lf 936857579513495608) (lf 57728185999369)) (node (lf 57729796874311) (lf 7822338307344378200092) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943819) (lf 9298167918430513791028) (lf 16040943819) (lf 16040943819)) (node (lf 3440975) (lf 1130533261996294212) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4764852231) (lf 109955994902544) (lf 1107993268392067080) (lf 4764852231)) (node (lf 12953460909) (lf 774704900767711248) (lf 12953460909) (lf 12953460909)) (node (lf 14430150867) (lf 7896161313535881281566) (lf 14430150867) (lf 14430150867)) (node (lf 8523800663) (lf 8265105227498765598796) (lf 8523800663) (lf 8523800663))) (node (node (lf 44531361898505) (lf 819744752982736926) (lf 6125057700878335901710) (lf 44531361898505)) (node (lf 4362543157) (lf 918834384642424848) (lf 4362543157) (lf 4362543157)) (node (lf 8389369941) (lf 9371729710346070769708) (lf 8389369941) (lf 8389369941)) (node (lf 3187075) (lf 1130512367516958732) (lf 3187075) (lf 3187075))) (node (node (lf 1351717) (lf 864786796906020910) (lf 1098975077108449316) (lf 1351717)) (node (lf 12819292335) (lf 7379472334386467536924) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 7822320302841473335342) (lf 7852564549) (lf 7852564549)) (node (lf 3457325) (lf 1044926383417786406) (lf 3457325) (lf 3457325))) (node (node (lf 3154485291) (lf 1144021520621748288) (lf 9002947964452679057476) (lf 3154485291)) (node (lf 128107132035269) (lf 6420223629252828135454) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676941) (lf 7896125297933001785398) (lf 15906676941) (lf 15906676941)) (node (lf 3391835) (lf 1130533262801600592) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1006739467) (lf 138546787147792) (lf 639588116658765836) (lf 1006739467)) (node (lf 31339638579221) (lf 864777994168942608) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426780905495) (lf 8264925063722461151272) (lf 65426780905495) (lf 65426780905495)) (node (lf 974965) (lf 9298167936022699835476) (lf 974965) (lf 974965))) (node (node (lf 47832447049751) (lf 1134993975838007326) (lf 1044931880103510030) (lf 47832447049751)) (node (lf 2056381) (lf 1008916274136809488) (lf 2056381) (lf 2056381)) (node (lf 6510338127) (lf 7896071249239915102252) (lf 6510338127) (lf 6510338127)) (node (lf 3358987) (lf 78073580421134) (lf 3358987) (lf 3358987))) (node (node (lf 1368103) (lf 864790095440904244) (lf 1044931881714122790) (lf 1368103)) (node (lf 1630403) (lf 8264925057125391384604) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 9371900848231422787630) (lf 7047274567) (lf 7047274567)) (node (lf 3391803) (lf 138004279984232) (lf 3391803) (lf 3391803))) (node (node (lf 11068532865973856010252) (lf 112155421147203) (lf 9076870070726705397868) (lf 11068532865973856010252)) (node (lf 59928551661581) (lf 9371720695450234617886) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911023) (lf 9371846814931498893376) (lf 16040911023) (lf 16040911023)) (node (lf 3342691) (lf 1108015258960576620) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 747687700647411720) (lf 1335431)) (node (lf 11142112669538808283150) (lf 123158389325902) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 61028197556295) (lf 819741998834958366) (lf 61028197556295) (lf 61028197556295)) (node (lf 1990771) (lf 9371954901322555981888) (lf 1990771) (lf 1990771))) (node (node (lf 112711552835717) (lf 864776894858919964) (lf 7674593209172499939340) (lf 112711552835717)) (node (lf 31339772796951) (lf 918828887084204048) (lf 31339772796951) (lf 31339772796951)) (node (lf 761939) (lf 7822320299542938452008) (lf 761939) (lf 761939)) (node (lf 114852565098911132447113276) (lf 10402332680) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 990895282651873420) (lf 1008898686447255592) (lf 1108015258624950292) (lf 990895282651873420)) (node (lf 4094009373) (lf 1144031961552699408) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 9298122878036193493036) (lf 843877) (lf 843877)) (node (lf 3473693) (lf 138005084798996) (lf 3473693) (lf 3473693))) (node (node (lf 8486322021408760414342) (lf 963877534855512118) (lf 1044942877501489220) (lf 8486322021408760414342)) (node (lf 98530627489893313900199942) (lf 7822284264148849655836) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047028777) (lf 9298059832039456702516) (lf 7047028777) (lf 7047028777)) (node (lf 3293511) (lf 134148203675675) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630683653) (lf 95668450738192) (lf 134152230699016) (lf 4630683653)) (node (lf 8781442908838841073806) (lf 1135024762163740739) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535388905489) (lf 9298059819944828796958) (lf 44535388905489) (lf 44535388905489)) (node (lf 134706483601589) (lf 9298167929425630068808) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 81605370651179753903570950) (lf 1135014318951071772) (lf 9076680866765797359628) (lf 81605370651179753903570950)) (node (lf 1107989974220161190) (lf 819754091852234768) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1728715) (lf 9298122875837170237480) (lf 1728715) (lf 1728715)) (node (lf 9408965512754617893054) (lf 639588121155059724) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1843357) (lf 107213927071788) (lf 1108015258624950294) (lf 1843357)) (node (lf 4362592287) (lf 9371657643955939688476) (lf 4362592287) (lf 4362592287)) (node (lf 1925283) (lf 9297978763947629002798) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 90170355810340) (lf 3211559) (lf 3211559))) (node (node (lf 10920940896786378424328) (lf 954870336271843392) (lf 1044949469739221048) (lf 10920940896786378424328)) (node (lf 44535120437257) (lf 9371864809538799108124) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792478797) (lf 7527136373262611120182) (lf 68726792478797) (lf 68726792478797)) (node (lf 3211601) (lf 1130538759554515012) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11208351879) (lf 112161125400592) (lf 1107994367903711240) (lf 11208351879)) (node (lf 3691421747) (lf 900805692213133328) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 9298122870339612098590) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826975031351) (lf 9371954907919625748556) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1225023080250851336) (lf 918821190502998046) (lf 8560027918612425900046) (lf 1225023080250851336)) (node (lf 499763) (lf 1135007169977434128) (lf 499763) (lf 499763)) (node (lf 8389369885) (lf 8264952087519248678956) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 1130531059214909452) (lf 3293443) (lf 3293443))) (node (node (lf 99517413531813) (lf 918829992434565166) (lf 1098968476816965668) (lf 99517413531813)) (node (lf 17114325167) (lf 7895981168451274506268) (lf 17114325167) (lf 17114325167)) (node (lf 16443580645) (lf 9371846805035894243374) (lf 16443580645) (lf 16443580645)) (node (lf 3440943) (lf 1130534359494672422) (lf 3440943) (lf 3440943))) (node (node (lf 11611234443) (lf 109962102161480) (lf 8560226107782356140102) (lf 11611234443)) (node (lf 1663051) (lf 8264898036627138740254) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 1135007169977630774) (lf 15906480301) (lf 15906480301)) (node (lf 3539291) (lf 1062977065811017832) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11476787339) (lf 139651063988240) (lf 9002650696090946486284) (lf 11476787339)) (node (lf 64325255864341) (lf 954849988058529808) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038389123694614) (lf 7822230227550390878248) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974905) (lf 9371954913417183887446) (lf 974905) (lf 974905))) (node (node (lf 10256777044239291965446) (lf 774711505823563816) (lf 882783596854050830) (lf 10256777044239291965446)) (node (lf 2056383) (lf 954875276826345488) (lf 2056383) (lf 2056383)) (node (lf 8523604055) (lf 7527172396562072010796) (lf 8523604055) (lf 8523604055)) (node (lf 3211535) (lf 1130531059349127182) (lf 3211535) (lf 3211535))) (node (node (lf 30239724199943) (lf 98966985883700) (lf 882796790993584166) (lf 30239724199943)) (node (lf 46734412161093) (lf 7527082315773431414812) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798663) (lf 9371954891426951331886) (lf 7986798663) (lf 7986798663)) (node (lf 3375425) (lf 138004682637422) (lf 3375425) (lf 3375425))) (node (node (lf 103915728511141) (lf 963882476215304259) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939107644646129676) (lf 783713201815928862) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040960233) (lf 8265060184905422045248) (lf 16040960233) (lf 16040960233)) (node (lf 3342697) (lf 639588113840177160) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1597579) (lf 3473791) (lf 936838887815544840) (lf 1597579)) (node (lf 11142328850567594819598) (lf 139648916504654) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100948774286038799349235726) (lf 9371765731446508404766) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16443662547) (lf 7896125307828606435400) (lf 16443662547) (lf 16443662547))) (node (node (lf 918828891447050372) (lf 918823944650850332) (lf 891809492638416908) (lf 918828891447050372)) (node (lf 30239992635415) (lf 1008900880973791248) (lf 30239992635415) (lf 30239992635415)) (node (lf 1007711) (lf 9371846801737359360040) (lf 1007711) (lf 1007711)) (node (lf 1139548161054703804) (lf 138001997414408) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10551960982613777399830) (lf 1144006675268616232) (lf 91263223513110) (lf 10551960982613777399830)) (node (lf 12953559213) (lf 6198817663272125448220) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 9372080991117006307372) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408159) (lf 16844783638) (lf 3408159) (lf 3408159))) (node (node (lf 22542605918217) (lf 1135007172595253302) (lf 1098987172541661254) (lf 22542605918217)) (node (lf 963880284776317062) (lf 9371810766343270563868) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241481) (lf 8265060178308352278580) (lf 15638241481) (lf 15638241481)) (node (lf 3375437) (lf 135248185573432) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221798021) (lf 98960543219728) (lf 127550328602632) (lf 13221798021)) (node (lf 97318524526761) (lf 1135030264486920288) (lf 97318524526761) (lf 97318524526761)) (node (lf 12396576851988690042896) (lf 8265060166213724373022) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 134705544077493) (lf 963882476215320652) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 783713206178758790) (lf 756694358199435294) (lf 9076734909961325903884) (lf 783713206178758790)) (node (lf 1107989974220161190) (lf 98961281417232) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1663131) (lf 6641611587432091074604) (lf 1663131) (lf 1663131)) (node (lf 1040481) (lf 1130494775330652172) (lf 1040481) (lf 1040481))) (node (node (lf 303139) (lf 1008900880973979692) (lf 8560036937906308562980) (lf 303139)) (node (lf 8523341879) (lf 7527028272577902870556) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 864786791201767470) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 1130534359360454692) (lf 3326247) (lf 3326247))) (node (node (lf 128104984289445) (lf 1008911880586788928) (lf 1099005860212703288) (lf 128104984289445)) (node (lf 12101532530700077023240) (lf 8265096193911231774748) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 13429788191944845590572) (lf 9298023804341949300790) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3424597) (lf 1062958374113345606) (lf 3424597) (lf 3424597)))) (node (node (node (lf 22541129293831) (lf 5235040272) (lf 1107999865461932040) (lf 22541129293831)) (node (lf 12282405043) (lf 1008892084880637968) (lf 12282405043) (lf 12282405043)) (node (lf 12544308438262509879316) (lf 9372080983420424912926) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140204310323383) (lf 1008923970718318670) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 29139004465171) (lf 107212987547678) (lf 747675607227482126) (lf 29139004465171)) (node (lf 516139) (lf 105558351282192) (lf 516139) (lf 516139)) (node (lf 16980353237) (lf 7379517379178834346028) (lf 16980353237) (lf 16980353237)) (node (lf 3482023) (lf 738675560569667598) (lf 3482023) (lf 3482023))) (node (node (lf 125906229469349) (lf 954870335063883822) (lf 8560226089090658467876) (lf 125906229469349)) (node (lf 12953575601) (lf 6641611578635998052380) (lf 12953575601) (lf 12953575601)) (node (lf 15906676933) (lf 9298077843139431333934) (lf 15906676933) (lf 15906676933)) (node (lf 3391797) (lf 16845766712) (lf 3391797) (lf 3391797))) (node (node (lf 8633859947400709554314) (lf 1008916278633300040) (lf 9003056051943247773766) (lf 8633859947400709554314)) (node (lf 1053954476615417994) (lf 6641602572536254922782) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1957999) (lf 9298167919530025418806) (lf 1957999) (lf 1957999)) (node (lf 3440993) (lf 1130537662458789992) (lf 3440993) (lf 3440993)))) (node (node (node (lf 24740957888523) (lf 756694358065217564) (lf 6125057699778824273932) (lf 24740957888523)) (node (lf 93091568025198314593337364) (lf 1144001175226662928) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951430) (lf 7896026211044618059816) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7852597305) (lf 138005084799003) (lf 7852597305) (lf 7852597305))) (node (node (lf 221195) (lf 810740302842593320) (lf 1071934784022183950) (lf 221195)) (node (lf 1400987) (lf 1144026463994478608) (lf 1400987) (lf 1400987)) (node (lf 8523603999) (lf 9371846803936382615596) (lf 8523603999) (lf 8523603999)) (node (lf 3440913) (lf 137999849668628) (lf 3440913) (lf 3440913))) (node (node (lf 88859811120685952352403462) (lf 1008905283517022260) (lf 1098969576328593446) (lf 88859811120685952352403462)) (node (lf 97926681115943859833552900) (lf 9297969746852769595420) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 8264961099116549947444) (lf 16577798375) (lf 16577798375)) (node (lf 3506497) (lf 138005219508342) (lf 3506497) (lf 3506497))) (node (node (lf 130304007577741) (lf 1008918479804039244) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 9297942726354516951070) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040927409) (lf 963875879145553984) (lf 16040927409) (lf 16040927409)) (node (lf 3285391) (lf 76969572139016) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p34248 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4036531986ca00bc1be53178dda1dd43cc9302a603457c98093158c0a451a980d15f26164c02989c7130e3d4c3e0ee8304a52b0f141d04787a52a1e1a985c58106de0f2c1d05301a2c245748af804b25e6019c37587d90e7a4c041499309227a4c2c025915f25e6019c37587d90e7a4c041499309227a160c0a49291261e06548a39311a5f608948b1841b21a94c3e983915ea61305042bd817ca603012c97980670dda1dd43cc836722364b8c8b39309260244f2986c67d22c94c2e2b9916325f6451a984c5830292065c983c1bd228d4c168b39303a5c6446a980d301228d4bf60a0829902fa4bf439a53018afe15ec0a083670dd21bb4375880f0eea1f642ff87eb0f321cf48b192ff0b4e185c28f52ff86ce05042bd817d07360a4c2358668a5fb2034373806aa5f7089c93a52f9801200642b18467071d4bde3c7880d25eb1b9c03452f3805644420f9c1fd03e60c12978c7d90e794bbe29985f4a5db4a2c3f852eb84ee03a2926c05b24994ba630e85630a791e56971879501e948161b69204a5cf011c07a800300d14b9615192d68f2b4b3c3ca52e38aee11bc1cd52e18fea4b7e03482bd8fb21baa15dc2bb05e20af296ec5570b4900d609f8034a5b719041318644a5af050496b47398e721be640486f8a5b34a6403452d78ae201440be52d586de0e72969c14101ba0a640be92d181ea1cec967c7ff0e1d0a4602c83a0851b0a44174828ca46b016c91a52cd88fa0e72965d2cb0d921b0c65e52cb99721af465d52c9895612941a986b2a58f051c01d81648c9302b40578bce8c8b192429286448d6b0bbc17386b4902f205c3a7c8050e9d4b16316862f1c154b0e0e7821ca583159c0b652bf80e6026a95ec61d0c8542f604490bca5770d3c15a52b98a7600923fbc7750fed054e09f803103ca054a95bc073017d4ad6039809e8cd7187432346678cce14b433552b38186075c039820c8ed7202c3b552b1840e083c0eb809ca55f01cc04e52ad820e040404e445188a2189a955c07301814aa60a581d700494a460259290a54f0a6c0be52a5802e14f2951c57b25430d9c1cc529f86ce01541cd529d84be0c1294dc1490b1214f294cc7e90dcd2b0694c8ac70c562b0294cc62d0c5e2c3a94bc0670e571cac94ac80f0dd14a4e94587b4a5230d9c1cc8067251f1e3c40686e6a4e7005493947bf90161efa946c53d0d1e188c260437b86ca0dea945c80d0f1d4a2625684bf08094a1e09f81528c3f1a3c30f528586ca15141da837a8c3f187c260403584e6151c01a8154a50718f4350528187b2131c1f945078a0e049a052c50906b21ad2050c0a10016029293fc43901a949f626e8381080949ee34685050cc21aca93cc0fd068202cc090525b8c7218cc29e46a38d1a0d3428086b30b0a0c8c26d86a30b56449289ac50122631a341a686b4a25b11d4894c6dd0e41449e27186a2a24b1a2c35086a30c3a157429e512384921832369c0070da61b4288fc3570d6d43362ac8388a1931aa464f43a58a8e054a063c0470092012c0228043018e43348969121044a49d489a8681226108a61a986b0818f0344023804900860dbc06391230b1e0e942449260824b161c93c40c78092496c0238043008a432411480c7024a447a114c04924b6011c02290c9223a08a488fc049008e010c3999125223e49ec33f8679224e44a423e858b24c549ee021836f057a162c23e83a4a4b7010c92d5279878e498293bc47d074549d60a48583037a0652116c077045a02fa939c01b018149c61338304a4df1374204526d84ee459235bc68d0d6d49ae1b68147007e0092934c44f09810a1614182850609144e28983fb0895499e2b3803f07194996407872aa4c71874334473387921b6e2c0926084471b6c399422184460884182439f86de0e7a930c36f074149361b7924ca4bf48ac774415982b2009292ec4f309fa343a92dc36f0b1e0f1c1d052598d8a347a923c34906c51c76923871ca4af107c92ac6df0e45494e1a4923ea4a31414927c68d0d69066634681990b12163435b524d8b1e0e82925c1490331492618f824b06c51eae3d59247903a1f6a922c1d504711b963d586e50fb61432921c36f074949060a4858f033148fe18f83628de72024379470b8e1603a291ec81d0f5548ee3ff870a8ff720243fd47658c3a1902371c6e30ec948e634586a2a46f203c3c352358b1e065a919c7db0f8b20743e247b18e261f7236fc6df0f611d2e409874a8dbb1b743e44245848a0d8a918c4e3081548be3b0880b0e291ac634686b0a45b1e1c40787f2a457040c08380c0902b1d844058814a453075411a52278b0a1992912c2f90479488e0a5814d060948860ea820aa43f0bac11a521d8d160cb42ed86a4a4371b7c38080d4a4331de4389c8130e251c0e3bf80d50dc31b84381521782ae0c94102475f90261d7a90ac37106e61302428c85510a20092909c44d08bd484618c84d723f1483e2268474a41b097c905c1d5064a0c12904c0fb09ae043a903c257055148162b1838ea4071ca43f4c80d0e6903160628013018d1e0637187808ebb1b8c3ae46cf8d9e1fa428f481f903e1d6640287588ea720743a9481190262042900c77723ff207438e47258fca1c9240dc81d103547f61928206a3f71b8438c51f981f6021408891f781aa47d638988130df947ce2d982ff0981) (ReplayFast.packedGroup 6 0x1f4602a9294874b04fc1d247cf8d164a0a351c6a322691e0e2159280821f03ec087411b81fa046a090c0fd02411a5e342869682ab04fc0aa411181f60442089c0fb0225042e07d810a821b03ec086437986ca0de21bfc36506fd048e07e8122823f03f408f411d81fa04720bfc14102fd05e60a0817887370d9c1cd417b828205ea355c6870d550e5e1b383968e4f1e0c393471b8f061c6a382c7830e091e9e3f287e28f3b1f943d347758fca1e720e9c77503a51b663ba86d88ddb1dd437646d78fb21b5a3cbc7d90f2d1e9640287a48e8720143a14701900a1c0230dc80b0c351e6e405879a8ec3202c3b0474190161d023a3c8130e8d1b5640986d48f43204c3d0476f903a1dba038c81d00e11d9e40e87668f7320243dc46f1901e1bc2366c80d0d99186e403861a8a3f1fbc28f47cd8fda147a251c7d709451dce3e884a28ee31f4c251476f8f9a128a3a3c7cf09450b963b982e48ddf1dc417246d58ede0b920e9c74703a501c63778070800f1b5400346cd8d9a001a36bc6d7000d1b6636c80068e17013c385515380aa4c22148c36f0521451e0a392c088a31a3c22841538a9a054a89ec05525451ad628086b48a0f040c28351278d16449a88dc4fd24f100d60d58034a19b0db4866422d80ae08b2313c68f0c4d077e0a581de8d5f1a3435746b38d1a1aca0cac1490329064e0a4819287bf0dc41ef41178202045a0b6c14702d905ae0a3816a82cf051c0b34169828e05a20c8c14903210e2e1b6838a87230db41c845b38d2216ca350c68b0d411a7e345869e8d3b1a2c34e43a386de0e8a134c14d04d1114e1b9845282cb051c0b241278206049a352c68b0d490e361b6838c87130db41c4511180ae4c5a86ac35324f5029634680a4a113016c920501f86da499a400c4e324391ffe1ff838c8fef0be417982b6841f0094297819484130824175820e8fab128c17287f70fa91ff62c392608a93157c2a447f9869e483238cc71905ca1fde3f287728e7f1dd439f470f834a1c3a23ac5850b5614f21cec4a3073a11d23f5d2ed0b311f262c592cc8f7b204c3de476d805e01a239bc11902791cd690c835c86fb0d941be417d828205f2387c1410ae22002384c32906091bd606580668007000c3409152874300ac034439d8f92202c3e8438f8dda1fdc2cc40f7a532018a07ac51f0ffa203c3f5405f80a24b4a001d15322be000c2ab916500be19cc8b3405f80be457c1c7858106de0e9c9664003a2a6407c1c786f522360e8489e829900b243540d180490282457c2c0836f00be0e9c2d281c10bfe18148b191610aea08542d3817d0e7e1cd439d8775101a1ffc40186e70e1e179c1ce846b01ee03d4056800300c51bd61c7805f074e1b6c8af43a1a2be0e3c2c0836f00be0e9c02d83a08da3203c3fc4519901a1bd2237c04b01ba0a8c23792d126110e3e80f915d0eda44f488d915f00be0eb48ad855906da454c0d192f30af601540a08367074e4a5439b8735101e203436887090dce1464031838f007a444484492d301ba11ac237800722ce01f42bf930724da039a3b6d15f0b06017c1d39147037a16942ac915b075a407a375c81d0eda0b9228cc45508ce44448b280dd25d5017e8af805f0dd6016c80f8043227a454c88d91470a3215d42ff91628a33068c14c81410a3205f2375c05f0dd6457a3cac61d0cc51be620d86f90e1715cc20d92a08dd7407c8ae911b0dd6454c02192f307a21224247915b25f64bcc8a983670086160c88880dd0e16459c237829d0f291c2e888915326164c1c3c591650ffe09dc22c870aa617444498391650a9e11641be53078aae187432386410cd2097c96cc329050d1bae88d901f22ba1bac8a9804325e64b6497dd13d034601a494c9294a5b3454c2c192dd26191bae0cd911b203e454c02192f300d21bac3ec873d252a4c1c89e529585324c2202fc05f203d48d60a492348e1b0db41c746f981721be43c94399901a1c3202fd15f00be0e62400c29902f915261b6803d2529146697992d880db169c2e0405f8a9220042a4805f0336160c8a3806d079615e496e91670cde4592036d2fb22c6160c0a4819b032a08448ae9315262214642b9806d22c115262a4930b22b94c5e1129274a60714bc2988024a5e30d9c15192e326121e3e97887968a9315248b3804b26061e3c40686e725e64c160258068a6070d9c981530186de155401e83c5252b10041c65277808e01a22a4d2770a9244f4979804922a64b649848299223515262a49277a2ba15e61b7857f079649da2a4c1490afe012c98381950a924bcc034454980961bb43ba8799228e146697d931122c615cc9504399a2be15e428c88010a32066c29f85830b4a454c8a3860507960e648b042b38c420c12158c2b105660c1228cd31522c2152c8ad836d0a32160494a45198a32457402585490afe459c979931700cd15268b0854b22b615248b2853f0a32145c025836d25e60f442338067071e4334376800f007a1dd43cc839b08d6124c26c840907b64ba49824579a2be4c0498a8578832f05240cb531d8dd2019298dc581078a15642d252a78f0e01922bcd30b0af1200689e81a322a501b62d3806c8af345848a98399a2ba012c1b3819b034644f48a381490b06065497d93110422458c2d38573073201b63cb87d91002179a035c141009215e4953400180d6)) (q (ReplayFast.packedGroup 6 0x14fc2b1916908aa47c40169117226e09e406e80f38e5e055206dd06725fa03dc8f680db22d2151c0f891ef0ada0034833838f00d1036e0f8800d20ce036c886804500d2036c88687eb2349036e01d814703e2105c8f1836f01ee47b4006906700e6016401280db2556046497b80690dce1fa41cc8feb08d603cc89b52f7a5fa419a7f5c05920ce030c92182110b1e3faa3f5d067008a00ec07b91ed23de1b9c3f487eb23063fbe10a840c87830f049924feb881a460a3f5c0f723da07e40dc81690aca470433f91f083e307c48334417a0ce07c420b91d51fd61fac8f54feba0ce012c8f780f723da15b4006841125ee4a823f5c3cd0a2a0ffc22544198ada10443f54417a3de03dc8f6856d001a151420b92370fe6166220bc0f723da1514833804b00f647bc2b6800d1fd63fbc03486e725164a841cd84170832104499140f781ee469299cc51508954cde2a9837b250e0f840f092b4a66b15641e79324a66300a40315325807a1f8a991c37d06f6133422683f50f4a1dc297ec047226d4ba60dd92fc8f1f1b9c03141f18056445a07bc00d23de419c992878f218a00a40f881bd2382460c2ba932325d24434065821501ee05ea974c3a72662478c02c880708d64ba488b5331a662419a991d1ef264607c2993c55306f50f262c083c88df315d401480cb0df107c6006878f264e1824862906723d603440f8916900524c9488b9335076247048f182730b02018c96e86e923e249942a88154a66b00343c793270c1247ac862906701a22a02994c6ed00d14c9e0f89169264e0e9c833878f218a00a4992800d23de034403386e9246e47cc99491d4a3e7154c8f941f183e24cda993c3d323d507c60f891d520ce1e3c862800d084e4c9a0f8c1f10f1e431400691ef20ce18248f580d115024ca61e291e324eb15cc0fbc02901a2104494841f1a65207c40fb855b028e419c1d3927523aa0db401f901f02d61c34233828b04c64cbc29e858126714cc61d89336a65f0f6c2d95275a4ea419a995c25f05714ca62ad8169007e47543c790c5001a419c30491eb264f101c0688a82a64b419c024804523064444886472f8e5e03a23c7c609001a47bc83391eb0f1e06fc0de91692382460c0168575264a0e9c1db91d5007a1564386911708aa44dc06e8273262203a491d873aa64b47bc3c79323837a460c2ba9067009206fc8b4802d23820034993478fa3d6419c3c7918322224434067932320ce444488680450b0600348f7932523aa00bc03386e725161c2c8f183cb15014c962ac83d10b494c8e83383b70762475498d91e28f1f47bc2ba9067009247040069323264a1e3c8f183c523aa00bc993c0690dce1fa498891368f1f47bc00684110f1e44da407c211101d4c960b791c1226e0aec14c8c7aa647419c1d8933523c54c863638c9c8e6715d402480cf0df30854033929902f500368f7906726424c8c8f6800d0df2431401d9324801b0024006800b20ce4694399932aa4eb0edc99b4733a0ce49ac99246f9a34a4c8c8f680270012419c37c932887930f2414846f9a0ce444493a910d0422011403780cb0df2478c03286e70a321cca991d32f20cd4c868f79067264243149939331264645a40cd90671fe23fb48e081a3234a460c97e805b267318248f183b123d54cde30491eaa6474c8c8335335a0ce4c6c995c60923aa0edc8f55327a0ce00a499391e32656443402280cb00ca1ba437386f10a324cc483380cb00de011499a9169033e460c8d2805b24ea0844399c0b9082a1ccc8f55335a0ce00a40cd855b02d2078404783e1266647541f491eb0c124692999c3c507194cae8339333265647b2999c0590336419c0d39183234a0894996c58f03294c9e8339327221a4cb4998d1ed265f06bc8e0532da0ce4cae8d291112653460c0d191c0a64f00a4065931ea51f4a3c9505321a0ce4c84992d169264706a48e0531f808a4c7a990d1c10336419c0d791a523da07e497f531f8e164a3e94780648fd71fac95053178d0247b298ac03704e60552988c051053205f2986c56502d54c2e12f834f05714c262909260a60f0c9491052ff8ab605a297ec5830ab64bee0cb819502d61fe40b452f38ace05aa978c56702d14bae0fc8168a5d3017c89b472fa4761cba541c3e915054b8e1d383c322ba4752206c571034e05ea203c40709521032969c2310b12492a405c23110154b468b1881c81e3037407852958e3604422d6c5ad25294b361a383628f6f00cc1f487b6a2cf1d3c37747b7887e1edc3da92372516459a960c25f050d1146133845083bb077429e52a38b624a5603a81dea4c715fc931528387ce4a12940d285243a10fa93dc35306091c3e028870e81db03b4369481d8066207293cc36305d20ad2936c54f06f91e3e14c878ea4cf15fc3ca5241896e101290ec7b90f11483639384a2a3f3142409351f387d20dea8b3c37b0a2e4a828b2c6cd0f09458e916915ca2c345742a280370fe648dc1be515ba2b644f28afc56f254145762a28598a2b74a4c220478fa27a1e3c8a9481d87d24a12407c80f2279204e313853c8e7302e439c817a901f1e6439f817a901b089c405c589032920262c783a2900f16041d1480581621b4a3ffc05525fd1fbe0d192fc8fdb0c5c8fc4199829206623f2c69123e51f8e1b687fe8fb30db497447d780aa4bc23e9c36725c5) (ReplayFast.packedGroup 6 0x3a4c17682fb02ba039c1dc83ad1eda3d942c093a10515039e1358f011d26009c1bd878b0f1a48ec376939f010a039c06e8f1aa73f0194631c0471e35201e25684bf06ea102c7608f7107de152c1e7802705da0bfc10593a71d264e7c7ae880719aa057463181af03463db47a08583274233dc1bd878d0dda0f2c1e98f651ed2012c0688064a7430e9c96e48079e0204045a893a101ca33dc68183b9075a12147b688071ec94e7e7808375095a12ec7bc8469273d4e9e1ba8041079d1b6e36d8f64a74b48ac77c53a3808e018a9d0c10116a203942478d02a73f116468146178c2e1b3a9cdce9b007e3a3249ac47d05710f3e9d1893505da0bfc10584bf020a0bd4256810702063dc47608f751e6a0f3c0f2840b06da00940a482351e824e6c10a80c91dd124d617682ff041612fc08284ad020e040c7b88ec127463cd40f283cf0812102c1b68025029214c44618f412742066c9cf81531eca1ca42bd80550fd205ec10880c9126a02cc77453a182923d0447b81a10bfa3db21e7cf3503ca041408393a107da0fbc7b48f6106da00940a485291e820e341e78e93038a067c47b53a39d823dc417682ff041612fc0828101095a041c0a3926b004a102c7b083ef1266228c042885aa7430414083893112660092765d3a107da0f9c76553a19da20fbc7d2539fa4c20f140e2539d810e20d29cdc105020e248c49080248f9f137c19487ce8307060c0c29242a733022c0885397830207229cac5c50b9e14f2886c42b098e022c088910d27151dee3b5877aa7271a449c8c5af09814e3e0a5814904654e361b6837108054e2e263933aa71317342e1853ca70f18d431d853ca70b13b42788e12a70714b42908646a703174c205537f8996472a3f3c0d50e0b1c143f3537d8ac61c340f7c095022d07ae0f782d903d5472e18b8085022141668e59059075a475a9bdc3a9076e40ea9bcc181046d4dde19786a0a67f139c99f534386164d0a11dc183038108de11d82f3046d4dd6226876ea6e717c49b753718cc20ae23fbc1810fee08d29b7c357249d4db62f1821ca6d71e943915369a31e43148a053678d7e1b1471d53658aca05a29b1c58d03254d861919238a6bf015c0c8535d8a0a44c29adc56102d14d6610e875d08414d5e0e78416a6ab4d4410e53538ac2059a9a8c7250eb54d3e0b88216902b205413e43f581120fd29a6c2e304f94d2e0c08234a693095c162827ca68f1d448fd8112a68b15942b086a4a687073c0f653418b76134c34b533f865e48e299ec2dd04f94cee1ec83f48f9b062c95d46d78dae1f32992c65b0cbe4c8e2e885c70a794b8619692e0a62f055c143531184be0a2a97ec6df08414bde25884088dc709fc37187c2a41f13e40778653241d048e19e84f901de194c09182a925c71dac39052e189b6478a969c589032549fe2f88357046a015c11c526d833e45ba8f8c71b0f8547be2b0816aa3db05c415351eb80ae00928f1c5d52471475692a8420a383161433151a58b164b528c1c2f9040d45a61798206a26f1efc22d5121a21a0fca88bc311099a022c3d9c0e502251d763ae87b2a21b1e9438b50c58aca059a833c1810465409e36f841ea02b156c0b3501382ce0594290800903293fc604480ab024249fc7f7c7010e4501467f7805100aa014c80940519fde409c02890149fdf011c024804b2241202e2bd817a8e13191c320825f0e11103602b92d2874b151c01686e90dce49943f483a502aa103418881cf10153fae39882bd00030004034480b8ae20124206817d04ae0cec377c21d0eb21bba402c3590a121aca3f5c5010d651cbe02c87fc8deb1224921453f88b249b2142c00b00ee0a140b5451d8ace0f34992451380ae202a20bc6eb0e9207b21ccc03b02d103c637383990fd21ba40a093110532037428d8179100a03c2006d1c1234a00342ff931687f7159c20b4397801205aa0fbc1bb02d507c6004816881ef1f1c23840ed8ace00fc1c840b7a5420e5c05b851d01d9036e29985230c8d003607b81f101b6431400690670fea0af40009067001a036c86281f107f503de8f7800d03e203dc8f681f722d2151c23dc56d0b3111e601480450de907de23d82bd0fea07c406d90c523de03dc8f6856d001a419c8ae859908f2475429f854323d600fc8f881f708ce478c971870c88f707c406d90c5001a419c23d8001818e000223dc1f120ce036c8628029001a01a223cc1f123de03dc8f6856d001a16648ae853f0a8647548f883cd08ce105e01f870c87f700a497043c1805215b4068838f00cd07c607b91ed226e07c48b4854708f107c68339137008e036c86283a701ee47b41dd91eb0766478c1dc91d503e200a40068ff11fda407c1fc83fb0782018c1cf86e70fd2105a23cc0db218a0e9c07b91ed20ce0eec8f583b323c60ee48ea81f100520034023806320ce03dc8f683b923aa0ecc8f183bb23d60e9c06d90c5005200347f88fed0dd21b9c93287e902aa105c23c847b07820fe493085210a560e3400583de88f70fec23283890ac6445c13c91f0882f03dc8f691ef20ce016c02c841688f3419c07b91ed0766478c1d3839e882f460c7f7910c878311ec23c84c083e3419c7f88fed0196443402c8515073e144c225847b08f20fe426040db81ee47b4006906701b60e9c1dd83b3077247ac8f191d5007a0ffc1e0901f0716))) (q (q (ReplayFast.packedGroup 6 0x414083814900b6009228cd2390c8912ee07084bb1e790f062138fad074a3be40708f3d000a3b641c681e11d52033c1db8045078212ee0d48f8e8783154c01c9297250d0e961d283c0878b27b494343c181c23cf49158ea900ae3d4c0cf8f7102060f0411580c487833efc2bd80551d520ec40818fe30822203c06243a5800a3b642138f71071a041c0818059048602fa1c6c4bf020212b408380a1013600f420140e1800a3b6401d80b78202041c7b881f901350236145816a800b01ec0468ef9016e00140708f52816f02dc7548427097e12b403d8409074e0edc80f8fac800b3aa439c80b71d5203440468ef9084e12fc256807b08120414083838d1fae0e94002926b037e2a0c7d643a5809205bc02c87ee871b3aa406880290092019c3749237016e109c25f84ad00f6102440e8fad203e03e624780ec816f3aa401480d1011a39f407c8f3d016e3f5c1dd81ad0a8e0e347a9804907820e94033438d811a3be403d80e1820e040c02b8005044a02fa05cc225275102de79e80b71f5a038417f807b05da083405c40e18ab20db47548427097e12b403d8409096a0bec25d83a707624ccc1c690cd1f7e1f94004800f0b0215e4233881281733aa40688427097e12b403d840902020f4463440b79d5200a4068808d1df20edc8f98f710f1a44443768f530092067c033408d9d52033421384bf095a01ec20482ff05da040428d808d01ce082c02d93b31f7d023628d8029008a03340378427097e12b403d84091f1e02dc7f184150a3202e437886f7194206bc7eb83c51f5a0d941f483b713d602340708f10878b407c1d383c5263e3efa650c427097e12b403d8409020a041c65083e91f5a407c93583a700b649d47df46f780f60bfc1768101041a3cf40d48ca11682022c6324519837206f479e92031fad02de7c7851b00520334037807b266601940cd81b9037a11e479e8fd70dd2499401a8f1080cb089c02292b91f7e3c9c1b3841300ca1ba4373928b0a3202da05cc7910dee011420a80b904224ae47df83b10e15146e7a9851b0e73068c7c7451b9ea60114066806f00f61ce47f1933308f24a6428d5333884e12fc256840907620eec1db8fbf1fae3eb42ac9333001217fc002451b80de01147a98f27028200a423c86e9276e05f428d86d301ba3c429dbc2991f1d1ce610a8575082a1ce20bcc3a700c902d60a085190fd205ec0bc80b50a3603ac36653b58922121c96a53b388262a629d8c4ff02414ebe7a981a71fad4eb690e837aa75715040d38598a753041c081805701914e9e64686c119754e8e9d08ae50d822c6a9d0c6bf0d962ba29cfc23501894cb625a931d85ea493a8add15b1c094c0e7b484111ec9456e3658f691eca3d04208915aa573016c99652898ef20d72901c3bb0a8e06b41e04af58e9e1df254cca5b1532022c57a4ef39de6480c06580cd1d41480e74080cf1da13bce7428eb501a23bca7f5c1011f4b040c09e4a898d8a2a227bcc3b124e91fbe7a98f271f7e3e3c7e6857b07621fba6accd591d813a6e5fd80af188d356674980d10e523da2634caeb14ae022c54a4379a63a038691b86d301c20de2546ce570d8237da3c5c3cd0f1527b6901817a92af255c1dc83bb1f49255e75083b51d35201e0458a8c8f17119c1c4472d8a661772394c2ed02020bd4081851506c604f2000c02900011bce025839a8db716ac94d428f9ec23da42af828e81cf039c2a64617835e3d722a6cf6d0d023d721bac105020e14e495c428f87fa0e32073cec1000a041408380e7051e00941b6836f1ec23d942a68f6907523a4c06883748a9b180c002428f800a180c17682ff028e08140a480e7000a155476084bf096a0bd42568f69051e3d8420283e90bee3dd411a924f12ae281c2f189ec851f051c79a82ed02020bec1e88f010e1a119c7bc828f04f2223c49280851079054e08281072605039e74980e71ec23b0400286031ed203441db815307963d941bac04b06e911be10a8d5886eb0dd41e7c5f71ee90dd620887b682a73a4c0738f61000a180c7b483b71d820fa4068928915d504fe3548e24824b0e9c1e583d31eca49d47b440e7800a0bb417d803f07a23d7414380e708ce19142e990cc81cf19f47bc4005879e039c7b0803f1e6a3a4c002808f83523d72002c2ed05fe082c1e78f711d82039c7b0803f1e6a0794749802702a61cb439886f3057a04fc7b681251ed20fb406883bb011e001403341259eda3cd40a98731057a3a4c1e6812508de3d941d9837488df0a4436d41259eda3cd40a987290fd2079474984b505ea15ac23783b31eca04942c7858b1e8207147be86b7009205f43288c6888df3cd41ba8e92827f00fc79a8f711d82054c39882bd1e023a4c013800f002215343c5813f1eca160c2bf8f411efa11bc78d454d87a23b047b88f3503ca3c0417682ff041612fc25682fb08123da486683ed08ce3de4147827919a904fe2ac8f351ee2054c39882bd0e52153409f878b1eca17f41b38f71097e12d425684bb0fca3dd429e85a70ae6185a3c5c3c90db73c6c77480cb27450dd67f5815281cf3b047b883cf05da0bfc10584bf095a0dd42a583ef0816201c0f28f351e023a4c1ba8027020212b425d80e70db60dec3c686ed0f16059c2b28f7908d211645d78085273d1e2e74980270336000236dc3a707720eb436d8f6c81cf) (ReplayFast.packedGroup 6 0xedc3018f68804f00240738f0100763cd401e8f61004e01147ae8c6305f705ec96f873084f30a1c323417b8aa64c520bcc14700760092079c103019e4aac77440eb819e497a05cc61d0a7902360808107011902de0f080a2811b009c046408f80ae48aa046c02f005a3d8479a84010406028a037c0670dce4a2c78d87d31ef901962a2837a80bb15d40bd82151dd10116002804500ba3a4c30b8f6c80bb17dc7ba819b00ca013474980e7011a016c7b2805d011e015c774841b00dd023e2bf8555074e1692037c573033601940268e931d8200a407380431ab24a3a02ecf7d0336019402680e705fe0bd4081806f0b02160c2be939f00b902367a081a31eb901be032819b009a039c2aa8d5905da12d417a82fb057201bc2fb85a50c06493c7ba83a707960d8c354930322b501be17f82f500ae064c2fb8238809b00ec02640659d26023c79a4045808a0012031d38705150116302806301720112031c08d1d4a3a3c0d28e96808b181c031819b006200fc01d8027001207ec0a7880d0c0a019403780451f0e06bc7e4406f9f2606bc7ed404580de1054022406f9dea06bc77640459de612fc25684050202011405b8ed51f523c3403783e906ca0edc4f58379175902de77984bf095a101408081af15323b1a032cef3004e3a849cd8e851d023ab41f484151d4a255c940406380c63a5c03286051d49018e0318605016d018e3028062816b03ac7468e8f033a3a5a046c08d016903ae07581a903463cc2075cf45033e3cda05bcf8b035a3cda031c1af00c502d67c581a71e8902360d781a31e9d01960d581af1d19018e75281a91e7501362b0820302d100c60fd935a800b3aa40328fbf009601347d680631e7a00e401883a7000a3f341e98fd7035a01a40318f3d006200147e683d31fae06b40268fad0aa600e41d382ed095a1ba491b926506fa055422a826b0c5e14647f34065800a3f341e3803080c700c40028fcd00ca018c7888ea9004e01347d68031074e00147e682ed095a012c1e98fd70a8a02dc29f837d1fce11542b280b50dce4a2c79387d31fda187404640b5806202d40318ea90096009c0bc40b7806202d40318ea90096009c1d392a6816b018c754800900763b6406593a480c700c40028fcd00c60f4c7eb408da4721902031cea9006200147e6806300cb0f1c7df40638dee15bc0268fad0a8a00c41d3806300ca0e3c23c40658ade3be4025804d1f5a00bc01883a725ea012c08187e92456031402b821102f63d4a031c0b71db101360028fcd079a00c60028fcd006200240328fad01d601347a980631df201647df8ea91e4e0ecc7eb93350ab24be476c870d1e223f9c046802908aa037479e819f0aa209e4079406380c63c9a046c559266a0bb417d808d05fe0bb417d81bf04160a2c8a3406380ca3eb40188009000a3f340318ea9005a00a479e8ed90ace1f8a031c0651f5a00147e68063074a0f1476c4063800a3f340328fad074a3b6403783ff033601347a9803100863aa47b880630dce02d410a86f080c700c4021806287ff3aa40328fad000a3f341ff80cb074a3b621ffc04d000a3f347b883ff0c124eba1ffc04d00623d4c0328fad008600147e683a51db201bc1ff80b50f1d0ffe0818a6501662a12026c0eb006200147e6805b1f7e3aa41d9804c81d700c41ff805b1f7e0d9c79380571df23aa439480651f5a010c0028fcd02060e9476c8029019611e40378a71109e2a0437481870da603ac56643ff9d523d4c1ff84ba8e533aa40028fcd009a1bde0d78f8e80cb019425dc0050e523f32032cea91f1e00147e68065035e18247eb4065806212ec7a9805b1f7e015c77c802f000a3f34032804300d21b9c945870b0de318047f144bb80ca0ffe0b780051f9a040c08082f505f6145409e8f8f056a3c9c0d1829904a231ea032c0051f9a3aa41dc804d9fae18247b8403180ca3f5c0188fad0976013476c80651fae00c47d683ff24563be4037854500660d9425684bf08160bfc17681011d52032c6348a57109e08340b08f111576039406f837d008a45921ffd22b00623eb40328fd71df20ffc25dc3b91d510ffe0268ed9020a041c42883c581963aa201ac889010a2482018c04d1db2041c082926b1e7a00c40328fd71d523c449158ef9019601140d68f8f00c61cac01a43c18ac61e2a026c0651fae00147e6810102060e947d6854507823efc3fe8fe3009a009c01d8ea91e7a0ee40d683c506f60f8405080f10a2a093c09e43c58ada00147e683a522c63eb2026c0651fae00147e683c11f7e1ff47f1856d06de0e947d68545020a040408381530136146c012829103c23d4c0a38ef91e7a013410a803903420f121e0c0651fae00147e683a51f5a151408081071ee20f041ff83e10976026c0f081f91e7a00e4993878d04464a1c0d68ea889770f040028fcd074a3eb42a2802700760dec7548f3d0f1a012c0d6932887ff001499c8fcc874b00f41d243c187663aa21d2c3ff255903c617f82ed0202041c04e80a10076081a070c3ad254102c6233864680cb3dc400286091f9900167c783c106da001476c803d00ca146c7a98ea909760e9477c8045019e038479e802d1e4e3c44078806280cb3e3c7548fbf07620e9477c84131ee2033c0708f3d005a040c0d492910ade15cc2bd8fd71fc63d4c0de822717a631b405880648a37)) (q (ReplayFast.packedGroup 6 0x17fc402917b252219ec30e917ea5d74d0c96fc74f0e2d4b468ff921ea577029c15552b795322e328f9c2d323e54a9e8f682e3042d4a965c6838f1ba14a665b7838f1ab94a5e0b092aea5231224334528f8cd23d942835287a56e002495a52818b7602248525275864a07d41434f719ee237546e88c63885a03521c2c385027a13a6192835304be1a34080861b060a0a1c0b181f5022e1384320865b05710e1612f84bb06a60ae432f82ab00ae065432d85090252040c40480c32486006c00f8079014a057e2d1868d0bd24a6c631815f0bf618041c283d508a60e0c27484c0a4d71904145525f81860aaa922c7530e21487e60d8dd509fa306c7c38120a407129408b51f984860754914858d097e27ae2d189eaa3e70b2464051eb8b4645961239396a2c70c9c30d8117050e02549b2515b8702101a8a3c25f0be20d5c346824303aa482c7b0927f24553b6626985bb1db144b69559216a21b0cd419b8bfc83330664833c05705553fc620681269fdb05c4163916a83bb0be417582ff03b902ee05d80249fcf098c3134fe3864a32862728ca09fb7040409e4fd7864a482c91182630a793f3688d834126a91e760e7831909a616ec0448a810ea21e747d64fc9842e0a7c08d4fbf9f521c427d6ced51c013ea68ff81209f27139408b4f8f80f6045a2f2c65f0bc91dfe052813c8dc31b843bf44bf846a3db411c438d895a12fc1c684089f170d5c346865f0cb6077691181dd06093e1e6ea80ad18353df619b833318353dd601d92fe9ee337540578d349ed30cd47b44f6d80ae065a7b4c3331a693d96014853d003e030a7b0c35724893d7613183049ea702ac090456981de046a1c2c3850c7e15a27a7cbbf071e39227a2c5250a4219a27a0c4e1022d3cf66378caf22362f5a79dc3052446076429e4f359e6a359c0568bfc9e6f329c1c78b429e6b02ac0578c488c9319246574f3187b202bc21684f508413c9e900835c9e3700f41c846238c4614f210cc2e304313c4603b81de9e1b02b427e81209e0314241ac86b69df336bc77ac6c71b1d179632d853c81eb03d42f24ed981123b56216933a950316ec5404ec781120352760c1d9265d3ab62f885a3048e183a754c4f902413a963bb835c9d43177c0524e97849a055c749c479050d3a3e73d8e8d8d8e385a742c03b25d53a06057821c9cfb03bc27c811e9943026408b4c69871e395a631c15f03952a6626b91ca9507091c428860c950302240f64a718f3a1d42532c21d14af1d4c3bb49ed864e045a4f5c24d02ae072a4abc3250486058c490c1d5040d21462f585ef0a790a160838284909f0d047f847b787521eda28dc3490a3502de1d780b6902715c49d5480f862e4432405c3b525a11bde2b186f68c2f090c30b40e180960382404c35326e11ffe215938a8d13138c9c0461b864e0a2a07fc6890c3501c607f807083a7050c0e94739862e1ce21ffc31b07fd1ff601c932680ab0154405453f806e14fa3f7c319268107de2ad81f68fa7014c3e941798ac205e23f2c03f25e11f8e27393768f93016c404478f807e451a23ac34d226211d4359478ba69a079a39cc4d527311cc626a873527311cae194863d05151ca60c092ba8e1714041a986b28df30c2c1ae46f7871213949be46f189a2472a1c7c4d5071d1b4e30b853d0d1e098c9054617830a17bc91445778be202922a8d12d023d15360908fef01ad146e124921f06c514661a7906689770d4415a447985f20ba40ab8206883308d411c807323d50a26192918305110ffe26b8110879f175c10543cd884e03521d2c3a50a190f162ed9126874b130c08b438f810e04421bcc6c51bd90dd61ab85f10d610ab627e86b30d5e0cc42ef91d502410aae1ac91f8851f0a5410b41798076080c0b64153855a0b7415541258afe1692079d0d121ba067c80340eb820a041c0bc40b780aa1062047c36f0f91023601c8553250d01be2eb809c804f009c749405d80ae4aaa014c0192549009e2a68005079e0014014806f051e3da4013805d1eca02dc02580450202041c2b9930324ea4a449508ec1019e1e442a4809b1dd248dc9328f6104064cdc79a402980520234760406f851e3da4002802700ba3d9405b854d008a0f447b0802f011e15fc0378152811f15341e88f6105fe0bd4081808f01d63ba402b939f0bee0012075c02f051e3da4002802700ba3d9405b854d008a033c20992910ae60f3a047c54d01d604941e88f61005e0a3c002802700ba3d9405b804b008a0dd407980670dce1fa494587ff1e82023c774870b079d03ce0798f6881d715341e88f61005e0a3c7b48005004e01747b280b7008a3df42bb806f06f23dd498180eb25210de600285f70a9901be7be806f019e3ba402b8f410fae3c6a037c04b00dd04962a68005008a3b0409283ce851f0014301854c816f0e9c1d683b1051d01761c780b700b20dbc013851b1e8201242a68045000a17dc7ba805d0e7a0af41bc8d5926623b021bcd30106f23d821c7c0b700b23ba41b780270a363d04024854d008a00141c78ec10df20f3a1c7c0b706de009c28d80591e8201242a68005008a023403486e70fd201741e740b786de009c28d8f41009215340228005020a040408380e7004a023498081471ec23cd42a9837900d21ba491b9265264e4a1c1f080b6804f1534002800901ce00f47b0802706f3) (q (ReplayFast.packedGroup 6 0x19a42bf8f7d054e1d5c0568f871cba397c22680ef0aa11d5e090872323fe1c043bb80d5084e184c12391f30df2341c2168d0e854f3df460d8beb187e314462482c90df213343bc87a11da906ce73d8ddf1ee244b205bcf6902be0c9c36381b309ce045c09487570f9e1f8c9b2933f0c6a18ec2e180b7054e378205bc5b500f602dc1648f691a6a33949a192d10e9102de7408287028e00ec02680ed256a027c00f853d0bda3cd42ce819b21ee439c87f90fd0a8a181c0dc867521f6437c88180b70b1643e257acaf526853a061788283018a3cd487382530bf61814358924f0a0a19a42c681c6854f35dc68e8c5d05920a9a3abc1b30e87175499f41b39ed239ec6ef8d75059204a462d81b31a360a9e18581cf0df24e7c3bb41b39ed2377c6ba812918b602ac1938e811bbe0b246ba8f69050e053c0ab935b19721d0c1ae82d905ae085c3ab87410ed606cc33a82a68e870b243bb877d1fe21d0c33a81b29d030c9c6508e551aea04a462d80ab059209541788e8102461ddc73a8e6506ba141427e842d07b20b6492785df26b14e7e8ff80ab093f3f2424f81209d0347fc6ba81291d02316a9cdc0ad0fd94e6638f922aa72f4c4c1c75381a42a44929bed3131e1905760ae82868be70d5c2f982350b1a3c0285cc3331ecb1cd41c74c6999ca1bc46ec419986b214240cc415f8d8e075c634825f02be4df49478e7b179634741949365010a028409e810309761ca41108cbb05a6426a740d11b1cc9075e346868b1cf5057e634825f03ae057c34583290e564d947408bcb1aee34741869381010a073c38b874f02ee079a740c13d14af0d4c08180a5060a0aac2f48f1082bf075c3638c691cf604f412f88091cea2f2468d80851aea0cd451f8a3b020612ec052880514ae1424155858d1cca17a432d868100ae144c7b280c32486168400d807300f2057c85c83951c6d075e634825f064a075c34585d50d3e3a4c31a863b1d01075e19286c718d2097c0eb8e7aa717060425d537d9f4a1fe2740c13d020612ec1a88305057216340ec8029032931a63638e8118d2377c5c68de106520c342f880a526ca3df49529313243d31a674086c7066631a4896832926ca4a3c5e58d1d1cae0b24398c30d0e614a3e2bb813ca25b0ccc73d8d1b0aee0b2437c8c5b1cca1ddc8ff8f0c98d30ccc1928f71179631a4164937c9ee3090c0ea85770be24cdc93f912d1ec13a063638e811bbe2e341949365061a4a946e88717010e1c047b84e8185923a02749c329049a055c2ea8e929d033da4363928f27161de43898e811cf62f2c19487cf26ca4e02740c13d14af4e2c05285df14ae0ca43e793651d014e2e1ae86f9061a2d62740c7770ef21d4c389938116de2eec7408b58a7030c347a7838f0de2341a9b2c5d3224d295e68d936514ae1be2947cf690d8e0c949478bcb18d24df61868734a51f1b1c09e868d064a3da40818359014a201491185df0bd217b4325937d0baa1a7c31a863b251d4df61928bc91aea399418680af06ba1ddc3bc87531fe21c4c10e8cb9071e073412681571caa4dde2eb8206a6e30c341c753659aea346c7328e81839e3a02634ce7b17961754893830d18d14d6e65c81711ae94d568ff934d866e3c328a3cc6719f62fac6878061015a451a9a0c77723fe3c34733533b83ce053c14652f1a5e22f0a99cc4310fd94cde12181d506ae17c41ba84bf0b1a48a2999c2c713314cc61f791a8a5ef129497b53298d2207641824fc981fa47fc3a98fc90dd54c9e79a93b09ea713fc7a9531f9a3a2a645e55315966602ac5b7530382ae0702980c12125f310c490dd21b0e453e4e03d8f92a5eb48ac88d8e5ea5e32a6468a52b797d62a6459952a799962a645b75291a56e3392901c431072a107a8a3c4310a99447e22586109fe31d9c3a98171058e4a9a77cc15703853ab60308597036d084e1718213054d3a3e1a081208daf02bc7004105820a098490540bd842e0b8c15740bb817a02ea1c2c16105190976873935f22d5060e36389c31df23a3c1c2818304ba17c48f58577027a178612f8101064e186c14385651f1605a488f803b2405097612f88091c1e0d4c6788d45039e097461580ab068213e409087230eb2103e10b816f056909766a281cf04be12ec094816f05562e6c0538a990e221d4c750821a83071b1c1c28ef91d1e36f46788e0104ba35142bb8c2b015a13f419e81210e3e1c4c3d08a991db22e6c6fb832709ca045c20784450b46091c75681c908020f542448182881f1394646916305960954948425d863227044de86850f3a073c19d8df700e22e6c193812909ca30ac08b80fd223601ec12dc71f0e961b540f3825502ef053c1434071815e0cec0e783190d0a03ec26b80850fda2a6438887170ea61bac380874f042e087412d825d01a607b40f3857502ee178420785b9005a01c436b43859df23a3c7f89147070948ae05583411d51419e25d90670329075e09e83530d1a040c25d83050556075c8fcc05701853fc63638ef91d1e38046de89eb191a1a341658ff1185602b497883570be2090c0ea91f91ec249fc88f922b0a0a482c707825502454bc66de8c2b067a380405684fd02421c8c3ac8c8d059635140b8821705c64a4609184891c1d3fc628483591fe217c48fc911e9fe30d642848dbd13d632341658d4502e202942f68ff122d6) (ReplayFast.packedGroup 6 0x1c9c8788a5721d1046e054833d036231bc65d8f5309fe1c94410891712360c942ea936506c61a7c9b082f30c6a18ec25486510d56177c08d41b1852606c40b7819326be160c9e641b181fe02a20c7c36305e20a2a086c087021903fe09a8293064a1754893923906c61a7c25482f30c6a18ec103820b028e058404e92af003e03fc165811b244e440a08dc6110c1a16cc29e859b089503fe0b8900c815317bc0c780a9069243fc1ab93a481eb0c6c1c740a9831e0bc4192931721fe063c054834d191a0d6409e90ff031e02a41a685ef0d4e09ac0c18deb1a8a0d4c6de817127560d6461580ab138226f419882f1064a3f8c30d8df7050e18a421b814f0a9a035c24e84fd0df61bfc8ff87530e82046c10f8217036206d414e82970ada07442ca80ff01e90a7e19282f1262d02a687f80a92771074e18d92088153063c1788325262e063c1a380a902de12fc2f7832503264d7c2c1834706960cc4179813503a63cd49e48bd7197613a436940a9897e4c0c25f818f06960d1c19882f30bde0c940548d35183637847a9871f0e2604d45c6831b07fe0f3c95240a9831e0d2c25f8f37015217cc80641d39aee2ff47b681758e2247fc99340a9897e063c1a5833105e617bc192817102ea35dc5fe813509fe03f434281e116de3db418d871123f647fc40d93b11e1a047c05482a3053e1aac17285a90bce074c4014f6d96de0c6c1ff83cf25313cde0c7834b097e0cc417985ef064a31bc5eb8cbb1ea61c7c38981350da72d0c18d83ff1e6e0f3e03d83ce8be7063c1a580c4897f0d7c0c7cf6d1fb643fc86e89bf1386063c9e3868d097e062c8f944bf831e4f1c2f890ff031e43747ed8f6d278e17cc0ea823900ae1ac4955858d242e12fa2f9c9bf13861b4c2f953c7a1ba43fc9dcce170d7217ba9adc4b3024d3f6e87f90dd031e3db49ad9229137e270c7ed85eaa6b743fc86e89c3137e063c7b69229020617aa7b6c243031d1b4e0ea832502ae081c2da80270da5376e3278dda8be7040c0ea868d0be61fe47b682aaa0a30eac82853298d7232ea86ec18f04824f52806cf3521b920662f680a488f3206434b406f80de08120c7d0ff201a4f5c9ad80b902ae26fc4e18325050e072c13184790b064c8a05ccd45137e270c1928c8d2772097c9ed8c2b027a02ac080861b26520a1c0b193c7031e02e415c53c7832a160c9e88285278d4f6e12f8d4502de4f6c02b82ab0572380470b864b27bb0d0c40f53db84be4f660ca858d05714ee66a28c8d03264d7c2c186d7278d4d6e87f93d726b6403498190ff27ae32346a28171201a4ee28b7d16b22de06bc81153d7a01a4f561928362a7a7401c83680d121d94f1e80393c721cd4f4674a8f5f035e3dba881cd770ca23cd488153cf8ca646429e6cf3527914f2e8038ffd019a40ca9e4d00704ba4f1e0d790eea78b167429e53c3a04643740659090a7834f047af4285850a02fa9e0cf4303463a529dfc57f0d6d4ef686e90070346439a9ddc17127730b2c8b545c18ff61702833c0611bd61ae40c1500d849e419a801d003201206ac80653b78b1a015c0ca445388a613029d9c3ff23ea034a807d0110d2a403a9d7c1cd04394d6e8968dbca0cf43fc1269067185632346a2813d01560d042f790ff064a09ac6508df7274a1a9c9ad93ab830601846f5535b8d4e060c6f584370a9a13f47005067a1fe3514126935b04be12ec15c816f0c9616348338e1706864ea640f8e00a6b743fc1268c8d1a8a36f40b8833b26b606649af8e170a0e383c7008657103d4d6e87f824d191a35146de90ff0bde05c49ad93a58d72385a9add0ff0bde09ac35381831bd601841659024903f178c27d8f8f103e1aaa9a0c5ff01494cbe2ef924e8bdf43fc70a83250bde4b461a39275849e0d8a896c25f056917be2f78c5b225a32e487f8e15064a377c93a8363069235d47c380ab0596097293ad0ff049e38528f9c7f9020a041c0138d59004a16d404b80f09faf4b4c9b186b08bdf43fc0978e148bd7255c2f585ef10a21a3c7eb42afa5c60aba896c15721fe3854125832506c60bc414346d392ae171c36950ff86b602da4abc5d112ad3fc604982049f1f178c057821e9f173d4c62d4f87a6b6377a7b8c2471d0306142ce81c89cbb2fac7a98cca94af1a1c6ec8dd11836133422b83e509fe128a0ebc32903ad1cae06981a3042d178608092750609171619493648b5b2fac3788c5089d34c4c7a9422f8b8a4cba05bc6c1016d075e273828d022e080c352415f8b6a07b205bc6c703ae057c0808327016e097c30d82870aca13a43fc822f09ce045c01d872902d108be12f8101064e075c1a783050ff20a1c30d85651cf628fc7c582b7030208bc2f044e9816e097c0af861b0c520c9c14381010d8e075c27484e70e56045c094807b221a4cfc2da8203009a066c2d6830506a635dc62e8e711a3a4d0c05581cf0e921d343a591ff0ea61efc3bc8121023648ac10e82170df2125424e857500be117a274c25f064e04040eb8e7b1aea0d4c40484e9060a346c0e6830b14ae316c79a8e6525ea3f3438f85df0e96493c72e84a51f1d39761438305029e07340f342a79e1a06ce056921a816f1b1c0af80b7064e06cc27387cf0fc64d9499f8117025218d42da85d51efa0a9c6f08c5d1a3a0b243abd3410df10a9e03d85f106ea4dbc32584eb0a0a))))) (q (q (q (ReplayFast.packedGroup 6 0x130c9b28df70dae1fb42168e0087c702a405b8cf0852f02dc6a2428580e202a413580b71c2a351467884d715321c443a98285030637ac36b87ed08623802142ccf11a8a073c70081f1868602bc9b640ed86321fbc40b8a8080e304bc038863d063a02a407685d9050a07c214ac34123fe1d4c090821d09d64cba142d3651e6a03140508285166631446248c3f09a210b43f64285850a2eec5d9911b085a022490d4285868203f40e78317010a16b475b87111f921bac8ff921f04aa202497a41f181da176431d863d063a02a448a81cf0d164d94050829506c6094414b8bcb16664c545d98b431ea6022439187010eb2034c10b81a3033e41bc84181f105090a5e9b28915039e0c5c04285ad0e221c5c8ff87530e021d3c0f3829717ae3cd410b819f01a50a5e0558f53042e034c0cf8cba852b028448a81cf068e0a545e58b33262a2e345d98f5301121c8c1f187010eb20b2c06a8217168610dc0b782510392168c5d34295868e028448a81cf01f60c5c04283e3052e16b43888753042e178462e8c1b0d0e0a5437545e1a3fe4e7c7a98de08b5b0c5c3788f4e852f03ec48a80ab18ba306c2d6868705961c4432486eb04a20a5c83d45d981da18f418e8b6f1ada021437887170e024d9479a8d6718c635721f1c35f213503b60548ccb17d62d6418e93650142341c07682831a1e09442ec911a81db02a418e93651a0e021c31e8d1309a2332c5f58341015603ec68e868709fe3d4c38f87230e261c0408685d904a20d8c178828701da035484e83e30bc1176638f8713071e0b6439187590e02021c0548ccb17d60d040558c67042e17640b78171213633941af912c80e304bc038417784be2022038c071063a094414192cd00e2094438d831d06c603140bb428fa73e1c420bbc31d04a20bc40bb80a9201a24547d68fdb039e3b9c8738eeb1f0e2f2473d8c5b062e0a3c7a94f87839e245418c828f1fe23e1c95b9005a5be079a7f8c319039e4e7c7a98711263d0a3e38f87230daa1d641474fdb8152346c35c8d1c8e370c740548363068e3a4a23cc71b08f10a0e1a6836280e304bc038831d25820a0a7b6d00721ce06a4868491586820d0c62e428380e202a4141834d1fae3cd40628e9312320cec48a8f6c850703141414fa98aba155c3054fa5a04a405c0d590289f0f2fac0428b32850701c4054831d1e6a0a0c806833b1eda24540c985830a42400c030828704c619042478e370d7238e248ac171122a40127b6ccb918ce2d0c5eb86850632073c7f88a989e7b3cf479bc1710596437a117c5e9045d3a4e6ba8d3517fa4a9c6b389bd867a4df248ac17121be06a486742839a6a35dc19f8d751aee2ff49539313276101c609780710aca02a40b4800b001200ec79b828327b244b20bacd7717fa0d140ba40718aca02a40b4800b001202fc01d8f370fca053c0c889bd1d263cd47b68fa51232245487e900921ee437c0d38365028201c47c349199bbe4a4460d8dd50e220d0427e8fa8922b3f6c65c8915123201c66338b4300e232ba7d2c5ff22621ac428292629edb31bc5b78d3519960214165906e9d2726f47498f6d1f5a40340b890df1f4a18247ed50dd81a24022806cddf2522378460d8711068647fc7a94ff19f921c427edc17121c606bc8024fada62a02ac62d92b717d60c6c38b8085039e1d3c0f34fa5a0d6438406890049edb34d46bb833f02e93cde1a3834b032202fc1af89bc9d274ca465c49bda78626f46378b6f1996021484d81a31ff926f69e189bd02e2319c5a1864914af021483649bd9902306c05593bc82eb35d46bb8bfd02ea4a9a401c50924291cae2be93be8da710b42f9c0af01a917ae2da8fac8bcf194c2a8c44d097f13e42a840b983aa08fc10340a981523a4c05c4385a3ea0362101c203229249b481a4203897e069c0d6913883af067c84b40ff867a153205cc0b901fe02a434580b7070a080c12f81d7027a040c25d920b27b5080e05c82430405178622b8746840702a419285d5267e1a7c07f80b7015202e41c289bf138604f410188050a12493c2c285e9270d080e6de8c8d1a8a0cec0b88202870b0bc40eb813d06a20d541c241d7864a139c0eb8116870b17546a28331191a36f40b8933f027a0d64101ce170ca24ea20ebc1f9050d02e607f80b7137e270c05c80a90d16080c08281d50bc2075c1c2813d1f4a02ec2f582388bc302a405c82030d16179c27385d50bc1179e07f81d501521a2c1928fa524160a0c2ea8206840702e407f80a9064a0bc41aa82028bc30c942f385e10bdf0be414182068bcf0c9408b429f8d16201405285090b0a4e0205cc29f01fe02dc6468d45017244b49dd8dbc8bb30e3c04382d90e550a7e17880ff01520c9414f8351040704f42738117050e080c99f45a9819640b214fc2f301520c941e280ff0baa4cfc103820b02c202dc04e8c8d1a8a36f40098171059606448b540ff864a03fc125829f06c516562ea84e9a2d20d8a25fd0190342408a1e7c39101da00f410240ff864a03fc0e8c34904820d8a0dac32502c23fc207fc12f064a03fc0d8c34d24e9046e192863b0bb21a7a07fc24f0152046c5eb83250baa4d941b1933f05e60d1c103820b1836058404e80ff0026064208dc11b01fa02a419285d50f9e4d941b1933f05e60cc41a38207041634d46f0816101da02ac7a992af218e) (ReplayFast.packedGroup 6 0x17ae16182c71b1d16b6917827e8b53006c00a925e88f3135c18d847907fd0cfe105820700764c320bac01d001e027206cc03b050d02de05b8ddb1bc102de32886531ced02a6856903d019643ea038d09b0b52439a031c0a900c6206c05b89bf13860364038933f0fc618d47b89388815302a406c832900c605d47a7881b016e03643e78e0906524d946fb84cd00c64cfc2da812902ea01ec6158dbd1c02202472e406380e2018c40d80a9016e33c45cd8085027a036419487cf26ca38246fb85ad09a21c5c3d2833f0bd61a7a19fc32926ca37dc3e78e0913860d543458103244618d431d8e0107b210b476a83f30b6a0ddc54185a31bd5018e40d813d01b20ca403880630e36097c19f471b816e36f464680a919e22e6c042807106aa036419487cf26ca15dc6fb80a10b5a385c38b87010596194485a86670a0e029c38d8e0080c7206c05b89c300e204f41aa80d906521a2c08192231f5a097c7c98e9300c53eb605b8dbd016e32340548cf11736021406c832926ca0284165909a9f2706348964f8b8026002404f4f8789a21fb2122c34904893d7600f801101353d3e12f825a9d6f0ca431e84df0d493a061a293b0903701c41a480d90652205e1248362896f137420584b708d11aae3888a9881b303647a78fac867f040c1a784bb044a4d6c11040d99e9e036475b807081b301c406c834f04be3d3c09e80b702020c9c74987ef137e270c40b85e506e9060e199835c81ff027c08b40d99e9e02dc70a80d91d0201c4135824720ce323206ccf4f016e36f470a807104d6036435381831bd615dc2f88c2b26de13ac7008431015a03fa06ccf4f016e36f470a8e171c0202a405b8cf100e213ec06c8327025230ac72e80ad0e4603fc380842d01a63e4c6fb40d989f60cfc09e8b9b06aa021454c93b30e221c5c053881b0e02141c06c8e0f082a1aaa7a7ce81049201c2746c5330a5619a2740cf4f1f5a3d3c05b8e8d1e9e3a0403880a919e20c9c1a7810104be3a4c7c387ef050e3d7476385dd1bee00ec9404f8784be1ca2740ce8104c60be47c380711f1617c411a936f0d6214147e4c58d0cd13eb605b8e149d033a347c38f8b00e202a430d83270fde17c49b786b10a0a187433486411d023cd27c5cf4f104129064df86bd14813e1e7a7807106ae20827aec4e522c53d3e7468327248e01c279ec14b029208d279ac32704b63d02152d2e30549017611c805d04693b9e060938e9d8f0a1c3f781689d1b01c4746813d016e385475bc577102d1aae32b86aa9d271a449874e8d80e20c749234e5d867a3c32634c68f1eb9318e01d828c98a313749344821902e208248cd223123127b69e593d30196033c850491989ce040499f829f0b5602920f7c4e5064e07ba410ce7b103f1b0470a48178d723a320aec32702b91b5e3a9840e8c3f0a2c3f7861f0c810e664fd89ff0049096e3f78399050d05d627389ec80e305d405b86d700e24cfc2e1832726ca16d43e784e704b605d408080a9137e35146788e091bee0a7c26680891856380488d8809a6d63b5236bc175016e1b5a3f7c2870aca0a2a36bc1751c2a02a46788d4504b61a9c038826b03061b5c3ce8deb1bee04a42728327022e30ac6a2807b1c024be488d425b82ea202412d8175016e05d405480711a8a33c40e7832726ca37dc3f78e00901302dc70b425b84b604a403847ef868602bc2f184fb085a0f649ac42978f421ef41f984a108b5096e054817500e20a5c48a87ef04b6202405b8c2a901303f40e780b70c36385470b82550d0a0c641728f52852f05d414b425b82ea18a412d47ef99e2346c35e8d1c84b701c419380a9016e38546a28cf11c2e1a1418c81cf068603b46fb84e50252045c615807b01fa096c7a9471b885a3b1a172c72505c9176604485bb03d50f8e41086aa831f43c40f290d082eb04d4038c3e30bb201c40ba83290d42129434f881702ea01c419480a907c62d6435084e3176602240508b6f1796063c1288b430516097c5c681710e36194416590b48e370d0c325881f1775063e0ba80710652063a1f1c71b0fde05d419480710f9e1a7c35085b509c620241f147ef82ea0ca403887cf0d3e1a849b285b5094a1c6c40487ef102f0a0c2fd913090130c5c04281cf0b5a07b696f81ec8fdf1c6c038817506521a84261869f0b6a4d940548d1d06861fbc38f812f1cb91fbe0548d07010e1e8476a8d0e8e3701c40ba83290d42130c34f85b526ca1f3c0548ccb1aba02142d687170f4a3b546b3417582ea176418e817517921a140548b5906322dbc0e78071025e2eec599911b01fa0d0438f86d504aa0a2a324c5a3039105d687f81748bc30214142c1cf03cd05d603880a902ea38546a28cf106322a6404281cf0e2e1d3c99d4175863a01c40548175069a0a0c128812f018a3cd41428649039e0a2c2f0825f23fe24647eb8f3c8c933cd40548d1b17d6319c687925d0682446c8a3871f0e260a2c247825f1a2631a47eb862b02e24392142c07101524c447494175863a05d409782848bc3021418b874926750a1603880a9122a3f6c18b81cf0516095412f8285039e0c5c07d86870dd61b54388871f15323e2a142ce7b263e31742f0871082eb02a4097817480e301c414285d9816e2e6a142c2850c7a0ca40389365052e0f8c18b8085039e16b438b874f03da16d405b83292472)) (q (ReplayFast.packedGroup 6 0x26444d1899713bb3acc7e383ad1f6d265e346899705360a8c78f49a39d223d2c1d68f488faf0dbc17e82f7056a066c1d387d71e8612cc25c836f08fe1a347bf829b132f268c32789968faf3d1c78f8f850fae3e824c8c4b309720dbc23f82fd05ee0ad4346899113ba27a432b8fa11eb60a64797541b8d1e1a342bf8664a83319fc7fa54178d0219d47d054158d221a3c0a3836d0ace14f2a09c56f0ae23d2aa08cfbd1f560eb475353ad87ce152c9d68442a4831374920846887c713fc1a1911b0bc61c941f15333922e4ccc4df49019202240c16088fea53f15ec94f540f8f920ad2904d20906b913a618f84e8a81b1ec4286540b86461a7aa04c32326c94fae2c092d4a7d3132c9f593e90ba6130c9b086cb14a9501e05991d4a80b142c39b538f8626043a7a7cf4f271d465e8cb83b90766464a1cbc193032214841cb540382ca059c0048521032d043626a810c8ad30cf42b4540185fe009c2da82ed0415106679e84188f170c443c553ff862e04429fec2e70571083e0a4820ea7f71ce466e516da066067c8b653f989e213cc2768c58a7ef119c14553f589e213cc53f4e8f81563a3a9f9cd1f01ea2d729f8c0130012026a9f7c58f0a793c6e2008f1aa3370ee48c25197a32e0eb48cd5035a06a40bc1d59030a7af4f5c23443a38a420e8a9f2c14727c94a5e1928207252e082a9f6c4e70d494fae26484cb14c1460e04e8161230603629f4c4cb098e296275bc5d51d6d4f9e26587ec886b216c21a8854a7cb052c10353e3898e13146f952db8ac64b6a9f0c4c7098a2bda9efd1fb0e712ebe2ac870c91eb13242628e0a8e5b132c26384c5175d17be19285ee8c3f1afc47a42638c3e098413144538a4a1cb2131c2fd04c6114a9edc4e508054f660a38149038d4cc69988a66a277051c89d53d7a03e0a32998ca4d0e7229ca93dc087164148be12f8353056946e629485370bb9455626484cb098e2ed279dc3251e752f0626484cb098a2f0289fd331237144ee0a481c09d971c4c39c40059d96001278dc55f1e3540861a9865b245d047e38e811ea03702240428b2ca0071a3412f927a9f4b400c810901b034206b47d25021a00606bc0d28fa4a037406c0d3913aa0074084801819d03523e92810d155227e068c810428982c6155c144516fa2de4f5c81a81a520594f5e0d381a323154f5626484c71bf14f4e29685210c814f3696d828ca3db0cec8f64e4b8992131c2628e4aa4d70a2c30e87ef24d54f2e2768470a79314e42978668a78f14e42938646a78b0ce419b8c5ca7871f949a992c7080d011625690ff00894efe26f925b0d41202607288091d254ef6317840ea7733c9c786537d859a4df29d8c15122ad4e060809380a75f0c841b15273a4e64d7a9c0c4e727014c562b28642a4c74c549318daea62b18b498a42fb875a00bc17d422d845a0ac2014c3df005214f29d5c321050517ae2f58c8118f20b0464653a9839e1bba48cc35902021a341978918a73f1d4c9d75397a61a05ac2b0869ea6df45ac9b79140a0cf002c833517b801600240604623a42a188c260466b8cd61aca801d17b033e40fa014c029003e02fa7a7d003035e3d3a9c7d0d321fa06b4801426984d20c129bec15122814dbe0cf902ca6db43149a9869ca6d742447fe81a721450aa619e82c304ae0aa29afc62504d14d6e12b933b867a0aa2953c4fb015e4a9a997c4df24711ece18987b2a653054464647b389a21eca10cc171059608648f6502981f603f4599426d81f609b48148112a64f18a434e531f815615327a9c3431ea512de8629353258e1e3c25b53158c5636a2987d0c526a61a7a981c32325994be612b840ea5eb0c241858cd6a51b162c9464ca186563282979d2b70e3d4b8e19e83451bc14ade0e783110da94a9e2f19168a54b0c5434b42e584ae0b9294cc52d25dd06260c481c8a5234e5c7864ee7803a005c7735281865a0c1293ac15b0411070e0ad81c2a4db16849e245ad82b6072a207c3130b5a3a4a1efc01d002e02fa03cc07907bd0a7e1ac868d0206488c14f923884ab0b8c12a840e8037006c00a80c2a4d31c043698e008b930d3491f429f8b920a7a931c62f1cdd497e19d925384ae1c62923c5d5067e1a7a120c24124a541ee923907b1b1d491e16782c51b7948be13382b6a43f08fc0c0834f2451482e2da86290d2d0f1619683c4a413486474951f3948228ea8b4c3d9085a10822d6c0e50b59459e0618126a2c7174c34e515b86660ce46f04e7d8e0239f2806d1ff20191b6616086d8a28f1b046d8468986da0dc47ae8688a25b0bac02e5103888a168c30a415f8e96057a76ac4d51da943fe2da9360a1ef0944141427f81ca18bc13f50f18b0214f2871c6c11795433e167835ca0f70b246bf50678012030a814c27304de459c0f3426d862209b2812c61d2706199280bc4df0c8d09c613881e6a01b1ddc37c5009814e3fc628c82f90e513f6e13287289f5b0cd437c46d986661be2136c7110e2e1bac3a780e385c609b40f340df81be038c36c4f93866e0d7237fc03b0ab605aa10fc7410dfd086e10f82df04353dc6222915a9e9f06a486b46d786821b5a2f0c1510bc13a4e18984d101ca043a73ed2bb01a9376e19e8e7c90374d8c96986b6807f00fc97948098e2a1d8413d42a981de13e415492e3023d1c6e12492468bd717ac6bf82cd1b79) (q (ReplayFast.packedGroup 6 0x1a0e34585650d1e26422a1c1bb0ad63f7c3458565073a3f640008fab097a12ac3468f6f1d0a3b5c20583ef074332ac35c8ca8873b181c7b741bb837619d40bf8683126a1fcc3f887f5246e4a2c15e83a11f3639fc7d987e51d6215bc01793190fae1bcc070837b089a13d41ec84cd07390e860bf89a30a863c1c74e804b0741277694587e90d221a3c3468909193e14f42c685851e923ec489e85e300a9150e2b2817f0d1e1a2c320845506fa150c01b8e88926b15bc0bf89350b32268e2b2856f0cea05fc347868b132e3e847c08f05006e190422a837d0f0a4a2c4d1873b1e3e11ac029839a93473d1c0d38e98932f06bc0d28e910aca1a3c3458eb313231904242873a926b1a047cd47e5835e3ac23e9cc9d192e18c463947d19922323435d8c8e8edb06bc74e470f83463e322b3c1a70ace3aaa0ddc5450a8206ea33ac70f0ce91cfe7c881af1d5519d62b586748e1f192ca0b467385fa0a2a2b5c3d30ad501ae0d1806a8ad71824000817f0d161a342b586730b064f02339c55b02fe1a4434782ef05ee1a2c34681470a7a27944f483630d7a269a2b5cc9f0d7232722b3c6071d2905fe00083a702fe159c2ad856b203e04944ee86730cee3a62339c3a70ad6407c38785670e7e1824339473f8e7e0ec41d68fa68e7f3a8c1d48e9c8e1f0e9c2b5901f02fe159c74f8fa3076e3ee43048f668807000425e84ab080a01342014673875a3d8a2b5c5670ab60e9c00085a50afa15ac0268f7503f219cc99a86108ce7159c00083a70ad63dd40fc855b0b4a15fc0bf89dd0cee3d7a2b5c001097a12ac2b587e5080a180c205456b860212f417784ab0bae1024304820a8acf159c0bf83a700020bbc17e94110eda00fa2b3c17f074e00042b3803f07f6159c17782fd27ed159e2b58e9f07563a720bfc17f08fe0dbc34884bd060612cc25581470ce63eac2b3928d1fc219d633b8f8c8ce705fc1d38571857e0fec33a84b306de051c2558691097a0c0c2b3928d08ce19ec7fa42bf8d1e1a3415f870f1f6d0afe33c8f8083773ebc3038f6282ff06ec1dc814702fe1cf4748868f0d220dbc29e85871d5e12cc25584bd06064a34759800105ee0bf474582bf054615c430cc1a51d3115c634686a9190505fe0dd83b507720e9c75180438aca1584290854506ca0bdc17e82912612010c02d8e8b1d223aac7588e870ae2147475785a7042a05fc75982b500bd05fe0a086190546147c39f817e837711fc0dd8ea688ff051c2ad847e8a3b180428e41bb874e06e67c680010d1e0bdc345868d05fa3c940288f51056a068c14c8c8300be3f84339864f1fbe31fc2b284850c81017e347868d00bd014691a89350f91000602887d1000206e40dd81470e7a15943e98f6e8faf011c33247d39ebe19fc7bd47d1800206e47b34799805e4a0a3cbc5611ee51cf6348868f06de4fba028c00100a206e474a472f9fc21f4c7924051800206e40dd8f6f00021cbca0a858d0e7a19fc33c80511fe91cf600081b91ebd1cbe33d800103721cbc7bd804b03361a3c34585650cca1ba491b864108aa150a397c3b30ade012c0cd873d0e5e1bca39ec7990dda01a40158f068e5f00041d98f2108d61a3c34687d30e5e3eda39dc68f0d1a1cbe2c686628e1f162c23e86628a8715141dc93188a3b1a4418082f70d1a161c39782330be911fe348868f06de43c20bec03b03f24ad2028c5670d1e1a2c0be4001833611fc0df80511d323d1c7c680490ae21c3c7d0873b00023e048ae87f5057a1992000ce99037e3e3439d804903361a4425e8303096612ac0a3836d0ace505494685851f0a3e542a187f10fea4a2c15e915f082200047c4851d1d91150e74c81bf1f1a1cec0cd868f0d16150c7cd873d02ae4c522a1c5710a86166239ec78f05de1a2c17e846724d51cee1dc83b31f023e142c594148e1f014474c8f4700923c7c23f81bf1f1a066c17782fd25ca1cf415e870f0e760e9c1dc8f810f1e1db69fb83fa8e770e84782470f849a11fa336c3ef06f5014633b805082fb119c320405188fe06fc17e82f7056a066c347868d00a205f402f8eb282fb1a3c346817d1eb6017e2c5805e82fb01242c8858b1fc23cbc387873d057a19947db817d074e0fec23394188ccb0ee43b6459186de1a44347868d028e14f42b2859100be50622c8c68f0d1a3f8402fc47d0cd9014623f81bf05fa0bdc15a819b0d1e1a3402f941500a227744d194110cda504c23589910ad70ecc1dc8fa280a30144347868d0ad61994759456b8e7616442b5473b8d1e1a343328f2e8b230a642c887d10e1e3ef22c8c68f0d1a1cec39e92cf057a4b9c034846b005e19b47db456b8d1e1a343328f5a80bf014423f81bf05fa0bdc15a819b0d1a15ac02f8f511d223d2c7ad83b30b221b9c945839b08d6199a2c8c3b300d200ac77f405f80a211fc0df819b00be16147f08eb31e5e3f1c1d9870f0e7a0af40bec06900563c6202fc05108fe06fc17e82f7056a1a342c8805f05323a2c79286671e460ecc290856b0d1e1a2c235839b0f2248dc33f8f2d0c82119c22a8f210a8a4c6202fc56b037e066c0be873d0f2e1f5c23589971e46017c784499783360e6c4c883b31e4a017c787499183363a2c02f8e888faf1a34333447f839216740a382fd05ee0ad40e4855b28361a4434794150a7a12cc25c836f08fe0bf417b82b50fae) (ReplayFast.packedGroup 6 0x13c7dc847f1f960dbc34884bd060612cc25581470aca4a347ea86791f11058e33f8f88809f06ec0b1804f044e3f2c7c481af1d45089e02781bb0806089c0fd8f6a844f156c02782b7037605fc00086910d1e051c7e782271fa215cc2d3822b0a7a15fc2c18fd51e9a0a2c7698f7503f23daa145c1410a960d9c336878525161b3c326929e8457013c0dd8fcf044e3f442d382b70a96156c0bf800100224bfc0f0822b1d0a3b4c1f7866d0b821e22115c04f0915089e02781bb0bfe3daa027c2b70376100c348868f028e0e4c027855b0afa14f42fb868b0d1a089c1f3843e844f17fc7b9404f844e0adc02783e9000208ac0268ec48457089c15b804f07ce3dca113c2b7009e0f9c1f481bb080600040fd8fd91db63a142b2867b1fd1013e1c981bb080605fc000804f044e01340fd8ed705163ae400085131e86058c0d38e94844f013c1c981630376100c0bf86910d1a1854113822b05160e840be8ebf034e3a0a1d0cee5034e3a1a145c68d08260a2c72287930f721afc21e422b80021a2c7ec8ed7007607e474292b50aca3bdc7ef84130d2a390a027c393056e06ec0bf86910d1a013c1d086150b6e3f6477b854b0cda08ac3c2928b0bea161439745b78d1a1a441c98227056e20743c2928b0b6d089e11385890be916de0bf868f0d1a120494f846b2382505a1d0c1bb080607ec2b0839302c60e842408e95034e3dba240cf510d023d1a027c04f082603343db43a18d1e1a2c346843f0db50e4e0dd840307260e847f281fb1eed10fe50586b914090e861c981bb056e058c201817f0d221a3c0a383e71d5e0e842ad843f08263bf47bb91111eae068c7ca43a19d5e3f740d78f9487270e8424082b7000201340dd840303f60e4c25cc3e91d890e4e20881bb08060e4c0bf83d51c3512060dd860b07431044348868f0d161a340a3855b0742120429e43a1882205fc345868d0b3638ac35c8e2c856f06ec0bf86910d1e1a2c34681471f4e12e47d5855b07423ebc2fb8fb10822120429e857f0b360adc7db4481943a1ae451143a183763e9c1d08fb1082212021d0c5b509723eac2ad80010d220c0434782ef028e15f429e801102d20e842ff820a8743000425c8fab0ab60e82240c4b91f56156c0dd8fa7080605fc00086910d1e051c240843f9c3627c43f743ed87da033421f41fb8d221a2c2b081fb0bb912e60b1876d1f010ade3548e2c8517013c209915e82c706ec14584030d221a2c0b18faf0ac217740fd8f6282c706ec1458fa7080605fc00086910d1e1a2c34681470b6a0adc7d5856f0a8216643f8861b1212327464985bb07da318476681f90c1e058c4ee929b1f6e16dc7a4416382fe0004255868b097215940b184690fa63eca30dc2b703760e4c1ea45b7a5161fa41b3814122a64a7c32a86570d9e32f42db8caa856f00040dd828b0ab63e9c20182b709030fb476683a19d0a3d8a15bc68b0d1a0e82145c1bb080605fc00086910d1e051c15b84810ab60a2c1f38c93121a1fba145c4810ab60adc2a5828b006e06ec0bf8001028e186c33a845506fa1e3437693051d4519d6347868b0c81186e348868f095612e42348fd30cea116448987ee89030adc14580370376100c0bf8001095612e4240856508d2186c2b786830fa23f4a341d283245a1e4230dcfcb1fbe0f9c22c8ca2891706ec7b54481856e16d414580370376100c0bf80010d161a3430a8e8509023f2c1f383a08903152c2b785990fe648dc941866d1da50ade0dd84030d221a2c15b8fcf0ac217740fd8f6a856f0a2c0dd840302fe0004240848b0fca0adc3418459192e244c49a8fd91db600ec30d493580021a443478147009a158476b87ef8b3614f215bc00107d2328c22c82b71fbd1f962b7880b05161204245856f02fe1a0c3e8c45922c1122e347868b0aca1902240c28b0376100c0bf8001095612e423487d10916120c2408c93193610ac64a448b82fe000434687e50fde24d464c848b196a10ac65649358d1a193c64f848b197610ac65947ef9956193c65247e58aca1a4434587e50bba07ec7bf868d24ce3dba3f2c68d1fb2499c00647d188aa15bc8b047918ade4572341c0011fd2013476e461b8ab6000430d804d1d0a3dca33ac68b0d2a3272336c0330cd9186e0008edb00623b1215bcf9b00022434348868f05ee0bf40a3855b0a7a160c2bf82b71eb23fd414d8c7c85170a2c0dd8f0b0d06100c0bf8001095612e423485650cea186c787468380020f9c1f48f13009a3aea33ac68d192632ac2418ca524ce193c78c461b8ade186c4058eba8c37000433a428b8376100c785861b0d1e1a2c320828a8ceb3a14781428b83763c2c1c9817f00021a4434782ef0d160bf40a38f1705161f4c0b58011007614f474483d51d763de42be8f148c37000417784ab0d160bf425c85610aca1fbc7898f1708d20f9c6518ca90c6231d22a1d2cb0fa106ee2a1867b037515ae919850c8a8719d42b58fe11f5606ec347868d0a8614842b086631fb211ac7928ea71ede186c3008fdc8c3700bc029854f0c5205fc00082fd0ae60e6c3c8923706f60f841f78ed703f24b1c30d80a08a8719d42b58fe103763e347d5862900021a4434782ef09560bf425c8147051611a4787816b04ee11640088c770a7a3a9c2c681a31ea106ee33a856b03763e347ef8fe10a861a0c7a881a31d4d)))) (q (q (ReplayFast.packedGroup 6 0x270c03282cf082a270c435806508ae278422c812911d60cdc184843e88af10544e1848f14520394458845708ff1b1c51f447b847e3fc222cc065082a270c297836f06e214e41b988b1027a03940818a29090a28cc16786c7147e137c34584c1142e14241ca8a450cc6193c8da44158a4e004409a812f082a01944758a2904d6123c24289e114661164237899d068e11ec0b6924902d511ee458886b00ca0dbc1b6923f12823d7423d808504e642147fc83ad210d11ee458886b06de0db44a08f5d010a42a47ff83ad215511be12b82c50ca64cea22cc8eb10d614bc29380190022007c124824f04a2259405f816d123616940558f4e882b04d420a443f887e0d7222bc0630a4e14e432387e2887f1ddc8ff8f0d142d105645880e500c9100e12f834705690fb644e89d5011624ba1e3c871086628721d0c60101490e768b4923d0e210e4e09a887c86fb04d444643039056218488d883a85fb238c4fa895f109e24e215fc6c111790ade36086c714950a2e45b92e1110d08ae26d868b06e20dcc11542638032004495680e68457040c28184c0844f26b41bb89b683f7141426041bb894a44c20dcc31d050505fe128836282fb18ac4fa416389b24e320a2c3b920a1050e12f8325262d04fe0a181450da90496121930681f30c7438d406d88ae1dba035c0ad1d01019e043912080cb21ac031898280bf1a34280921480b711641bf40518a8e1662027d1972069013631e9310809300e41be404380c62a1a000c043009a0124000803f097a0c0c17784b309561a2c027838104c5013e02180f9009b0bbc02183fb08ce0004339803e8093010c244848507f5010e027804300b6163c37a924c808701247b18043009a05fc028804f08fe01247b78799246e1fcc4098f4280930134027847f00a2010c0bf805f1f563d44017854b07ce01241bd878d0dda0194387806680cb013c23f80510086109c20180cf01a23bdc0be8ed680bf017c15f804e80bf05fc028804d00861e6491b87f31026013c23f8480809b013c23f836f00a2010c213840302fe1a44347814700be01347d78fd9005e0fa476d80651fca161c29e85651fd201b47aa81a700923dcc0be8efb019e01aa036c04d009e01947f2800100b620347b9406b80ce1ba491b853f1e250196026804f08fe010c21385df0c1e01347d78043009e01947aa805b000248d42c792b900be0fa476d803b03f20594921847d26150196026804300be3ebc1f48edb009e11fc7ec8051005e109c201817f034e1ccc77d817d1ee5013602f8043084e100c000804d03f612e402184270806019202fc043084e100c02f8faf00cb07ec7b1405f809e11fc021842708060194028802f009e010c0bf8545250a1e3491b86ed0fe6017c035847b024901ae02f822b00a1017e0288043084e100c02f81af03f63e4202fc04f08fe01440a38f6f1ee6069c2b0873d1e85013e02184270806013c02f8fc103f63d9a02fc04f1f46017c7de8043084e01441ea840302fe00041f38c93035e3e1202fc051009e3e8c0178043084e100c0bf81470ab604fc7e0854b07ce0dec3c487fb00be078403681631f85017e0278fa3008604fc7e083e700a200bc0bf854b06f61e143f4855b00021a44347814725fe004429e857f0b063f1c7a5806b1f090146027805f00a1058e348868f0afa14f4345868d087d04fe027847f1f46156c0218427080605fc00086910d1e1a2c3468147009a17dc7678fc307d210fc29e857f0b3604fc7e34051809e3a7c02184270806014475581fb1d2904961b78043084e100c348868f028e15840fd853d0b0e3dda032cfd903f63dba028c05106de1a4434781471d4e3abc2c3853d0aca3ac433f8e9880a3010c0bf80011d4e3a742b68e9500ca3a0c405881d0f121ee40288e870c323a4411292b880cb010c74e83e70bbe109c201800106020bdc742817d0a4215947438eb1082a0194921805b1d2208f4237406588fa19c47594051882a0fb2021c04f00860144753805f88fe3a7a028c04302c6013c0288fbd0ab6013c0008f8507a6049433b8fc680a3010c0b1847f078e06e2021c04302c601440278e9f05163aba028c04302c601440278fc30c023d9a028c04302c60f1c0dd83c70b2605fc00082f705fa3e540d7805f00a20ad47958c7b053a164202fc58b0cf23fca021c16300be15042c9817f0ada010c7b18e9527a216643fa82bd0fae3c72021c163072615b402f817f00021a2c3468043044e48dc1e382b7035e327464f8571005e01942dd8c61049e1af464242b780be15040bf800105de0bf47c0866d056e3b22113c56d0a8205fc3f98599102606bc1138f468087017c2a0817f1d32010c3f985990cfe19e44cb8eb080873a7402f854102fe000491b866d1d06010c742439380be013c7d18f671d3e15b42a0817f00020bbc17e8f85035e45743f992370cda3b3c15bc1f904b64b1a021c3c70085017e027805f1f82181c7b3405f88fe017c1ce8fd880bf017c145c3c70377493428e405f82fe000417b82fd0376181c7f2828b078e0adc006847d281e017a15bc68d21910a2e303873e8377051c0dd828b0f2e1cf2145c5671e8508ae3eb8f2883770dbc0bf80010d2212f418184b309561a340a38f771ee6158494681bb1efd089e1e3924c83771aa41e38c9e82c7013c7dc847f1f9606ec0b18fd28377) (ReplayFast.packedGroup 6 0x1444287921505ee1c761778362800b1ccc214816b0cea019429a852700220db400f85110a1e027438e85dd000a485439e808b27391cf61b686f51db60f9c7664733885205ac33a80650022007c39785110a1e027441387330e3b093c38e4733916e14d4293836d0bba221c00285bb01123b6c90a472f8cea1454032416b82d61cbc45184d708522812397c16b09a6135421488b682d7004400f816b135a226404e872e844f273c297853906da121c24684911376198c113864f216d1cbe42680870cea01944d9842d0de91c7600c80e7242a0bbc1808001040910a633a80650a1e144400c8011003e1a2c970921501460bb407385fb24710a2e50589e90852288a115d097034242ea0b5c67500ca177c008801f013a1b0411586f50e1e17c40b5828b10b620ec430830310560f6439180b309fa4bf2145c6c705151c3e50588bd010e21da115c6c10cea019438786c709221cbc451830d0cea019414581110e2247fc38e822b090e12443978a0b13f223642f8922b12b11cbe21b842d13b11c76502842d14391c3e33a806510b62184214849110a90a2e33a80650516228c502808525c224ca145c67500ca021c044828a8deb14547688ed30a22143c90a467980a619e2367c3d923a9089e11389a6886b10d421c843b13a91a26105868385e60d8a33fc31d259919d602986750cf31b2c35f89ce8ceb014c29a852f0bea19c4339c3230e3519c602986568cdb054484046578d7e1b14525465589de14322b8c4f30a191586155813c8917136c02f416b8a2205aa20dc001040d09a690d812083bf077c13443c7a81a3a4a1bec36f06da0df482c83ab07270ecc824437d86de0db48e1814523ad0dce28682ff8f4a1f82029c6cb00a50bee1ab848a832b0cb423f85d5265e4f1a0b5c1030ac103ce2f0911a80a70f1c29785270032004400f841b06e6195406082ff00a6237c46082fb0a06065446480af037205ac07942fb849e092446288c9015e4f9c1c940538c36007c00c80c10a5e149c0088053049e09240b4819505f6243c47e88f922361c7c389937f026a220217dc249049e0bec056857101ae153437e83410e26248c9bf837c8ae315c487086091f4915c60cf81a70006182486b42fb92ba24dc0558341039e213c2b8854d13e21c8c030875913b2085c222819f0005014e00f80190182140c029895d121e02ac17d828280a7006400f80c1015a014a281c34d091611a6175828285f714bc00c81950a4e004418f816901e5014e293801105060c7c0b4836f06da43a487590d121ce431c86590071eda014c17d42ff8caa186c00f801901820dcc20d83c70d1a14bc29380111366241446a80ad08d2254c1ab85f10a0608e411b82ff25f63db2281c9050a16149c008824302d224ac28189ad0cae269c030900b0c123d3a32bc36f06e20db4222813d07aa18149ed4503898e02243f3850c88d302b488d834123fe15343ed8061134e123c28684c5136d0dce20d83c70032007c1b98251048e09344d980c312a624ac23482ab11a911a605784ef06e20db488d884f0e3e1c8c4d687130e024dfc06a889900f61394281437388360f1c00c801f06e626cc277865511aa030423491ff0fb6143426484cb098e272444c853f1359195600c801f0c7b14241ac857722cd11a688d8e5d12a6263c2f8937886e70a0c18e83230a4e142c1908011063e05b431e8373003e006432a80c31eba072c2fe89ec86e743541a6852706da0dcc89886b1094a4af40e585a308d2124a32ac5f10302146a31ec283063e0c74008852702da14bc00c863d0be2193692581c08c7b0d3489886b10a0a4f2230dc4ef09e6237a30cc0af22d1106e1e3884d0d8a21c419190f70d8a21c409a801f0022502404e885b104e0c8c1a6868d105e011420d860f86460a0a20dc82f10c214d4297852706de0064008801f049e09240b48835018620ec0ca81df01160c143078171108e097c42081510006421c834860108364232307d09520d6425c20d86012131178638e850c878f17042f094090d8a0f1a2f0c9b3086621322e0c5c113e210cc42d45c1887210ac43045b7a2360f64059842b23a9166e26584c71145164e1a0931e8b2347fc747458f8d7e21da2b8c1211e1a02ac4ae456786a24caa2b0c68d100514fe2e9933e8a3b1344317921288ff0cb42ea869e882b0cb48f140ff866a0d72032c47f00ca0cbc07f406580460064008801f116210544e1830d00ca21ac167856107320e3c38987790d82291429f8335066e14744b2456188fe151e1e2868881ff4cfc9b285d5065e139c008801f01fd117e74991f108bd14fe458841506ba270a28ec57711d5140e2058607080913063bc86f88973073c259c0b31f9911fe259847f138512ce20a81351161120626f84578baa4d8220ac4b9096628fc240896508ae260c189841504a2093ca04891b10d625044ff85e1010a13549a344b9896628fc191848112ca115c4c18313082a13042ea9361098612e408744c1928212044b281cf096628fc191845713060c4c07d940905060d8c4ff8a4506620d1c39c868724a6267225cc71123fe0a0c1b18a45069623ac7a9886a8967285c2408965082a074c38891ff223604bc475448b8be208e2240c3490492042420a886b06c60c7c4a08f5d010a41e222cc5d51241115e1358064887f0cbc08b4415882a)) (q (ReplayFast.packedGroup 6 0x232c0e78311068e233c1988257069a23c43438829027604d4473887901f61c649bf40bf81460d241a3834d017e261c4a389a112d6058c89d891e82c705240a3817102a244e205fc0a30692005c00e834b017e03f41a383310f2e04ec09a87990d4a058c7a986bf10cd058e12b86870e3e4adc0b14799801e007404d8925107a223c0558a568f2f028c1a486bf0e3b04ec4b046a58d7e26620b1c6bf1279039e48f86bb122d028e38e800f0296005c0a6801d02c60c8c35b8305004e039c2da91270145058e0b18797063a44ec352879902761f423ccc31d22761a94190800f003a1e62352c5290a76190c0a4814711ee1a943db47998f32026c3e947998292051c0f287988fa705240a390911ffa067c84047d1864221fc48e891709ae20b48e5871123fe04bc45f84f31d1e3b9c47d4797829605343cb830484eb09d44c2862f145509d6316862b12f5058e0b182748f6f453c8b9819f206d1e6680c9141034644e213ac86d02761b144334163804e488c29880170f3246e40b1860307fa11149308149028e0714101804f120d058e190800f003a026c18e8149028e44ec0b190812122426c0ce887f11fe247413a847882c744ec0a481470cea058c068902d2032067481147998642003c00e809b0292051c852914b22e246340ce913b0ce91e5e0078017003a040404d80e68bb7176c19693e48f230d2c19192228f0f23fc072887e80df0c7c007814b028e0074127806f27c91e1609b88b88edb04c4478473f802e00742bb80c28e7b220c044889e8e67003c00e809b078a05d2397d00d1e191c3e042906e8deb272c16089a08db70b0c166898a88b3090c22c46b782021a2c19792228d4b249431689428d471b043658689923e245c33cc50126e513fe27984ff09fa399a33ac8f7010a21fa338c6cb0d8a2712331c5c30cc6493c25284b124720bac2d9466385ce0bcc91c84a90b65195e20282288c9b1974287464185824be230fc309059a0d7230dc5f10d6d1796044808716b9170658d865115a908e60318aee817708e479e80ba8b37004c004809c8b1f03bc1628653067a481a2a3c685099e1d1a1cec39d071d108e27a8431072a108a0d9cf0d086606ca29ec4750d6514e632e8659035514d6062906c8a5f13cc7474527865e139c08b450f8a0a1aba245c50109b61acc23a924e88bf501c88d429d89a2039422f4299853a0a648ba429ba25e0a6c88e44758b0a48e42d581ba8093154c0168787009110d602c839e8853034c8fa8110823f13cc08f850c883719a48018662872300f478d83910ac61a92002c0051e75106600293be8177001405d41dd800a0772202c0050bc90fb6002932486fb001420c4371800a1b6a1b7c00526450db600288508607001454142fd800a11d217bc00527110afe0029394856f00149c3428b800a4aa2115c0052535089e002925a83d7001435141bb800a44920d5c0050a7900960028024805b00b493b416b800205ac15b8f3882d700040d581a51e650566002913b24d901462b7805081d7148433140658d160114182405f800a082c103807302b1007e0a881ea8033001407580e680231afc3658dfa800b006402f816b09220014008801f0456019409b82bf25c2151c051894b1416022c14586f480cb1b04002c005026e006617b8064800b00640028227139e0bdc03284870a0206ea113c2270d4e151c0b5422780322264353884d0022007c04e89ad010e089c33c806480bf1444287805e85ef006433c405f800a4c7402f422b800a4cb4245420f8a021aba0ddd24f0d5e0d4c9e4419786a6493a0b5c01902d50656265850c819316d43ff40198032093c18f801f083604d42ea9409032a460c344405384a24b32018c323037648e200cc13b00ca04d400c84c90996166ca0488b6803304ec032801900a6163a00cc12f026a006409d806500a600c435f88bc8063014c30f842701921fb405686bf0061032602984288063014c5114023869a1ac200cc13b00ca014c00c94090cad006609d8065060610d41b8801906de47641b691cd0606416c1d685388033008c09d80650a6a149c00885dd0c0a0c8c029813506c6101400c834b02da1f3c17e40198a6a149c29785dd0646008c3028031259a0064202864c8063008c29a85270c0a177409a8011003e028c191852f003205a40019303032e0d8c202834b019227b48b6882e80470c0c01180190022007c2e082f704a2092409a8031013e083c001837d12120fb411545c186e20c0c1b7836d23b247348f283ab0a7327544978011003e027c85e885486e300142da860b0b6a001430883030a5e149c12885a486070dbc1b683d5027604d4008801f0146019402983710606181435f870f214110a635f894a86070dc409d841b026a0194029800526c2184426f82490276019409782fd8b36186c28687db0fba47fc38983030d7e0bf445e86f11295106e09d867100c9101612480050a6a149c308871b064617721b8c13b0b82019217bc0050c250ade0d081ad1d21098e180841a82fb0ebc1dd904682c745b400140058cea019409b867500ca0dc41b68005088e13640b184050bae3d720b5c2b713921ae44e740058cea01940b584290e5e001445182630bfe093c128885b12660214246890d003e004404e8a050a4e14e4248864102fa27542cb90c084c705ac33a806504c6) (q (ReplayFast.packedGroup 6 0x84416880d00ca136c0a4814710a248e2032c80d004220b40a5814d022a0d7c0324115901a1a2c7f59223022a2152406c021105a003c0a3801d06c20cb4194832f1092094c418809b107a208c16681512106022c42b80b110ce04f42bb880c822b0d5408a825290b70d542ed4855804220b40a48147027a4cfc428c6051f491f9e01088490f331b2c43346718ce21e644df47e58fca1f9c4e540b982b602e2427d2d326c61aba426c6130b5618523eac44d09ea0f643ea405187660142420c2432441179e19793ec8aab155c2aa869c8ac310cc2b0451d867a179a02dc0e50a3900de01b805a828b0ed40a24233846624022cac24f0b2920ae00092e88c370d5c30d404d86520132177c5572579077617981dc84c70bbc13145cb8b963b02409c0011e7d1fbe0008ee08fa7000475e426d862e09b23e8c68b2701086619d821884ab0b7412a40bd867602f212dc32704b5038e16b80e28b2b0cb42ca479189ea480a3c3c31915011cf61a18f8e84270cec10942898aaa0a22180c347275d0a7e196829e83bb0c040ee47338a0a14e435946f58a0a1b6e191834d0a7b14f489846d98db2195426586cb0a7e502459e46d98996131c59f81350d96321a32ac4c909962d143658135191d0eae19683aa8c7b052c0a6868d069a0c122edc68b250111661ab830487bf0c2c1868882875717549f24399865a116213cc279015e02b4463427992b602ac46d4175801e007404d8175049a176a0f2c0871069075e21985f28043008408ac32d0296051c2ea820d267e1cca010c00f003a008404d809f022a4d92010c1d703ca008427182790a62005c1cc8063127a25fc9b285d3065e1a74456808507be0b3c7b889df24c2119c203909b215642a430483ab215d0f7e314897f144a190441589988733075c0f2802109c60e6421384330876275c9b285d306520cbc34e840712ee22943148381141a20ac32089928733075c1cc81e5002e0074361863d128d0e660eb81e507320f7c1aa86b7102615dc0f243df8732075c0f28021002e00740619365065e0aac409439983ae07949f386c3014e0e641558a1e87334dfc38987dd099619520ebc27903ae26fc4938399112a132c9bf87130fba0f7c32a89ae8ac302bc9f343df84f226fc21989ae873314fc01041e584f21b6c0ebd40900431a2c0f2802106461e441af9223095a4d84303824907be3bca010c2790dea0e643db832f06960ca40eb802127b21b6439e80d5014e15823b6c5ff249d1cf621c843b0b46274237ac2790db7149c09e43998252075c01081e50d46091c1cc84390eda1b6c44a894f27ce02bc4d746db8292053442a86c31172261c39884bb0de9075e01081e504f2094c293813d0aee1db41a581d707331b6c4d441d784a60d540a4814b098e10e439e81d70c0208f405387ed102622520ebc149028e40040eb80028043079413c800f002e008400e8063127a0e644bf80890f0e149c4df8149029a04f445687d1122e1f4c39882c1097626623e9c14d06660cd44cc938b12c11f4639c87170e9e0c440a882cd03ce0b7c398478784f2052c0a6832306be094403289168edb249c36189468db71b0c50346d9869609e437e87130db61b644bf892526fe223a36dc9fb113e24c426593fe8db31c043be86fd0e2609e421f88830db21b6c45646d98292053409e889509761b6444846db86461e44122887911121a6e279884e887f0c4c1c742338db625bc163896c83cb44ec0518279028e08cc27384df069604f43e988f712221db4194869b0f0e0792119d13b014609e40a4814b028e10fc1a5813d20f242043e98917120623dc485887f08724f9c053876d05ce0ca411988ff11f609cc3f7476d8f6e1cf648b89030d86247a13cc13704f11c3e09888d084f304ec13c88950e661a8c05889a925c2249c39c87170e0225bc1a589af0a2a10b40a3800302a2240c85086d3048e253a351c14d028e4b621a5c34b0e7902c626d85290a76174c223840701621a7213cc149029a09e417383290d460ad43e846a384f24b84173885102621ccc298853b10821a8c123870f0a021acc24386688e1f0f7c360876d1172251c4b580ab0e1d1a8e970835b109a1a8c1294841a5c21ccc89d88410cea426a428c27905ce214242ac339066a25aa428c149029a0ad2426c27906524b841ad884104a619e436092e10e66051c45c8947130e0214423c1512105210629885290292051c101883b8922169213cc4db0d4214a429d814d028e123413c479182061a2c3c848358a5e02ac90d482f84ea28ea415c149029a12ea3e8c2cf059225b213ac48704e90d2e0428087126109d63638a350fa20d2c246898504ea28ac413c44d05390d2e1a58163864a058a1a5c81d128619e44b381cf0cf2259c280816305ce04c4927834b11da177c259481d8d821b1c52347b782061eda2f3c0ef0bcd204e36188b8901b1b0c439480b86a60a8a401c4e322c51fee19b8333119d1fbe19a87308fcf1aec4e247e58d921b0c52347d7810a042a3e8c6c711651ede346835924451e6636586c714750796887907903ca44523cbc4330ca90d2e3638a1885471b04439429b86ba0a663658f68817f02fc14c829b22550a66151829922d502fe8c88299225d028e05f834b01451a962fb914c86970b9c0b1c14d028e0a1a05fc0a3069602fc1a488c71186) (ReplayFast.packedGroup 6 0x19e36083bd06da1b041de849113ce019c43a43bd8a6e4b84349850126e60ef4246851900ce218c41c8833066a13541b2836b0a721ce228cc30d09aa12441b2836b10a6276c28c8955071e0cd429cc7150e621efc33e845a877b04dc29b92e1110a124444d836506d60d9c1b4848d11521334412843701120fcc3d1879b0f7e0ef433d845a8a6f04dc29b84910746019c29444718c9611c229bc6c7116903de0aa80f680cf10dc033420f8bda083a298d23d0f7514a636389e287471b1c437438b87160e2400483a28a3312444f192e1125912f60598474896718a414e44ab8c5e0a72239c1550f8e11ca245c7a507ed019e1b2836926e21354033447586ce0da427e92570241106609b8824880b47fc7868a1a87db409c3b843df86d60d9c07784730f961c9c6ed43ab8ca60cf407784be86df04dc09d889686db04dc45d434b86a606aa181d1370ee50bf618e929c85ef208436588210d8a1afc70c42f180c62b920fac1f5013d0afe0318b18856f1b1457342b395ca0a8e3638b18854307541748265040e210401d802484630cec9a7415586d20dac3a3408d869e1fda02ac23f0a310126118807323f100b62bd8553005e012401686e90dce48dc93287e925161ff4046815522a6015437980e1099a0c440e7825705421f5213cc4d50fd909d60e78ed914e21e1a007c34d0646138c00742398472365211ec2f12449003e007853c8467003c36d4227801e1bd2106c00f0e65080e007865683d7003c29c41bb801e11d20d5c00f0915017e007805e8343003c311419d801e10620bac00f0fa105ae007840482c7003c1f6414d801e0dba0a5c00f06d905260078302828f003c17e4127801e0bda08ac00f057d030600782b6816b003c3ec40b1801e089a051c00f03d5026600781ba80df003c0d54025801e0092032c2b30d4100d617486990c4d00861ec8790801f003c0108149028e080c01a8021033614c4294883a806b003c01a83ab01461f9a01ac035001e028c09a806e806b00d401081470292003c10140358042066c2988529107619c2010c00f227600d4010882c806b00d40ce8902806b247400780a307be01ba014c605267d00761668730802f022c9758738801f00a400b801d001e092403280350d7a09d408487848053005c00e800f048609244248927135e272c01489bf0d462a6438891ff00d61c3a014c00f0492005c03287e4802f005c007401d801e00a400bc14b029217c41ab823d002e00742bb80c08053003c0328249138a1f9405a8034801f003c03285290292005c29d8147003a093c12680b10d1a00a41a9816b018619c42808275249e21244e2894f120626bc2ff80af02c625bc321862d221643940d090da805302c40328175041a049c014814d10d900a60ba87fb041a003c126824f00521b2418788e726664ee4509402984f2003c127820d027a02640ba87fb0a7614a429b853100520194126819d0292259c50088ed133e286451d843902e206cc870807b0c0e0452106c0650d6e05d20cec91d0d921adc48b41758162003c126824f00ca14dc2988529029214ec424894f1206262c0b8817505960c943db802911a202ac86f4175846625bc4e28529029214ec321862d22fd05ae080832b244502c6007824f00ca02c2073c061072a407204cc0990bae0452058c0350fca02c407387991389039e35e80b5826e20ba058c0350d6e272a01ac7e523e5003e29b85310a52052429d80b10d120d7c1b0800f020204ac911802904a20a8c13c8ee50fde0674778400f8d120d841af8149028e094407380b50d120944073800f003a026c1af83610956019401a820d016214dc2988149002e12f406185f502d61814304840906963afc3e9819d1d91039e01a8065123a12cc073416b82d605d47a882151ded12ae25584ad244512ce09d8688841b259c4b586bb0e3900d63448361016214dc2988529001e14ec00e820d0c7a1edc04d8029096600d439f44b38d120d8431e84b5226214ec29485370a621edc014800f003a083404d80b10292051c25988c301563b8c76f8eed1d6a067412886748967177c0e7880b10f212cc452480b810a1cfe13c8eb48d13019434489c50d6e19c2344c0b100ca1a243f2873f14811e6640e86b913951cfe39f86b7124e272c09881cf11a23d4c391875903e226ba39fc94f0d7a25aa344c0650d12253c36486b712c11a2612980b100ca1a2439f80a50bfe4f6239fc6c711a1049e1ac85090e7e049a344c689135e1b2450986b7826e09d2344c67106823c3438f87130d122a6436386a3826e2252344c6c7124d02c6032886d01621b1c42440b1906e20c40e7806510da0d7c1b080b110e618f43db84b51052493c2ef84b310b902c635d80b08547019448e82a307bf04e410680e68547019448e890304a61b2435e8688841b0404190863c82eb204c7ca819d1ead05363648866822b052c0a3832b04190196010806506be04541ac813127450456010806506be212408a880b10850456010806506be2124151806506be1f9c01088290662212409b8823061a0b241ae877723fe0d5c41b911b10b902c609d886680cb019412382510d6e05d4010824d106221241ef80b10d462124167883c816300844248837066a1adc411868b0e620d7442b877723fe217488d88290206488c19480b10f3102d605a922280cb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19044c085ed018111de03384610a0a1acc17a82e70a1e117451e844f09be4e4c2f6819c88c3019c330899b0cba117451e800f06ca0da423b8a2709a212cc2f481eb08c22604194811b018206ec49f869f09c60c5c2da89fd01160fdc94a87a888c3003c268831304ae18bc16280e50dc61182266c257058a4ef2259c06708ee289c033850508ba28f489889c10cc2266c32c865d001e493c17381270cc61a7c0f586290c7619044c044778cb21974033845d147a137c093869d016211d62f4866288bb019c31e806708ba28c400784d70d0a03ec1b58369025e23a427c876f0e8e1c4438f8869239648ac49f824112c51186007836506d60394230445d8a0a003c26b868501f6019c1b58369025e23a49b98a1512c6446c27e920c883b01ec2934405a4aa10921f8c0ef1bb644a423b429b865e1bdc14d8526877b0d941b584c508b9055621c884a801f055435f8155001e019c09a86c113810dce0358a1486db13ec50a429b9e36179a0aac00f02aa019c20e836d147a28c4521806709ce089c4e08505065e0d941b593650e8613349b98405127e1f8c86a8a27061618a44cd845b05921f0c3c0829a86db0db4007841d0d960ef41b98505099a14a49b98a1b10de11d44b4437394922734095940911e62824279837310e90ef6365800f083a0d941b58369077a29244e68a2f267e1f8c26294090b6a18a4504845b0f821e9425983f0877b1b2c1b6800f083a141426c8a2d138e131489885df143621bc27783bc89b30db428286cb001e0d941b584e70fc6089c48c8629136a234c9b984c508b625443dd91ff223626c2266d33f0fc6170c05884bd8bda19321b6c155001e107451c8a37001e0cbc0aa891911ca284443280fd08660db4263936513ed1076362865687e713bc1d1c42b0c4d0dbe277841c801f019c457800f0d96225a007c067115e229c277815511560d941b5836706d20e8c45d850522620dbc1a685df0d661b1432e8659116a049c191800f0a761a7c45088a90c5210ac22d853108390e8e03386bf115d0dbe03388af0986132411988b486070d64283415586060dbc44b8155025e21ea0aac30306de225c1d18067115e13b407e83f311761a1c25e80f702aa03bc325871f11260d1c15c82e9259a2094124922b11150fce07e830306de225c1d18067115e13b41b5836707e6192c9e580f70dba1a143ef88b50a1a502426c43f386060dbc44b834d0746019c45784ed0d62177c4538627086620921dec4330c4d0e8e1818067115e132445a84c711420dbca04889686df0c0c03386cb115d0c0e033836f06060e8c4348135025227044748063066e26041de8777059e1be43a1893e877b019c09488e9026a270419b867110d10e8e1b783a307e604a446b8135135613341de89ee899b10cc4f743f386de0e8c276830306e710e4263836506d20dca1d1c4ed06060d941b48859098e0e8c1b9c3730a4d0e8e215885e86070e8c09a83030c4613b426686850d9226ac21c836b06d204a428688d30fb603f43b7430387461334033886913fa019c09483f300c623a429e80fd09f2138418143f380ce1a141b2836b06d204a447480fd09f21dc43d2851907e514f6033807b0112045c195893e8a33019c2168a14874721bc5018067147a131c276843906ca0da428c850d0fba1e841f98089128a0cac08b84e1025228b41d188ee8a33019c51e84c709da10e41b2836906e5133603384c909a627f2202c067080a289c26689fc880b131426389f28607019c513830313010dbe29f867509da0dbc09a84050a32188c07e836906d6132434287470fba04d4364850d0876123c4d24519880a046409a867510de271c19b8a1b08661462202c405026a14f433a436f8cea0dbc20281350a7b04a436488d2880b04a4477436f8cea0dbc516886f0747131407e84ed07460b8429e84050fb514f629e850c87471314276836506d60da407b876f0f7619bc22d436f81fa13b434284c9074603dc077864b06de1b2409a89b5060625c21b7c0fd06d20dac34284c909461c9c09a86c910962634297836e8ceb019c32b8a3c8ce347fc7868a148caf019c09a863d8d8e2702181c68506ca0dac1b484cf0c620c0a313c36706d21b9420e4475868202bc21984748c471b24425453d8866286a29dc4df046514de2f8921e87230cbc27383910a4d14a6477812b138d0dce03d837307e513de03388e90856237226cc8a10856229a0a9c17102a512ce21c887480cf04ec03343ed943650244f7436fa6162542033c067109604c446984d906de134407d84b307d91366033813b091a26d207bc36b06ce03da25ec68709ee0e8a259c0670922269421889b088e70d0425e43ed93620db61b5836706d20db405684fd05c20fb220cc3db00dd0e8e1b5836708e5019e24880670746274c26c848d06d6276c29485d3224e1a7499f83290c52226c14e8972874704c41d1806706d6235c36086c711e623bc9b2880305d60cbc19486b50c5208bc43d88cd0bda02c414e88e0874714ec1d18419114e1b1c29f8a1a88330e8c29d836b0d8e286c9b28803091a0ca43148a0f053a25e21d1c53708320e8c29b848d10c50e8e29b853b074613641b593650ba60ca434e84b3107d14ee03389ef0a6e216229cc03d240914de21883bc841f4b548d2820e8a3323bc1b68a1a877b0cdc1b6c0ad08e9) (ReplayFast.packedGroup 6 0x4c4c9bf447788ee02240438b5688ef34140428bb088e713cc2f0852e88c30934645445d885a02b41b6441b80d639821fbc08706e50fce347927087e32cc47868bb887db0ce419b8c5881bf05ac402400f801e037a003c00f000d0f7e00786cc8787003c28f43bd866e0cd45fd43a3863e4b42131c4fd015a0e72082c4cf0c624a9205dc1cf0f0d025e1aa81030bae0c940ea824312ae04946348263012e052c08280ba86e747dc1ff436f815602b46b2436da4363a021b5c335039e299437c436984ae47b21b3c433087238fa1a5cc6908350aee21c850c85432f146b98d170ac23982116c4fd1cbd051e0a682a08273139c22b413386ce0aec33c8aaf02662a741b482bb0d8e4b8458a413386ce0aec0998a5d02722b8c363833506162c5448c832f14f20d2c56982c9045904ce1b382bb062e04cc57186c7066a2c541b583290d6a2b0c2f685e9059e1cc41ae8af90ef2174c3898405028d0dae15d86c7162a136c9b2923915f216d400b413385760d9c89a85df160612e4099422d845a0d721b3cb1706ce1b045714133826629e21b4cae306cf04ec15dcb1306d20d9c58b82bb162a0dac0d8c32d03610dae5898a9d06d22c4c1b593e914ba0aec58a940915f22c0c39c842b09de50321b5cb13026a0da63658ae286cf1afc589436589e210ac1ec911b0166178c8ea42bb8d8a2c4a119c26f21cd08b63bb91ff22362c0a115c1d506ae17c4121837524520174312858d029a21020aac5f1265a0d5c12192291ec20dd4346831f249208b499b41479d262c2a07bc24f0b91019e2c583bc80cb141422784df0d161a7491c863905ce0bb41069391249d01362b18388801f013435f80670bbe0dcc0aa800f09960194a048a0907e62882032c065025e0552032c06502aa013403385df06e60c8c00784cb26ca235c46e84f706dd01960aa834d00ce08cc03285e90419019602684f300ce177c1b98155001e132c032940913ee0e8c5084065809a13cc03385df07be03dc3258065132a17c41b6894c80cb019c1b98155069a1acc25293610b5612d4191868b0466051c032822b0575051e17c82b881ef013427983df02aa0d34033837306461a2c119800f099603ec1b5836707e203dc9e582e105b61f1c3e587130e4e044409080cd108a0d94356816b0cb606ec29d81470b6212b4384940a86cb0d941b38fb51f8a161c1e192d480cf0554033802307ee0dcc1919131094a02642c5857f26c216d422b864b09d608cc1a6820d2812003c02684cb01f60d9c1b480f71f761a047c14369809a003c49d89f7101e2842033c15506e65024007804d09960d941b586bf1412019ca0593610c52137c51783ed08b6093c09787bd0c2223cc3ee84270ae1019e007804d09960d941b485b50baa019a1fbc52b0a660dcc0aa9409024e198ca0593610c5212a426f85b303b2013435f83ed801e0134265836506d62824517894908b647c439c4373809a118422e8373086621ba1b6c04d09de0d9c1b4836c84670fb41198373809a1184277800f09960dac1b386bf0d8a29241b988ef08e614344b487db06ea4dcc3e2864b0a0a4f2c51b4373809a1b1435f8a4909de003c26580a50bbe189a119c3ed0a4614840aa800f009a132c19185cd06e606749b086290182129435f8233145e44c450785df06df13bc3134233809a1afc0aa800f09960d941b5836706d2116c3dd923d0466262489889790bbe0dba1f6c3f7009a0fb421c885e88c3117450d43ed87ee0fb422ec6c500990fb61f6815487ef0134215843307ee1b1443744258b3e18521fbc5230a420554007836b064650241b9819d0c5203044f9829d12e90dce2e6940a82ab01340aa83f70d7e1b144e689c7136213bc212924f014a1ac4331850511a6192c4dc83f106e6109c215898d135605ac7d48802884b0fdc02686bf139a26c436289c7001e17b42f4842509be02c42028415100616d4494880f1355109602683f70bbe26c436289c7136a0134277800f099608cc313897108560ca49b289aa880b137c058869c87ef1b2c0264155809a1b2c173804d0d7e1b144e689c706b20d5c4698951009a4d944d5815508e626c21f8c00f009a132c1b583670ad64f2a1ded24300b20aaa1b9c04d09da0dac1b383f086db446c0598404846701340078e9301ca1c543df83bc80cf2524045873909161c5a026c0670466270402686c1148508ce033800f10d208cc26b84d5147a50244fe423380ce0da41b5804d14861a1c00780fb0466128c393812f06e623a2119c067009a0db4521404d80ce0134513800f06d621a403184ab13010136033845d147a137c02689c106461a843e786331302019c22e8a3d0466142447483230d424d842ae85b508c228c4007836506d2502422b85c3024e27f449f85ed09aa022c10183f713361e7c3b3858e809b019c22e8a3d009a285426f806708c228c427a836706d211dc8ff923d096623a405282ab0bbe029c21244b380ce0cdc786886888ef1ddc033845d147a11dc4748337082a1be449f447780ce117451e8577053e258c7d6893e809b019c16782c9130201344cd446188c2141403386b30a1e0b9c1a683571382258c25985e908ed12ce033845d147a1a8427189fd0d3e003c033845d147a16d400b847f127d11de0338477144e003c23085050d660d344e090d51336143c22e8a3d0c52)) (q (ReplayFast.packedGroup 6 0x351a35bc6c51b210f1e26583c68d5b205495246179b261aec6c840b98ba2148c290824d0172185a351c47500dd04960a581248d3310cc21d8de48cc701b470245ab8b56198c61245ab815a02bc5f841618a0a4dca092c24303aa0c940928207252e18342cd81610b551a2623f8475097a030231bc637029907660ec822e8cf70c9474b46758b36082a20fc4391759043627783d90856107a036c4cb01f613bc1c7808707b2043416d806d0f0519c62658bcc8cdf132c2628b968cc702ac69f465783aa216a326c4f309de29d22d7caa922362b7a22cc68d03aa1162065d0bf20be032c88440798b5e01e231ec52f1a7e3974695463182ae09348fe462b9ad202b45ff4627a58a36443158d8a8c4b2bdc2158b008c470ddc57946178bea18321c9d059028a0e4c8e145f3887610cc71645db886610e4722423b887610cc21c8e1a836b075411f9217047606d42ed423b847e055c11d40938122024a2f3c5d51081176e0488024840b075412182048b9310cc21c8df08ae313142638c3c8a770b2c8f645338d7e2cda278c6bf0d8a2c7226cc6bf0d8a317a204c6c50e8630b20d8c32b262d02fe20d82a706464b4438d813308360f1429d840903620fc426c8667054e093c2ea832306c60bcc105859b032202fc6e780bf1a66079460c41b1883606c4153440988360a9c22b84df049e17541f883c50a660c8c09992cd24920bcc1a6820702ae13642048dcf1b3a133472344098872102428684f11cda37742668dac8a9b0c4c948453b825e0a9a26cc6bf178d10263ee8713087e1afc6d643f1826a0a9a1f6c0c513d90f6e0b58374877b17e487642a78a76124429d848d08360a9c2e492e10a7e4d94194830702660f6c03d840907da0ca418392e10cf21ad425483bd0bbe0fc426c854d0ae213f413484b9086235422b8cc0b0b96313a2a6cbe919f213f498044d98a9a3432204ccef173230a46ff8de91c0e02b42188f8687b7106c29d82a709b6174c34e9365065212349c192e10a7e0c1c17382e9088e04cc204840707b602d43f582b909b20fb636083ec8a9b36942e58e5a89b32e642b88d8c87e32d5c26c900d07e10fb62f38d18854f17242ed8133083614ec970854d08ee17cc1f686c1054d17ce6fa8c291bfe117470945e7978e36b42e58e6c8bb704cc20d853b25c2153423b80a10cf2172425480c50a2a41cc248820f1fee41c41d88e1f085a389a153ce531cc6316468c8089085a0a9a2e5c2cf0de24ef438982dd25111726098853a8ae336ec2668e068a9b04dc29dc53b1c1e106c099854d1cbe15c462a83371e1a47fc3bb80631b560f1468a85b3859e1be22b8ce5f0ae235c42bb85b28ae3018c6d58309066a02bc29f8bc301f60f1468a81cf010a15c473b86870bc607c4377836b0eaa1d2c071457180c636ac05285df059e0daa2a6c53b1c1e106c0998e4f1cbe10b42b88bc3010e4dc4388871723fe1c042f98d710d8239dc2bb854c8ae3397c21685c918aa0cdc3a184fd015a15c468a45c9923216ce3608e768ae30224134453b883604cc2b883c50a7e14ec3658b9919de30a46ff85b1899610cc9cd453b8d9614ec2bb9365060e14fc1e28b9919de4e146ff84cb010a0444219940c8a7714fc1e286cb173233bc29d8d428ae31b2c2b845ab905608da2b8c571027a04cc6fa85711732106c2d586bf1c2516ae2bb80a51bfe350c2ef85ed0bd213bc2b080af19de0e7423f8313018236322b8c6cb08364cfc2e185cd0b6a139c20a81331bea33bc0448129185213cc6ff87ff015a1e7c8ff923d00d639748b48e131b76177c101409790020e642b2832d0ba6210401d81d50206025c1aa930d0bb6185c310814b0b9601ba2b5c74b06120cd40e78271256d15369a68c548127024c012453da81a4dfa29dc5611bfd107620e88348a67132c2638bb082ab15dc0aa452989960aea230ce130ca236ea158c2b10c4a3f2220dc41b02760f34708853b02660f342998c57083614a468b86791ae602ac2308bc5091a12447358e3309a24ce473045338262106a230c13708370f34150c5291a2e04cc73a84610a662f149bf871123fe0a8473c812f0836315a150cbc50996345c73082a1086615dc3f680ad18ad14ce09a84608a5314a409d83cd1c2214cc29dc6c11cf114ce1e685290cf235cc7088133026e2f142998c57015614ec7288447092238cc73080c5086243b487d824d05a632da29dc3cd18ae384418686791ae60cd409992911cc114ce09885288a630c4c0884529879a39d429486bf1cf1079621c81e48a5303dc230c3cd1c220f343658e74879b0f3409d84608a3f166c955451982e24f72230c6c7079a118433c86b91c25118636383cd1a8604cc28c8b9909ae147c2238491026237a461480c5095237fc1a084fd0862153487687ed00c21184677451f8a322e640998d431bea03d404387170e021b4c6ff4519826e0f32270c5a122c913661678b7a879b1b1c09984e109b2092436280631b56090468a813517862a6404287170e0218b435c84791cee16d42bb85f118aa397c30880ad079912ce27984b289ef13bc6ff44e18266136409786c51ae2315472f911b0e3e1c4c270813525e1138618f824f05061ae473b42e58632073c17244d98d8a383a0e1c24d038512ce2778c46817b05c410d80bd0bbe192c01144a986de3a6a251ce8f0917) (ReplayFast.packedGroup 6 0x212e3658db690931b2c61146e58d961b92422c4750d42210e29088428b4b196c0b581270b49210e2f682028a0709242814841886638f241fcacf010a338241ecd0923962bf241dc6bf188520e69008fac906f177c2db45c98b922e52419c6c5158d20c621c8472905f11bc568482d8d8a34da415c6c51ad110ae3628dd681e710ac07947df86464dcc25288228e671f7c35d873290531afc5cf482598062ca44138c268e7f1afc39f482388ea0f6c2e69238845708ac22c48219bb6337240ec47f08ea201405285850181205623f845708ea030425285ed22611fbe0ed87ee84f70b8c13d40e381c64ada409ca930e722952406c30b061a2d42405d0ff101d157e2af85632815201e35f8a7e90031afc5f747fd8d7e1b2c67a47fba626472a3fbc6bf24b11fbe1a7929c8033000400c47ed8d9630ba3f3c6cb1c091f963658b9e8fbf1afc5e647d994c61aec53047d58d8a2ffa3e9c6bf1ac11f4636286bf1af11f2e35f8bb68f8f1afc68547c38d8a2ed23e0c6c51a111efe57b84cd14b11eee3628c4a8f6f1b145de47a98d8a29823d1c6c5154119c621c84ef0ce1092e8ff824a8f3f2d7434d8a628f370ffc39c8d1e83db1ce404581ec8f3310aca0647878d8a2fb23c2c6c516b516de27985b68f071b145c747818d8a378a3b9c6c519b11dc63628ce68e7f1b146d947338d8a2f3238cc0fb0e32472a393cb3518962fb42b08a7c8e3b022493d470f8d8a39a2371c6e3010e02245a346e3900e29422f2c5e514c6022c551463d8d9618f217ec2510c910b6612682d8835b0d1c17e4051835a01422f3c3090dc5153e19685e6817f015405f40378a9e00da0bac32f02e91c2675b8b76894f11d419486a10182129c34f85cd024e07ac7f3430f861e0c345da45c98e7233aa0b6c5c902d91a8619480c10d411bd63628dbe800f48ec00346f389de13cc612437786ee441233ad3fb170519c628687050c77022436946318d8a33ca311c6c51c15184e3628b9c8be71afc6a445a5865218ec34f457d9986022469e41d18d7e38120b6cadd08562b7a05cc16d0076149a02ac055063e074405c401983aa0062078c02701e250022adc0b30d8a2c1a05cc48501710f3e3628ad686e31b1455940b980aa093c05c831f06e24b342be836305e6156c1e285d502360f3c31885830d7e2ad45888ad915162bfc165817122ee1224311457d81720dc402a831f049e4b342ad81390d7e2c445648a63099a2b622adc0b906e213c2125c24b156915263628a7c89d32c045688a5b099a2afa125cb09223629fa05cc055048202e20c5c6bf16e502e6244818b049602e402a812f0bae0c7c09a83c509d2109c14184d90d7e1b14338854889d31854308857d0b4a156c274458383264b4c2c1860c8b1302a40d190e08497122412542d98bae440a125c055063e092c05c83c5026a0d8c1a6812f0be60cc426c84f305b204848ff87db090a2f0428640b98316015405c935d025e04d424485db0a16112c30885d522aa13642a4c6bf0d8a11cc6bc42d98d7e0b62204c6bf0d8a32f205cc0b900aa04bc062423b8b4201ba05cc055063e062c09792cd017215f41b886f50bea17f4291823b0912169211dc5a30476462435f867705b244221b8c055063e062c14140b980aa0c7c0c592cd01724b4c285836322de0a0c17983710912112a1b8c6150c2627b42e885d50b0e1bcc20440b9863e4b341b1813505e60d3494c80b9039216241b886752495102611d85490726102237bd01708fd1bd6913858525dd1bce1ea8483079d062e1278054828f48e434f84df270500660c5814700320c12377c0271ab203c62da80f0828f099c0c681468dd302bc5e941fb8d1a07ea2edc6bf0bb51b9e35f8d6a8be710cc21d85f30d7238aa36dc4330872366a344c5810391017e145805e85b31a2405582d88d1331340578c0080af015c0e4438387060f52309c613109a17d2204cc9f0d76327216cc0ad1ad501562858055274643540e185d50e86019434486cb05ab29545658ae1099a2ae20e1c6cb056d0156285805503863f8c09e850b00aa0f1417b81c31fc61b2c31e84ef086614149b986cd03b2435405288050332177c32581eb090a2f0428687db0ea61d9c3628dbf00b2086464741c3838601541e286cb0d6e142c17b90d5090a1b146df8b9d099a382a0e1cca100a901662d081c280ab015436582d50baa11fc20a811b0f9e4cfc31a84c300b2004421c86bf173e383470284ef0a1a1f6c3ee87130f4201b216ac50b081204f4365863d0dca0f6428582f70a0a4dcc36680af09de172420480a50bbe1b6c16c82d526b11b963628df8878f1b14616405988ea07ac03785ed0a1d0156372832d0baa11fc20a933f09be1b2c02c81d5048605841cc85e7067e00ec95780550dcd016636586e50b9201642ea933f08fe18a420a84df078d016636585c90dca11fc20a84df01b64e0c2ea933f065a142c09e90d5100a066418181eb016a419c2b2855725624acc12683a100b23e941c9848919090f1e35f8b9f1c1a364c14e849d078d1b9e35f8b9f1c1a364c2668dc08dcb142c17b850526e61b2c35b86cd0c7a102405786e30db6177c3bf46e3862a0c4c5ce46db89de1b146fc839d1739102624284088c7b1b1470144098a160bdc86a850526e61b2c09484090c7a47fc3ed84f30b92392c28646cd8d8a))) (q (q (ReplayFast.packedGroup 6 0x3a3c38f91ff0e261f6c9bf879707b91e063d487830f6e02ac21984b921c205c459c45e18d7e1e02217c4f3223610bc2f0488d8d8a1afc739488b885e2bc2387c6bf0e1d222658384b915411d1e34f81f500ee1d1a440cbef166e29fc2b08c4c8e8f015444080552812136486a935d0bbe1b143a38bec910329cc5f28135165a158461d487f863a43da3a3ca7d1896109460e469f854e1b2c3a3869f03ea21fc02a8881094e18c434d81c291031ff434d93a090ff1b9425380108e8f1b2c03b83c70d7e129c617469f854e1a7c3a381f49027073c9a7443b887611ca3a3c5c5090a18f436585c511ea446c8ff87db0b8a1e5c0e1472b816602ac583469f80ee17141e3c6cb078d07d60fa8aa50d3e32fc3658d210d7e03dc694469f83ea1a7c4408b5e8d3f07d436581351a411a6619e81b28cf70cf431bc0ef023d07d636280770c6e19ec0fa8ab30fa203dc6b48135199a02b4219887e8c7f1afc6b741f5826a0c743e7940903ea1f4c31f84f30d7e2dcc55a84390a1a1f743898739199e4b4405f869f1a7107d6a0487cf0b4a129c40a863f03ea1a6434f8d2f198216c455346cd88664f9a34fc33d01de147408f8d5b08722ab234cc13306df33241b3836f27cd07d60fa8b6c8cf72ffc09a8b230cf62fec276940914d22fd421c81950fba1c4c9bf8bdd01ee198a33dc4a70cc71afc600463780ee198c31b80f50f9e1b2c35f8d431a82352428e85a51a55198e07a84a70be71b2c2f9463f899613145b546378d962fc216dc71307de0f9408882db0e8d07d65b5851d16c101d612f83290202149c801828701b201d40fa438187023dc490592408c2f1b145b840f58d961b3203bc0770d9603d40978d2081eb04bc2f98aa902522d8c30b8d3d087218dc05f84ed032a1f7438980f5103a351a31bcaa90d3e1b3230bc12f0b8a1b3210cc7b126fd01de03b86cb0c6e01dc10c86cb00aa185c09480bf09da02942ef812f16ea362426586b7065a4d9431f83d91b0d185e0978d930c2e4e141e287431b0e2dd421c81950fb648f49538d88843301dc36582190c6f04bc55c45678d7e336a25dc6bf1701086603b86cb025204bc10c434b87b218fa15bc6c516fd08666688b750ac23622061c6bf1b250106146804108ce4b6a03bc12f0d96198c44582a701860c94094807703320adc1ac85090696207430981c3099618f437a86c5015e1e5c3298c8f04321f6a1a5c24d02ae3be433d828d0e5618da0c3c39508461e442ef84a1030d0ade192807702522074445866f056e20741928359020618f437a80a5100a02bc3cb833b0bbe17b43ed939f0695061e2388f00818704bc34c40778206097c2b3900309760aac03b93b7030e030a34cc6cb0cc6222c09488130f9e1b2c331888b111204a4409888d0386223c2478698911f4f9c318488d838602bc31e48898252295434f861290270a9c276866f11120ca434f936502da2b7428687b11025222e094812f00aa129c444c63d0d8a222457347ab8d8a32c231fc4210f561e5a210c433015e1082212c33b0f4d101e222842487bb1b14688409b8d1a314432c81eb07ba101c31f8c63013522265ce856119e5221e3ed87968f4f073c27780af08664b0c9ac875b09321e9c3cb44618c9e1182331c6cb025e198a442c65315b1198e9d088850996142c35f888700aa4e1417b83c51d6e004470684390a1a1f6c3ee87130f42198a10cc7670ea60b2c10c82130461221e44287fd0ac20742442c12f025220a2441c43b0a191a7e1949365100a02941ac80a10652040c23a84a70bda0d2c0608f110d3e21dc2fc89ec883f10cc20f47998f321ce2440c4cb26fe1c4c3ee87971a4921fe9f38b7090fb177c1b5451b8be2146a43dc57705ed08d632f865b022a101a0eec34f0be240840ee823485df0bbc95e855d0c1921e69a990150c1915ae963856a8ad30b4486942a581de0a942b4441984ae05c46ed80ef0549101e203926f070e106243bc5fb0149069643b8879034a06bc8154879a302068c8304877a37a41040d3917c90cf219c5f5487597d6219c60644b5a1c62e6a0ddc4ad096a06ec99642b585e60be415a418989be10520acc06f02b20622335c20904161594179866a90e70dd42f888390b1a08da358c5d308ea4d9420282e70bda1ac42bf860a8ed3137c34e86110c7218cc0a541ed839e0c5c0f6453b8daa1da429d4871a7060b9c435486f991a47ac6f5486d9f52080a435d2f7080e02d4359486988ea20140528585080902c623a88430161113e63c8257190107ee22781fa855f03bc1578dda90cf05445eb456b8f1e4d4c205449b8e264ffc085849b0ad521969a892c2845b13e4116485f859e217a16bc2d7267506ee0dd86b281730cbc27393450171211690791290ad120e623a837526e6129404c475d87b21d72228c151190102c623a8405016217342288126897b20e488d44a7897a129a2d2c475108a4b2432f85a490b30c3442c427f862609fa02dc7b323e2016a24fd1ff093d218e169835c88a305ac2284861889a12aa42fc2d318f11d7627a937483570ca40d5473da54e1d7439e485d866a0b1e163835c8e1705ac385485b803e0b343a584c0886b10d496a48599d260b3439a48578116401439c45879cfa1df221ac4350b0e493411b48558c5a0b448c7485382020cac22c48518a3a37ca426c6cb1b0d) (ReplayFast.packedGroup 6 0x3d4285821f04d61b2c1de821101ea142c0b68383080a107409e440598462f8c2638670877b228c61243838d9603d423a826b0e860cb42ea8415028e101426186c911710de69f18379113a4f8c611867117c50de69f1889d18490d2e536825d81e62b3a0d0c2a9092501e62c28509020611d434684df10d2068443b85f900f227b2112c47f0baa18740a3866882eb141423a87e3267e4e0c0ba82250a1d08a6421847509ce0cbc99f8099045208962fd83bc843f14fc09e40f58386087c2bb8805014a03d431e864b0bbe17a427780af0d96097444f834b044a037c09482a90c26179c1c1434b8836070c1bc839508461ebc36f86dd0fc24f2c24b879684bb070c02a81290c6215843094225843e1b2c112857701ea1bd419d863d014a177c12e84c906950e0e1ce86e4869713bc0e187a70f2e18c43ed82d9247a1864372425d8c7a13bc0e1842505b21b949ea834a844b1bd42bb8199038603d431e80af086608940b882c304ba0e848bc42a98b3e11141c142258d8a323a10fc63d085e0dd40b0864b0d96087c123815d03bb210c0ee415d8836070c1e384330dea0cf40ae867a843f070c1e3863d085e1b2c0b0841b06ea192c056843304d608941bc82a90dea07dc31886c5191e0184420821f01ad0aa61548636844b1b140e183c70c7a10bc365816108360dd432580ad086609ac64782a905a21bd40fb863102a2188c8bd81652282000c1e982251f49188e869848f218a189c88041f78be20dd41ab824303aa3d840b1849900ba45ec30681f704111266121922883bb060427081dc885f18f41e384f3038603d474791ff0fb61b2c24c83791026188c2428379038613cc74787230dbe02b4217841a89331b2c462442f885e12643c848c581ea070c31e8433078e123c47a8472884b380c6df842519e5057624b84c902ba12fa3aec2c306d11b260b6889c8cab13b428687db23fe03f42d785ab08e604846a08d3f1a7a0b843ae40ff86120b3407f46378d920cf431b41838612060a31bc6550c6e1b265e886c917b1230e2da814691831afc5ed48bf8d7e31c245ec6bf183d22ee5f786bb17d922e66098b29099a309a00ec01d02a20b7c39d48b7969a3a4c67648b58cde13b459486750a191e66265879891670ba49fe441985861062458c6bf182122be35f8bef02a22f6a456c6c5181d0a9615b87830f6e213c455861701660a92455c6c5166922a60e7873a88330d0420c48a78c9e194c6e046b78d961ada452cd4110c207d2451cdb908de3622436c35308ea493c4368203094a173434e48a18e5a13b4286811f0fb61f7407791ff0e26446c69681f516c234c488b8cc0913f019c402442f885e0de244ec4ed0a1a1f6c8ff8ddb1b6e34ac0798db891372d345ba8151167919d63ed87dd23fe1c4c6ed8674882f1a1c20b43798d960de2079c4c701e51bfe2d186fe911f1afc6174863865a175442bc14710711c2626391550e121cb2152c17104ae0b0c152484182a2223a152c33d0549204e2628882884313bc21044618d4e1182404c31310111cee18b88568c4b0cd443146138d96184a2e7c8410c49117e27e845e85631cec15844078676204a176c5cf080d026e235809a83770bb40dd422d89e608b2421c52b1085195e0818656913307d4693417784d605da016c3ad0059172e18685ca912f0cb492342b185f20ac244acb5b087e3362250c4cb098e2d42238c4a108e1157e168933c871350242af8388804302b4010464385a205443c5455d8aba190a449c4ed09e630a2448cf0d1a0109ee13d81e6911f0b44756488b85ce44b2444d1cb2661048e12b82c50245220626584c716590d961b28ced1d2633421b2c73906ca37cc0728d868ceb19d46db45c98b9237c2439c5d310d1213e3628b44908310e442040c98f42032241fce9315921bc466d45e58bca016a27bc4ed09ed20863e784a709251fbe16593ce8917122c91547cd81de2b420aece1101de36fa000c327004a00049604107887230ea012c32704be3f6c08387cd02ba009234fc5270d3e21ca3ecc3290e351e7e4108cee8f3717c430847818992132c5ad471d8e3a406c5f247478d7e314a083c1070fdd05a6763816927991cae3788cfc8e4f021c41f469fa2f64ad2259d37f0f6d12a627684b2843308640ca4365862e132c087424b91162c1a0bbc0bf01361a7c0fa8077083604d4a048133014211dc0bb93f904963a3c38f871306ca4dfc35f8d1886cb2d5c34d8bb084971afc62c4177826650241a6887f0b4a0d9c06284a91fae20d48358bd502e2306204dc69f013601dc0fa817700aa092c39381350e560d9455086bb15450d9602a84f31d1e1c7c389874706ca1aec68847478bca1e6c3cf472b82ee092c393834109e61a6c3ec87390e2247fc88d812116121aec395472780aa141489885df0b6e0f7434d8888849705dc09a84a70d7e0154263879f049620c4551424b8d361ce4125871082ef1afc09a817700aa22020bbc055094e04d4362872681371d1c34f81f500ee026c0bb8780871b0e345db478180aa04d4251c7cb0d7e0e362798aff0946342a0bbc13500aa502427987330fee128c278409b80aa0d04279831d069a14140bb91310506129c43f81350d66213c06285fb0bbe17a42f6860111123a3c05587230eb24b0c3e0838d01362f04447878091131b14444488f89e6)) (q (ReplayFast.packedGroup 6 0x163c12e41118222019403c87df018a435425480b1281204d407b872d0282057c5fd8b2310c22fe20afc71d020e14c45978b210ce22cb2083c7170e261c043ee81d7020e14320a0c0650646502405881350e5a03dc02987df21aa05040b9815f06dd05ce0508b3b16d22d9c16880ad0dc641ba0afc0b102be10e429e8861198d057e4308d5a8283050423b83671069050674791ff0fb61c7c389872d0282107c286414186260e3c2458e931a05044603290d5026612a403c832300a61f7c0589409026a03dc0a0811114ea299c539879914990506556886114a104460888a5b01e62962088c10d0222218454d4111839e1ce439d871102a247fc88d8a84821b218457b407980ca09ac03c864d021a044428181f722f61e8c2818249026a4b343d492bf05d6080c3628afd0f322c1a088c0790a9203f43268371018a03d41a081210e461d6438f871300ca04d407b87a927d21e8c9c7811104a205043428233256d050638f87131d264fa48ff87db161e123c125850c8223019407b87a30f520c4c38993e9022201fc0e78739271e1d2c5448151043a085c0f485df0aea05040b985a72262003c25284b102be1a142dc92b704b20f0a0afc26b107a15ac2b4410d80f201941e78549021a0dd40b0864b083607ac0b7851a821b01e42a480fd079e095c032864d069a0dc4062833b01ea048438f810d0f464adc1628eee821b152405f924908322a2207ac55b06e101e6032826b00f203d486a841b09520e8c0af83750be2092428182ef014e45ec96692bf0a360c1c175818110f2063c0d084cb040604349bf80850e261f7433687970f55043626580fd07ba1f0494883d9087e0b8438891ff247a1dbc08e846d0219080e9b984b1094a0dd432d85f11086045411791230816156410141a18f0a213c0a8914f228209dc887418f8f7622ac366878682bf019403c80f50746055486a84a9083609ac0af818f08660a9410c81a0854b10cc112c4cb08e5063e1ee848b1055057e1d18155018a435425488430f6e185c3c28433015a3a3c1a081cf0d3620d439191ff09721f0c03d87590fb6177c10b9131004605bc25284b10cb6045497b840b0f1e063c3cb82510c123e9436c41558f7622ac3ea85610f0d03d607a84f300f201940af837502c20554325841b0a3605bc0f5842b0f061dc4219821883d7095c19e82ae82bf03d427980fd00f201941a680c502be094492481eb1d1e0d04055871f23fe1c4c3ed8175086606543c1878504ae3bac95b417589660f720afc06501ea13cc03c815f02ea106c9ae85df03d63a3c1a080ab0e4647fc3ac87db25860f7410fc7810f2d07ae41686171056397438f871326fe06863628ccc82eb09ac152817508de20b20bac4cb09e63a3c24591ff110e0f720afc0f700c903d603287bb09de10cc03c88ab01ee08643c340b5839e02bc21987970fb61d4c10c8b2704622c7a03cc13500cb03d40af89190d96019456f8a5500f22b8426f887310d2105456e85b5101e2a4a03cc861099a0a9c86a8aca80cb09ac07a86cb02be15dc48c80a5100a161403c82a721aa19640938065016a35045b184cd1a5502d613580f50d96057c03c82a7014a20142c28659024e019448c8303017e15dc83392bf21aa066423a81eb0bbe0d640ba880310d602d42ab8565084e0e8491883d703421f6c91e81c122de1084644417584d605b40ba81a18cde14343cb849d1bfa12ac5ca407992320294402846b034202c426f88731e8a10540508078834315dc48c81a1114a2d8a0d0c91908d6227c05288050b0a11d42858225043e200c30e81a100dd087e235816d043d089648c866f08d615dc44f84ed014a177c402858508ea0f14196847f0baa05b411280b50a1a037c15587db0fc2155c2b280a720ce1d4c38092b10742093410d80d70726000c1ea819f1909087e33784f70a1a05d63ee87e10e261c041b285c9169a18ec5c9415f82ea435436580f501620a9c421815f14de2b84262886114aa0cbc29f883902da19520afc17521aa1b2c07a80b109520a9c421847504d6057c2f8937310c60f6c41c886d094a17342aa8307065e109c34e860d0cde087c2868629048e1f6c3ee91ff0e261d7c45b937f172a2cf444d855f1e19057e0ba90d50d9603d405884a9054e057c337821f070635044308b6287073a3c239871f02da10cc38983c519d64dfc5ca421f84d620943178c2682bf05d486a86cb01ea02c4153853f0e8605b49f1865502be2fc20bac6cb02ea29bc565833d04ae0b1423782a7017e05845498aa914de03f456f85af018a02cc38f8eef256d05d60ba86cb01ea087c15380bf02c2330c5f88d2b1a7e397438f87130f424dfc5b1933f0a7e16d42be87ff1a79087e36586f301ea09ac28583bd043e03d413586cb02ea0e0c43180c9080a131c1fa86750f2d0fd636580f504d605d41c1886301921014235933f0b6a0fd2202c46f10950fd621984c707b214343ed87dd23fe1e841fa879e819310cc6118be3098e1e64044850d16521f74064933e87072fc42378d2a82bf13b46118be30872131c18881cf011208642868b290fba057c99f417584221b2c2d586f301ea0e0c15380bf02ea14fc9b285d305ce019492888b90bbe3a3c1a0871f0e461c4c3ac92c3116d05d61c182a704221b2c2d580c501ea05b424293e308e609ac0ba88b88707) (q (ReplayFast.packedGroup 6 0x1c4438b91ff0e0214bc0fa81610836376c09086c51b01048612485f1021a0194966850305d6222c05382030db6035207ac0f5021a01940c581330242074412c85a5102a2a44533851d1535096603280f7151d074624087cf151d062ea04810d00ca129c0b0935d157e29ac55e883703e9048607a940903160784086864d00ca04842d287d903ea07445268a750f3229ca0e8c3410c9a07442e7844d04b20eac56842598a3a0d2a0e8d3e9023e22843e6412180ca04820c5c10d0c9a01943e7812194a62afc3cc8abc821b01942bb807681eb019408680f9025e07d42a4864d068203d409087250eb6043407c812f0a9203d403281f5068203dc3d181cf10fe2a242038217079e05bc201410d80ca20ca05fc08904b90196086818b00ca07443fe80bf08fe175420a8629267e137c365826283a30194086825900224e84044818b03a24cfc2da8065021a4e840f2c25d03c9061699f85c3065e091c0ce81850b3a071212ec4c70ffe0bfc3cb41d180ca043412c81d08293091c26f87690d3a112c31c86330b4605220e8c011098e063c0e893a084b3043403293a1031614fc0c784cb03a34dfc38987dd0f2e0792086c10d0ce6062e285806505ee01940c580bf026a04bc0e8418b80ca13c409a873304b21fdc0c581ea84b3090408641d18e661fdc26c870f0b6213c20c5c4330e1d0436032818b0be61b2c0e880bf09da062c086806504b211fc2ea8415078a18a499f84c309be0974136882717260aec3ed923d254e2e52136cb971be610fc388923d254e37f2131c0650d7e09765cf88271c1909660c58065043b142c17b41f78582060a0f5c4ed043107460c580650be601940c587fd0a160bdc08681d10a7e004434d86bf00ca04a43f641d1821a01940c587fd031e15840e880650fcd07963f381d18d8607420c7c8290d861f920c5c1eb03ca063c240813908fe02fc31480650316209c31f418f826a0794032818b00ca07940fb8251025e198c0f5832306c60cc4086818f0fa6153437341f780ca07940fb818f0fa61b8c0868439014207ac191826b261e22fc0a8866d000618248458681210507de35f8cce83cb07ac0c7810d03ca120409c847f0c5202fc276872d00ca07dc0978439281a10fc239853283cb07ac0f2818f021a04d4191805304a204bc1b183310142019412c87cb043a019434d808921360b1445e425980ca132c12c87c7087e1c448ff852f100109660e7808521363b0c13641e583d60c8c13581e50497093c341889683ef01943e588270d7e39320f2c135021a063c0f5832304d64c3c0f2812f03ed079603281e48467131c23941e583ca1f2c34d821d8d7e2d720f2c06503ca128a0fbc0a100ca1c7445788c105a2420a0f5c0650fa204d409781eb03ee0c7c05f805300ca136423785e083ef063c8aa810d00ca07dc26c87330ff614ba0f5c12f03d604320fbc06511760194135852f0e3e1c4c0fb86bb112a34220fbc52f0e3e1c4c9f9838c83d7019420484d90a5e1c7c38981eb0fee4dfc0f6c1350e6507ae032831f049e02fc96684190bc1075e0eb87050f2d063e09a818e82bf095c0af41a189da220a0c7d409021a019439987d1031e04bc26c418f80ca14bc38f87131d2622342658065091e10ec9b3410d80ca043409793a0821b019428593a3026a063c0d0806503ee201c08680bf27ea1afc57f8a6315461e64584410d826a0c8c03281eb03da043403292cd049e1afc53185e5162107ae24084df21fe07aa0fbc6bf156907b635f846f15b107ae03286bf15fe298c0f68aa281e74fd435f8aff14fe2ad40798b08821b043452c41a180ca063c28594092745063e03284f080f30cf40778078823b02b406a8fef023905ce8fb853082bf073c38c4141a3fe1f6c0ca4079897e125c08f406580f204bc03240318c0e180401840b589522cbc59080b516450446396847280f3019409a806500f250240b9815f01ee0504440811116622cbc5908b2d02c219c4591411180ca01e407b81732812050438e888102be14c408887130fba1e5c5fb8161188d04460328111028201e407b8173031e502438e888102be13340d08c47090a31120afc17300ca01e407b8141026a50240af81eb0ce62c8a0f5c71d110213b429887130fba1e5c2948c3a834314c43d8879682bf2204276815e831f2f842b08c1682e7019409a8079022205040d0817309e6019407b9409031e107c0f5816126ba2d845b48b670bbe02b43678e5c83d711dc5c586991771063e0d0817300ca03dc0329409031e1c4c3ee871123fe0c4c26581eb02c24d7424285df03ee39742668d6283ef34b41318d2e83d713cca0483670a1906860b98065034211bc3398b608343019407b9409034107a6461880e8343132c279846f0e4e14c438987dd0f2e143421c8dcc82e7019409a806501ee13cc747871f0e260194a048173031e107c0d08227098611ca0d0c4771069063e2658531087e4dfc7498477090a340a0b9c17309e611bc5c480f3170d05ce2798e8f0e3e1c4c265853108de1c9a0a0c0650c9a044403c9409026a050453a8a6d14e629342668a770902137c4058a668283019409a8141031e05cc099418f82c212145538a51099a2ab20b9c0650ce611bc553414180ca50240b98141026505ce032940904d64d7424285df09d216dc3df8ace828320bc88d87210ed6) (ReplayFast.packedGroup 6 0x1d2c0714077826a0044049853f00ed026e055884480f30044733407780ee04d40088079012704dc70a4079802204dc6158df715ca351488d87230e861c0431d8cf080ef004409b81351c0101b60ea834f07e6052c00cc24303aa0d3c1f98499031a00640a68206801f1c4c189938f027e003a032c32b0126488202ec1d506ae17c4121805c80ab02bc0c340258c5602bc0558c4a802302d402a80bd013e0194012807706aa01b404d8011031e01e43fe40bd8252009203bc47f0baa195c12185ee804b1b2c01240658d96019403b802580da009404d888e80f310e413c80a70a0e01e205ac06d00ca02fa02ac06d00a9027e04f806d8d960434012809b00ca300c53780b50b8a129c194889300da0dd42f88357107216346128499019101b603281f5013604340128c03016a129c15387cf14de171442484390b4a15c4449850d281a1f6c3ee806d0e860de2036c7a1004a026c537806518061f3c6138b2900da309205ac10d004a026c1e3407983d60a9a012c025016a01e421c80118136019428582f7017a171400840b5816a030c2e28079004a026c0328011098e03643fe847f0baa105408d8635267e12b4239812503e9036605a80f3267e16d406185c500f2009404d801101120792061c065004a02fe04d80bd8d96030a05ac025013f026c10e4079804a015604d93a0804b0194012847500f2105423f85d5078a1294261937303ea015404f80c10bda1abc2bf860b084e11ca04fc831020d0156032802500f21054252937303ea0d04261809b00aa0a9c2ea847f08ea027c2d280c1017a17b407786af023e15fc213860a80f3009404d80b50b8a01e4365816c80f303649b984a5004a02d4194923906ea11d4350858b0afe05842d280bf0f9e171432581190a1601e41c8869f0c0e0f54410407981360a9c07a80790d96337207ac09b054e13cc08c809b04321b2c45a40b5817e026c06c8161054e4dcc25283750c96009403280f5016a041c36d808901e60cbc99f88230b6a01e412e8d7c816b03d405f809b01b2058415385f1004a019429f811126fe1c448ff8ddb016a109c219886d1af902d6012853f022203d405a80be8223026c0328120817f026c06c8161054e0dd43258025013e17143e785a5017a0cf407780bf0aa2173a05fc0bd01de0cf405f40d9804a026c03281f501b205042e287cf0b4a05dc088852700f6055441a4111813604440aac43910961b2c428414180ca07d406c852f0e3e1c4c012809b01ea1a6c9bf81070a7e04863658b74820f026c032884c81eb026c03286cb19a10366012809b013e1f3c2d28177017a1b2c28e8ae0817f027c3e793e1023d02f604d86cb1595027e04d80650d962ae2012c1190136019435b8025064a027c2f8932d0455027e012809b038601940fa80bf0136070c29780650d6e13cc0a086131fc608cc372402580ca026c35b868d023202f41ba85f126e605841ab932d094a03cc1938117004a3e2c95580f5060a076c06c809e81eb0ac411e4025817a058404d80650d6e18f40799373094a0c9c08b83750c960d5c2f8868d03de0094193926b05f2097c130837d1e8a091c0b44025813603cc03286b70232041c01280f4820f026c365815c81eb01ec032809b0d6e070c21980ad01e613cc08c8f3504be057419b826881e7026ca0240bd8136070c05e80bf886618f205ec09b038601940fa852f23fe1f6c35b84f3017a184c19380bf00f60e9205fc09b106a070a05ec09b0386019411281f4816b13cc10c409b8136502405e80bf0f9e019407c80770ae204d40bb84ed03ea02d4403883b087214cc07d8219032a1f74400808708fe175412785950c5219fc0ab88bd1182160c3a38171089a0a5c16d9170817f02f405a8065025e22c205ec09b281202f43e780f9026a1cb403281f5016a02fc2ed8472817f02f407c809b0232502405a80f2817b02f404d9409016a019405f8241082a07d4261847308721afc6d140bf826a02d405f80bd0136019425d937f0e2247fc2978174817f01942b340bd816a019435f8ac8813702d403280bd013603e403b84d8813703d405f8065017a0c7438d81f50a5e47fc3ed809b02ee02d43fb824f0cfe199c2f081350e66132c0d0936713d61fbc20440f5817e019405e831d0e3607d40bb80b5091607b205fc0b509e102f605a80650e7d02d609a810d0242502407a8065017e129c3e7887f0b4a20543ec872d02ee07d405a80bd17ce1c740eb40b58e5a12a40aa80b52036041c44441558916107c08840bf821a019405f815501ee2f7a0aac0bf024201940aa81758ce607d20aac121281203d403286db0a5e47fc3ed84f308e6065438484a0817f04340908323281203d403280bf164a30246038561101e07d42da8856817f0484a0480f500ca1b6c19180bf02aa07d40b088391b3a2dec0f48da482ab02ac34d93e716ed02fe2798121281203d403286db064605540fa8839028e16d410c8b79017e2dda0aac48b0d362dda05ec52f01561c8c39091ff0eb21dac3ed879718ca338c07780bc824303d4086806502420c7443f80f9050603dc0fa8155018a14bc05583410e3e1c8c8ff87130e021f6c0ba84330366035c10f807b0a5e1c8c3ac8341015602140e7884f042e05bc0d181a70b12182487e412181ea019415b812101ee01943b9412180ca0434456808526fe))))) (q (q (q (ReplayFast.packedGroup 6 0x17400583f1090a12240238029005a43342ac84e50e1a025408b82e705d60bdc117820c805b00440808011090a498c3228f991f2e44cc82191ad05ee058405c918f0bfe06fc0de850f22ae45fc23e802d236500a6008804700160fc4244848502520174273832f0a4e0a6c3f1933f0a7e00a406d93830bee180c04c92dd0a1e013c046907b00a240b48c283b72311014600881211bd5013e2da807b250e0432023c01100160fc4244848500ba013c322926301ea1e3c023816105ed011e00892630c8a017400583f10172071c08091bf2266410c8ab82f7008e435484491b3076615bc1cd92ed00a103d600880f5020341ec86a82f681eb00448df9043235a0ee46f586c71c6d02e608d811c809f004400583f109121214094805d02021a2c273832f0a4e02e414d87e3267e14fc06d9383024e3e2c04c8621024a03d40b0804f04423e949d3404f8222498402740f58236094c07a902d23360442092c5b500f6072c12385fb0c0e4a1c287810d824a041c0868011059e451a092d3a3021a1b040088d771a3a2bd47d6412180221b0471c411d84a6463a08dc01110be363c1688c8c822300446f58cfb1b2a4df464d410d802238246a28c2b1bd637dc055843706ed041e0088ac5059e2b92082c0111bd60b3c6ca40f58022462c8a4911310be09cc6c7405d826a0172079c0111a8a36f47008e170a32323206cc01115622c6c53d83e31609017609b874305ee0174094832b00160fc408084590a0a435412185f10c3649cc7b0409180220aca02ecca1002201743a1812900160fc417b90d520f6036404886c7016b00446d78ddf1cca02d40c140ed80221b1c6ba40d98022435483d85051a8a363c70a8df7185636f40558685062a03f41a082571c020f642168f0d055a117c38f87210c961b543b58212812300443638c5a80bb004457287430545002e09a80018002002c09b80f500ed000600580750d261a2c094852700ba024412f800104b50246008800b026e04a408f826b01b2043202ec00b026e047c135807502021fe406c811a801704dc0054021815a048a005c011001601d40108d7f020a004456281010d8e1b046d78db1065e246429f822b26e630346cf8da719ae13ac0778089085a0472010c011001601d409a8d8f0d8e1b046d781111b61002e09a800b0d8e0082005c0210d260bdc00581290241002e00880210d2618b4572807508d6002c6788019191a0b440a8805d012200442478e011bd60e542cb884100c210c41df87750e890246322915680cb0c5426985bb01da0b8c356405d802233c49a990c5258e01746fb93c3096e1114249405d8b7602248614019848e0772005c0750be2040419581d50252214c29b824300320174132927f00ca002c8f78204804304a404880f300421b0409040218d8200443a1807515ca30ac008834519e23804786871f0e461d2c3af86df0fc614fc3148df701120084321886e81e7004440f409182520044083809101e6385c62e8d1d059e4f143ab40f3802203cc092801120f601d419780b902423df409f8beb0a7e20e461f87e3267e14b429080890c8e16d40c2885b17ad04fe00880b9065e20e41ba87e3267e14b4290864b0c8e16d49ad8f41030a339403d885b190103ce00880f318b6385468d8337059e1be43bb91ff269a3992088c4e7065e208a048c01100ea040419581d5022239ec62e87e30baa090c1cc854f08de0cfc0ad809100da3782092cddf08de316a090c0111b7a11bc6154111865601d4080822a820f004453d8b19163603cc2378ad481e70cbc273882300eb04dc03a407780220afa03ac01100ee01d444c8063156101d6094807700ea04d4079809b0187047c9d1409b8022451a03ac07700ea026c09a80c3026a004407981070222047e008806282370044088cb19021b1f3c586410780222b146bf8c0d20f6194c16b80bc813704d404d80770187030c07ac6c70193004417840c380223bd204dc07701ea03247f180c280eb01dc03a80e300222b146bf809b181901d603a807701ea1b1c09a80f281eb01dc07a8011018614fc15f40f58022335c5628c0d1b5e48ac29f87231b3e1c0431d8da680eb01dc03a80d900221a4c22a835301ea1b1c082c1351b1d03d6195825f24d64caa079c01115ca018c6c7407580ee01d406cc0d901c700440318a7b0a3a2b5206cc0111afe14746064075802201dc0648fe300e9032600887431b5d030e008807580ea0afa03bc12900ed00b60cf802c80d30e9c03440b5a6aa1dda03bc0770d8e04dc05a40bf8c9e221205ac1350169027e008809e816f004405b40b5802201dc9d2801100ee35146158ae5016a33c40088341015603f4342922b08de1c7c3918dbd256e1d641a98254816b004403b8d4515ca30ac19580b51c1232847a08df700f648ac9348722816b00446a28ae5185613e407e93990022133c226862d0f7a20442a3845b020a0f946508df680ef04dc00880bf016a01dc6ba801117fa1b042378d771a6a14fc6ae80c51ace10b40568228817f004405a8137156102d609b80b4817b0cd4793922a816b004403b8335061202d458c80bd18b502d603b80b500220cd405f87430a7e2fac61f933f011216d49a1874b0ef216ca05fc335061202f691591ff0eee433a05ac01100ee29ec3a18011153e0b3c00884bd1609027e2288ce48127) (ReplayFast.packedGroup 6 0x69c7f6837685b310ec1de4183a432060a165d37106ed0b1e184885d0ef60da20bec1e5010e07720a2c2c7072605140be42c787260b1c1db83a920a50b1e82583b123890ad65c88de71bd221846c2429b86660b1a13dc461114e384a10cc27b164204c410c427b84f62d3415a8b5b0d822d7414d8b490f9e16942538b55169614745ab429b84f62d34527833706120b3c14d835c856b09ec3638b4c85371ddc8ff934d16a509ee09d821880630924018427383ca04ac11241a583b60b2c1ed4031849e0f5c128823307b2047c0978899079e063c0628151015a00c40d290d90c0a3d3a0d2d01326a640540d2403180620f1c1ec82510466093c1eb812f079e063c05680c5023e16d42dd81a704e64f0c8628445201e01840884273849e0f5c1ec8251046604bc1e7818f015a047c44c8151022b03142b44031849e0f5c128823307b2047c44c8151022a05540c7836128124c3c01881a7085a000a0c0c7170e2a1d3c3b0827a822b04bc12783d707b20f3c08a81a728120f1c0c0871f0e262a6409a81a083030f64035818e822b022422e818e820f0d04055886524550326328832a818708cc05781b481270c7c12793768053030c0498029023e169404840598e260c3407d80851532126c14140298192116c02c86fb0126030c0648107005206042108019056a11b41f1830d015e09cc08a824d05b20764082843101aa04f403d807301bd09ce3a487110df602140e78a990de2079c08580d504e6109c14d86b10505016604980c321aa0a9c0648107005206042108019056a11b41f1833523fe1d4c91e922b069e0aac40280a5113e029c2ef85e92586086c0b5816f05520164082842304b911b61868087071e1c5c38086d308b70b3c0c343e3859e0a921a7c2cf0581045616782ac8193024c06180c9052e00a4109845b0236435417c8861067e0c4c1d583e30cb6197c236834f0f5a02c42f48713056e037c1c78a9907fe0acc12c807b022a093493a446d8126029422d434f8126030c06480290426116c15590d505f20d3c053829706260eac2ef85e9037a019c06f8423073a041415482b287c7024c402845a869f030c049834f21aa0a9a1a7c4f50379099e014813c81870f8c06483e30592047c1ed40938126030c13382cf04f10ad6167889884cf1b040494181859e07ba049c3ab0126047c08d40938756024c08f83e28127024c22d814b869e0604123938b056a099c9a584e10295116e22d813c81270eac0ba845b023e0a5c109818d012605d414b8313037a02bc27d85e3073a0acc1e282f6812706341a1821301f61a1c1d58259010a073c049875508bf07c40de445b8192026222cc4390779114613186c704b1113e0c6817106dd110e10e86b903d1110636383c2887b4b543e486888877084c35e820688731b1c1094433831a446c0de4409876e1022217c50f25a910ae055834123964914961401180224432212c01109691086008885e883f0044227441d8022219a11cc0110471010e0088042883300442e0440b80222a32204c0112759101e00885ea880b00449314403802240a21fac01125c50f96008915a87c7004483d43dd802224521edc01115a90f660088ab087af004466543cf80222ff21e3c0111ae90f0e0088e54877b00445e443ab80222b921d2c0111c810e6e0088afa87230044221438d802211021c1c0111a690df60088b8c86f300446bf4377802237421b8c0111b910dbe0088dbc86cf00446ef4365802237821abc0111c5d0d560088b0c8697004472443458022376219fc0111c110cc60088d6c865f0044737432b802239c2193c0111a290c160088c5485ff00445e142f98022383a178c01118690b860088b3285b7004461f42d78022306a160c01118190afe0088c2a8577004453d42b780223852159c0111bed0ac60088dea855f00444be42ad8022335a152c0111b3d0a8e0088ac4853700446d442978022363a141c0111b5d09e60088db084db004454f426580223392131c0111a3509860088bea84bb0044687425b8022341a12cc01119e108fe0088d12847b004463c4233802231ba114c01118cd08960088bd684430044640421f8022323210ec011197108660088b58842700445cd420780222f2a102c011174d07d60088bb283df00445be41ed80222efa0f5c01114bd07a60088cba83cb00445a141dd8022329a0edc011150d075e0088c9a83a3004421e41c7802239920e1c011177506fe0088dd4837b004470041b5802232ba0d9c011160906c60088b18834f00446ae41a180222dba0cac0111ae1063e0088d66831b00446a2418b802231220c3c0111b4d06160088c5a82ef004471b41758022385a0b6c01118b905a60088e5682bb004473d415780222c6a0aac0111aed05060088d1c827f004471c4125802238a208ec0111c41045e0088aee822300446a94101802233ea04ec3170fad009e90f823f004e01cc0a582670e5101b6360806c80e7174493a40278202009c174847b2716147a036c6c71c75009e23d8073047e0754013820700760272013c5b50ba2009c036406f8d1e1a44037410d8aee419a031c01100ba04dc031410180ba06c413081b481eb218461940b98d8e30da04cc137005102560088cf11c2a37dc3ce8d44811b00446c7862f1c11013e0088cf12652363a023c01110e900b600892f48053)) (q (ReplayFast.packedGroup 6 0x26e08f8013026a10640508323261e02243368379054a07bc18b812f05820cf494881868113047c11481dd003a04d40f28221047a04bc112833d0a9a06d2009c11f002608f4114841f044207741888089003a00c40e7833b0136042400584e7267e09cc1f882270b6a03f420b81e8813708a40e781dd0622088409781e506760894147838e8027047c06d801304a64a3c08f802d080e026c00e840a8137096412d821907ca3d9200ac2a5003a0ab2009c11f01b61a2c191824900624c3c022835f013606440c98013002a14b429581de81371064050809b20fe05c41be83771152099204dc09b02e2424c0d48ffa8137027c1bc400d80aa0364a0483e901b2015405a800d281204f204bc225269a06d2006d409023e0264271800d0aee105414c400d823e5024006809701320f141f28407005a0d743bc87130d8211ca028c1510135003604b9409023e101c04c85d310d212141f280b70cce00347cf8f9d078a00b424784b706ba45643bb819d00a2078c375841f00c2411204bd409023e101c04c85d306de0a7c43481750ca2121433380c9012e03ca14fd409052e0dbc12b8213080e0cfc40483c5009d032602784b722b102d602a80d9016a0a7c08f82c3012e091c2bb81292812067423b8425100618a406483030cce00a48c84303a81204a41618577012e067423b8425100618a40648247005212148129190819300a405b848501921bc420783610e260b7426040c981920d12016c02d04260c4c14b42c382520f1414cd4090052047c1618873014a20149b2880306c24e0c2ef861d060e18a414c835d0cd21de41818713014e10841b58265055a0864320823e8587047c014834308ee109407d831305860d743bc86c105e70554230814085870d0c1b781bd02ea063423e825904ae178c34393a8853f036402a80b5281211b20cec2590d8205020a3c47b053e0f3a05ac0d9023e02d406dc135013102d606c8055016a047c09e832304a219cc307836305e6067424085d5041611fc2cd814701b6492c2fa82fd223d067609e825101421064062906d213611ec0ce829f815e062a0cec383058a22620a4c2a7001604f205ac0d900aa04bc05a826b0132067415981bd0466084c043827d0e221c5c91e87a51daa16d44348175254e05240c6419d833a0906120848a848b1b0403c424183ee1b043bc871306d106760148577014a177c0ce837703ea0e940d384cd015e0d2c1b584df053e096a0cec0a50bda15dc284847504d6090403d8423065a175423f824d033a19aa120c24106fa06fc1c184d5085a02bc0b9424183ee09043bc842d0e264dc40e142418b0e07da05ac12f023e0a940c38297013207bc043937108ee1c5c2bb87010da6226202ac0d9048a015403bc0770505015601482b706ce02d40c286c1056e09ac04c83bd099a0cbc0fb815d091e071c0bb87770f8a48f443d83c7048213d402a40b584d602d2122c367025e061409a8077077a0a0c266846f065e090624282a0827304bc0c240d98362030600080c1025e04e42408241057607ac1aa83d901b20a8c1228e9281b30904097881501b1030613680c10fb204d40f5812f05760f64a04839b0e72091638891ff223606ca060c26d28120c8c1ed82a3026a07ac05083910182076c98782c3108d030607d831128120e6c191824504a20f6430781cf02ae1ce4343925e8003030404c80010266129c9d140c181824e8c20a84df06aa11fc31481eb07560f6c24b83df0c820a8a24bc41509be0d541ed881d099a0a8a060c02907b603041aa87cf0546095c9d1826d075607ac18680fb06661214153865326760aec2bb887310d20f6405083910b6a21dc7619356818307ac1d583db092e18a49d184750c820a8c060881907bd125e13683ab03d600a41ed833310061cc41cd448b8d820d9223ec1bd015e063220cc4230722096a06cc41901b111ee05580ad031d11de04d829688e7081c41f832a87bf1f3c253835501c60a9a03fc07f07bd11b608f826688c303ec1848085093510fe35c8140860b1ae403c427d823e10fc14b4233823e0d82075c52501d507b618286b921aa05b20c0c6b904f1044e8ff87771f25019608f8099003f21ec09e401d8052026400e829703de1cc419b8339066a0b0413c85771131007603280990052044c00e81e502a206042ec801f0779060604c8029022600740c0862f03d9019604c8029022600740f28151062201941de801f0e9a1d2c3b0877904fa0b7437c41818e9a1d040148113003a02640f28841091e081200fc0990052044c00e81e502a20c44044801f03ce16d416f861f0ef21d7c3c5862f03da137c993401d803a1cc419b8339066a08940f485770465044e04c821302264f7c3a8411383c2026402780890052084c26a811301ca0cfc10f8311003e079c2ec85b505c60adc26f8311264e09f49ef876282270c440c0811288bb08cc44c82cd03190fa608f809887230e441cd808b03d50e46044808503e900ce01983e9076e03441bd921d0721116e0368ded0d7237ba11dc59d047510ee8d491af075a40f21a1c43b031a0d0c0ba443b86720cd40aa4423810e022410c442191320684749833087c7043c268834a87270c340aa827906560cd49044369840e4dc40b44361852e084c1b784cd067d0b2e165837c821f0c349b8810f054a03941a5434f8566) (q (ReplayFast.packedGroup 6 0x187a087c131020b045c08f835b013208e408b80f9020a04843638177001a02c42e58356820b04843638177020203e40c8835b065a08e41848117023e10549b281050986137c39a810e83230cd419b81110aee0bc20c1c6a70d82116c9708ce882e3045c035812480db04fc0988e35030637bc61c817101f22bcc0c8806d01ee11bc0ca406d830637bc61c833715e638d40b880f9032201b464f8193059e06566cc85c508b5064e6f7830d066e04fc05e8d57048e064c8ff87770df2116c9708cfe83274024754406d82e203e4186813f05a601b497088030b8a0d7467f86291b321de404281510e961d7c3c54191861a0cdc71292911c59060e09d813e82e304dc09f416f82762b6a00bc0f915b62a5457580171555055e09b80f882a70c3419b92911a9a4dc438987790e2247fc186833706b648ac1ae82a7090e00a20a6c30d06b604747118d4b01561b04712850125c233dc0e7814d01ee43540cb82a70bbe041a0a6c3370592127c75240f9840a04ec5c880f90d822eaa08dc3fb050d03e607c8131165503e607c80f7090e12345d2851d174503e633c8b650a02065c2ef8ba102762e4425c86c7169e4b845d440f781ee36d409d837081ef2b3407c8b8506e204c460a80f71b861b1c6e583c5091a337c6e385cb0b8a35ea07bc371026e03da07cc13706e103de5668b85061a0cdc9488dc481e7011405a811a81df1a3417b40e381c600b60168383008a0f5c1ec8135031e068426b812f03420f3c4de91ca805b0f6409783cf005a0d3401890d5031e11ec0ca822d008a04d496683d703420ba454c88610e220cc491e87c5091e044415c839508e21e42071c6c70319036610e82d1050503260f7837d08de0b8205ac11f0001011609a812f063e093c96680f7008902ce09a800080a701140068693025e0bda022c04500a6081a022c0450127014c0b64045808a022e1b280538d720032022c3f50806000408f800d0d0a1a4c18d86b903020bdc12b862d060a3c34948871f02d21c4c3af86d515324d240e68141029e024a000c08b00021ae40ab400180a601141ed80b50192000415d834d0a0a03641ec887f036603140ed881b01663cda06cc0c900a60c7440b408b808a0032029c04501b207ac00080c9016a011415d83db0546014c12b8313067a03ec34286b902ae0d3428292490d66076c325865d0cb2022c1ff807b063e0584127814d07b2082c0e6853a81171c443b3875d02c20f62029c26d07b60a8c12b82bb067a03ec06081b10d0a1ae40ab816103660f64979911a808b02d486a815701920d1c00082bb03d61ae40d894090d160c8c1cd805303b60114071826d01161ce433f825f035a1c4401881cd0dae02cc0d940e3819202d486a81570d7206c419192d0811703240f580b521aa055c35c81b10646014c0ed82a305a250241cd826d01424c3c04540b5819207ac09980b502ae038c07782a310c21ae41aa81b109be0c8ca04805308ae0e6c05081db261e09b4168808b8116211a077c15701c619fc018831d0d7206c4a04824f073609b40e7873b029e4b02071c6b901b102d6064834d0266000415d81eb01de038c15182c505a20f6c0ed924904da03cc05a81b081e70b440ed82c507b60c4c07d8685003206cc1ec911b0682073c38f86d50e2609bc0e940e381920004071887f02de0692077c133000203cc15180ef01c71f3c1aa85a501c503be0648001057621fc0ed816f07b6376c32980ef0e421dac0a980f907b105be06481b303d606c418d8685069a000415d80fb0cfe0e8c018826d0682446c05981cf0e3e1c8c36a875904a903ce09980c900020aec0f5846f07b603cc1d1826d057604cc23783db108606c4316826b02de0f64018801906ea17c443c81db05de4ec20b7c1b3026621841aa82bb042202cc062848f022e4b541ca90f881e707ac00082bb08de02d41ed40c9827a0006000857701e5000609783ab07b20cd4064826d000207ac186802906ba1de438993a30122207405882a31d260d52064c12f274603241aa8001025e00a41d581eb0556029c2bb83d9066a073c7d687770ef21d4c38982171d2605bc91782a28193000409783ab01e602c40644001825e000404840f3825e4e8a064c6c7036102d605890d506aa2184099408983ca08f40da854d03b9017602380ad036a061c0a8825c80ab4d340e1402d8d720552006c05501b202d4006811f00260cb412580d900aa02d4006811f00260174016803b80760a5c18681ee80770c241898212805b02d406c8055001a047c009805d007600b41bb82b303ea0a94199885903120d2a016c0d9016a003402a811f0026017401d802d06f20a5c0f7937124320a6a016c0d900aa02d40068013023e017401d802d0486101c06480890486068410980c905360b1c3bb864b23fe084c0e1934d05c2201412040c986de0b2c1c18713016f1de407f409b8e7a05d2044c087071e1c5c38987010ef20a6c0c686d3037900ee203823d044207740f2821f03060e3a016c0b501b20154006811f080e004c02e85d5005a08242a7909b007e0e5c8c6918507de0d3a016c4070b3600b41cc819126dd00b6196803b272d004e08f80130112026c04c8407005a00540508419016e19b480a940326d502de12c826504b642e410c409b823e026c12d82ad026a0864132812f04c20cf404fc54d04b9) (ReplayFast.packedGroup 6 0x477a03bc0770276000203bc13b0063027c13580db04a20924127804300ee027c13580f7025e059401881a5062a041c06982e101560452083c24f025e03dc083826082cb4f0c9a98165218a11148338061028e403a07bc12f04a2093c114807701ee08920d2c25100ee06941278229013e04bc20e80f7806202ac0e7835f026a03dc35581e4834b04bc128824f013e10740a88107813e01dc0188043049e497412e8e8f0e3e1c4c408813904d6041c03d83ff01b60862083c315026a086426b8e93020e08fa09cc06102ae164a07bd1ff052a3a040f440d3810a0a1496f8a98813f04d403b8031049e02d40f782ad15321c448ff8187223604bc16040778086502403b824f00865024131831104a208740a8803104d60224142875123f61d248ff809f077a4ffc24a8e8f0271027e13580da8113021406d83bc808704bc09d8251049e06b409a80430062022421180a1049203140a39069028e031405080b5202641ac7fb81a320dd02260f288a90451010e1278135014206b41248251013e034c06280f7226a00c402182250682022207bc0f70846177c2fd860120ea41cc1f581a5085a2d045e9842b18c9034e04f813504a204ec0188043044a0f74044409f8276093c0d6813504a200c408f8047068202ac069819f0366086404f82ac8367073c0a8821703de3b2c3aa40d38062093c128811f008e02ac09a81ad0846034c37d86fd23fe1c4c88d8f5306be06c414a81cf04b906c61038739028106b609d83a50276047c06d81ad015e093c09d825b023e0a94188825103ba05440e7841903ea0a143a4875123fe1d4c8fd823103e21ecc1bb8169069604bc05890d505b648ac20d41ad827600c20d5c0ab01a610a437d84950b210696635842d18d9067618d83190431065603283c682430b8402a833723fe048202ac05505c1064e1d3859883230e9c1c64183874e0dea0bbc3a7254105c61d381d0802f0efc00b416f8772005a030c061002d059e21b801682af10c400b4153876e005a0a6c3b5002d05161d9801682870ec400b413f875e005a099c3ad002d04961d48016823b0eec00b41178b2e005a088d37104f903e61e880f8821f00bc20440ef8d1603ba03ac21100e901ce126807282130bd40dd4107888a0e02037c577045500160378004820b1ae470241018d821b1c73440a3854e028c20d40f9891a433207bc0f70dd22f3a07bc0ab015a31b207ac2b7057e0ffc989843281730b3c55b40a9815202e486e906e816702cc00b40eb872a005a073c6c7037900b601683c6817f02fc09940cd819a2c743608ae6819b1ae43638ae8818304c4097800d0d2621ea05cc0cf019a3ffa059c43b26f640e41d891a680b701ac14b82a70c9e0784349800d0002042402d833f01664fc40de848f0296005c1cf92c7043e013c07340b3854e1a4c006806b0002052c0de81e1003a013c15985d31ee212dc00b908f072a46948434051854e02640148001033a00742058425010a02cc13c817503d2016c028832b096e420a059c64f0d8242d402780eb02ce420a048c3d5028a005a035c11f000302cc9d1809100d616940004091818200060008135012101b61418151043901ae06d8000802f005c03680f500da005c0828ded017203e46f280f707fe1c448ff806d002e01ac6f782b10262308488d86791a7503de00b806d056203dc0358def06a611ac0828501017203e424682b504be05bc359808524d60c9467440f7802e01b415880f7091a379c28e8100820b005c03682b1091a005c0368de7020e04146c24107802e01b4158806b1bde06ac1a9835901ee308428e84871bd1041600b806d00d637bc05c80f9099a218407b90d51bd101ae00b806d056212340368017056201ac080c131184103d66f48487056101ae036801715b6046407a871f00d6379207ac06d002e379c05c80f915b6134415887132396060a036c13b022e02e407c806d010a0c5c07a871f0e260ffc1c781772812047207ac13b01ea075c09782f1022e040409f81251cba446c07b80190221040609d812f02e20bc207ac0f5027604bc1788239022e01b40828151017203e4042831707fe1c4438b91ff0e9e079c16f8100820b04ec0bb930300190406786812481eb04ec036823902a2045c05c80f9010a0c5c09782f100620d7c14281cf01561d248ff82951ea604fa05cc135017101ae00b806b184102e600b8137056101b60228100802f041409b8105090e005c0ca81a5002e0534082835b054e005c07c830d021e123405c80f5017a48ac16482d30d8e1c7c07b93211c62365c38981430e55005e07c819306b60a9c0368017020a06441e2844726ca171435886b50bbe04c407a8abb19a6041c60240f5861a0b3c43080f5017a2bb2036c191002e065408284470b8a1ac469188611a9d005e082815700da005c0a6c6c715e1005e0ca806d15560cd40828aeb02120d6c26d92e1152a005c39885b5059e48e41948aba80db0654082806d0d8e05340988c3080db06b407b830d032a1b04082937102a61c4c3bc81b103660cd41ae82cf090e04c403685a5180906ce0ca810502622fca0d8c195034a4dc438b8701010e1b4c3638e2a835b0b24199830d020a0d743bc871326e2123470e86c70de2388c9708cf6834b1b1c6aa4195820a19e40c84193890e04120c8c1050d82121c03641218eee)))) (q (q (ReplayFast.packedGroup 6 0x10b436382b2800b0014159401580ee00540068001008a047c050841921364c0c06c401580ee00043498045023e028420c8015214e123c322401b830e10b4152401580ee011420c80150d2a429200ac11f0d26114c2ae804680270054224804500ee006c0008445003e4c0c009401f802a11240228001088a01dc0358135025e1064050801f008f429c2478404803f1114224800108320284035801500ee006c21390c5000e0174023906d01aa0db406286fd0e26007c2f882ef06e9007e0d88168802b112402584490002111400a801f0566021c109401f8892111400a8391000a11242228001003600540be806b0076021c0f782cd003e0b840898054803f1124222800100360054035801f00a31b1c006401f82fa021c0f782cd083201ec00f83a1100a058c8c6820907de00fc8c2401f83de0b340e1803b040e0ce41ae8777247a4a9c0d0854f05b10056224806b00360004222801f004e00540ee801d0451009e12c801d05650056224806b088a006c000801f002a0b34222801f0142426c224813d0c02029400d806b0912014200fc44900d6006c0008445084e007c013802f0426070c0fa81ef0342012636986e101fd00be0358001005e0acc14b847d09aa05ca017c06b00760004024870101aa029c0a38057005e1de43898111074a02bc0d3402f805e0d7430f845d0da6061a02bc2ab0685012638b877d022200be15280ff034d009e224800100d6090c0ea801b112e019200fc06b0076000421381dd047a087c0f2838f09aa1c440b991ff014e030c04b81d504860aac44b854280371124222801b005e015c00f8693001a0a4c0148001083202842d1819b23d6426c857813d0c02181c1d090b321620d0c83e85a70ada10942a081930fe61fc436887e90b7a16fc96b8731004d007e017801b089200042228029003e012404a401f8892015c017801e80af00bc224804b87d20002024c45101da3eb43bc877d0e961c0402480bb088101261e1863b038d00be03b802f060201dc00d84450142112400084190b460122017c0770036168c2248001088a00bc05084190093428c340909a805f00bc03b93aa805f04d402480770036168c0cd844900021114050841921460bf408f8ffd039642243c7909f213a012c0178664809311240298349064205fa00dc449008a006a013c2b3037a026c0c6401b8892006c0068693049a168c01380630392066417b4027804e112400d800d0d26093422280f100de0bda013c24d0b46009c0248449000200a40384049849a08040e540278892006c006869300c6009c05282f6804f006c206824d0c91006e12685a3088a1124013806300ae006c039815b020e01240e2401b8892006c196806300be015a00dc445089203cc013801b00ae041c06f929901ee01ac37b841481ef03cc02b8445004e006c07b81078a42148c15585f481ef03cc02b844900bf037c17b4057849a168c224860d014a175417b401b888a03cc0138351049a03c42d1801b20ce017c30685c70ba2015c14583f302b1017e833801b049a17e402b805e81bf17a406f40f38892018e0008063027903a621f826281c3059c0ab83a4819301ac06482ff02c2014a06ec21310c20cfa069c00b07e1033e827812520ad02ae8e891dd0266417a047d055024a4172040c70b0bd2065a03fc1110e22493c91e85df1e6206f2016c02d113101a64f68000806703440678fbf021500be2a2856f057a1fd40c94007800e45243409140800f001c80c402b81d6106a003c033011e4514017800307a604cc8a1910f2282001c015914f051a09dc06d81ee80570f4c2338080800f00bc001808f228a0f4c0999143266a001c1fe8209221e446406e9141006600ac840804b00d201fc040c06b0c8a0e24014407fa282443c8a7828d04ee0ab4042800080d3450422a8467229e0a3413b82af01d20ab403f8706800f023c8a2802f00060f4c0999143221e446406e9141006600ac99a9081009643341e0845508ca118c9eb914f01b609dc15781ef054a03a404080068067034c017c08f228a050c1e891430b4602ac8688033210203dc083811f021e00bc8a6841101c21e4c3dc817107c2036c05080f3228100be04791450286168c1e8914301564344017804b0a2617dc89c914b0a960f9c0c1878d0dda01a40d19140821f15cc2bd914d0a2644e207bc10f01ee452c2b986a480670344019851701ed041e04791450922050a07bc143021e452c2fb914d0822064494980e08157050c02580cf0826043c0c8914b0f6a17dc945914d0ae605da047c3cb2032023c001815301564c6c8a1400980121c32047c515011d02ae1e580aa81a7145400140aba49a0702047c0d321a2023c05540d38b020f2c14840ab800640640678000811f0f2c2c083c90bfa4534868808f249a45442179139046e1aa410a8154800b034c1ad86c10d8e00140b483c3001a01ac3a190d501620a940fa82a710c20d2a002c13125c21b1c57e8c41026e0c3c3608e590cf2357c05583351c8603149a691ff0eee18941ae8ca905920b3c3408677049a374c6d086ef21ea43bc1a988430cb60a2412f800481a7096c54b80f70eee47fc3608d0b0cf233140698335112103de12d86c11a1619e4662833501ee0d7409b880c81ef1b1c68486c11a160b241678ce10b4a3352069c13117c9027e83191e70286) (ReplayFast.packedGroup 6 0x226200bc071025e000403982f70f9e137c20a8017011a019c9b680030d8209640278085090a001c02d8252811b005c17b807309be10543e784770d82052c1a1818d04b2073c00081290006021407d83110d0e02343aa87130e964adc138809c811b09640e7845f0001005e17b800100e6137c20a87cf005205d40a081290006005c0a58343011a130200bc00109be10543e781e900ca121424782a7022e018403c81b702ae03ac3a28775002d0236179827880ff00c49814073825e01be035800b0132014c03580010132000c005806f005211dc039833f02ea06340468e93081e1c44171875308bd01ce005806b013201bc01480030d820e4a037c06b0132000c01a800b029601bc0398279065607a47498859059a1c5416e876104fd01ce360806f806a052c035809900060a5c19f8e930e2a1d84001833f00d60a5c072800b02ea00ec014808d05021ae40a7804f07320ada01ac06b04cd002e01a808f00260004005869300e601bc03b806b01a6000c202864500fe46842f886110b6a11e40689036806b01cc0378148801700d4006800b0e860174008400b801a002c01a83a3056d00d604a800d001601cc01a832f08360adc226807703721014141829d00d304d4001403586a6210c000806f08ea042443685f1018a025c04d85cd024e17ec0b586b3095e00d41f992a300d1026e30a933f0062004204bc5ff0bee4cfc9818010812b004c047c0730925002e006807306b6004400582a680e701cc86a800c80e701ac34980730a0a4dcc03b8645080a01bc03fc001018a051c8794073a1aa036c363836080e304bc0008067000901be0358001025e0264008800d0d8e08ca033c12d00d604ac04c4065828207a40a8827880c704dc03580da80bf017c8ca4025804a1b1c2d5405fa06604cc8cc405980be01640a9814d207d017e8d4903d02de46da02cd039023a46aa02bc5c50d624d9440185d308ea21c2023c04723b6417409991ce80974e0c96e4047808e471c0a1904c808f054c047403fa37641140a191b480230004002d28f002200a401f8003005e006c070805f03c2012c0024011800200a40358003007e0c349478057008e017c0ab80590ef20d7400890d5014a227c15480de80b3000c01f800100d600a49478057008e017c213805902ae1c4c7498063091e08fa031c713000201ac01f800308c22a6421080b1032901661568899015e3eb41b587790bbe21b402c405f800600fc000806b0052011c02f82ad1132021405787031f59017e0008029000600fc186805f06ba0cd41eb80ed0b9602c4198405f800600fc000806b0052011c3bb87790efa47fc3898701269a3a4c02f823f0d8e02c4131405f800200fc001808508c2035495d83ce808f063c12e8047030d015e09e805700be07649a083a1100a19840b5806701220e1c249405f83b2000401488050cc2196c0b58067054e017c8c3902d01d601840da405f847616b202bc1d9100a19840b58067055100fe0008029000600fc947818d027a435417c8353037a1424052889f00fe037c15982ed01d6461a01fc77f0c0217fc2fd85e90bbe0d4c000928f08fa435417c81bd09ea01ac14b803b000603741ce80b1056600fc359880525ee01ec07a403f81620adc23e81bd21aa05ac11a838700f603d41b9889f07aa055a001c057084a018c284805700be0df41558001023e019410c8213032e043422c80df078a11fc017803f255e1594039800280cb019403581ee80cb01bc0d0805f06fa01940e190d505fe015c1098001015e01c417080a5005221f2038c001061600a405e406f80ca070c02b82130aee0b8416783370e5e0002032c0570849018e02b813c80bf0a4c006843900af0004097805f00ae032202fc05f025e0b8202fc05706fa068419d811f03de095c07e800d0d0a011410c92b70e3e39740e1405780ba04bc1de804500ee02d40f786930d72081c02b83750be20bbc00c885503c9015e00082e10d72081c0e180ad043201dc05a81ef0c5a0684062827503ea015c96690e705d61a0433b822f21de43d42d0816a80af086405a81ef03ca054402b405d80ee4c0a02bc007202a43149b49037035e468a02ac08504d101268cf86952339011e7d684610ef1010e159842d037900fe0e1842d03e900be009844a803f10640508043025e051c29a401d81c2428200dc001003a0054035802f0036007a017c015003a000408887130ef201ac01d802f085a06f40fb81bf23d6063c19a802906b900be00e8015003f0004043801300524624856824d0141007601482b300020054035801d23d6069c19a830d06ba1de4389848f07c5007602882b2802b00540148001002601ac00f8047003a087c1098027010e0154017401d80d60054000801f008e00740148013009607940f782190242000c21c803f03ca07bc00e82190026012402ac243231101261de81c30342012400985d5227d000e00181ef0386079402a8425034203fc05787770efa1d4c38080d7033e3a8410d4055873221ea025c06b007600041c78087231242b409e87130142166c0fe81ff03f21de412192b300ae0d72023c2b3054a07d400285cb091e0d2a00fc06b0002007c205842d048a06f200fc01b003e011c00e842d037a070c0da825d038e4dc44318713016e063a023c00d056607d41e180050b9602c41a5401f81ce)) (q (ReplayFast.packedGroup 6 0x5400b800927d64694003400580020014006801700324f4c3ca801525aa1914008800f00520fec29c920522f6010408d88b3002602fc33b80a88027033401881570195001600a8019002e0004006940926ca171429f82e905ce4e0c96a8795001e0ae400280b30cee00ba002d3830f2a4b5429c920522f6001401f80a9017d0016902917b0a720a9c9c1879525aa004c4f6801b04f60014065804b02ae091c6128dfd1b7216ac422401b85920b3c3608d8280270b5416480b88003003400b8019002a0084000801b002a0064014864507f614e4902856300821d9408d82e7003d0006006800f0022018c4018019002a005c0118021003a03140148035175e00f4009855900020fec14680248053024405980370cfa00a40234025804a02a456084e901d646ca012c0c50cfa009401682cf05a90096012802a806b00d4340867d013d00de04880b30cfa19dc2d080470eca00ba00dc013001a4d94401805705ce14e400d876d012100d601a8037235e04748d84037828a050c8db4005800a47a4832814323c100d681e903b027e40fa00dc05f003604940a99030803740bc0a191928013005c00c801b073e148400440338032005c1c54031820204147014005800a415c08e91dc805f02ac067815302864722016cac70d8e2ae2015d077220e03448084029a7a64b72000c0810001009e07c80008047028c0004021841e000200fc7eb0001007633c800080374ed40004019891a000200bc48700010056248800080271404000401182760002007c131000100362238000801714440004007800e002c82f814d20c9002e0b7815323d1001e8e9904f023a4742002c13f028a417a001c515000300040318005000e003c0014007801600a401086b902d9000e001801b001a47ac0068003000a002c0138017023e00c400a93c3000e019435c806d04c5003600180270022006c002803102ae007c21a802b2331002e00180290036005c00280310a0645ec00592bf00324b341758203083200bc00a801c801704d400240038052006c08f800500620034349800305820b5c162862d001617c401182ef000a00c48c7400b8052024c001c00300c6014a001c005001e003434980110052006c1a48017023e00c400585f1004644c49ae86111e8a3a34258841b0bba018c001836305d6222c009927d02ad0046019802d002100ce0068027038d00b600b825d010a0014014818b001e047c0c3801b006218b435c847900f216d43cd4029825e001200dc005025e006c06281470316047c0108693000a00c4160862d21e6191400b8261026a00dc0018373091e055a010c00d0526009c01a401b823203140028031001e11ec876801b001a1a4c00b811f005a00840058029055a099412e812302ae120c1934029800a00841a6800d039e0a543888a99002100861a0800d0d261a1407e8017023e022c27f80e903020b94747401b80c600a403d80050062003c01086150232009c062847b002e047c00193f1259a43b4183801b006643a40a9848f0dfe168c0058f6d088500ce002803100ce0f440a190ea80530014018800f02320fb2010c119018a00140078031004e00844f6402780fe0012010c11f02f201ec08c80c508f600140078017006204d496690e721da001c00180a1060e0f8420090e90072154c00d81a902a6060c01687890f1a0d043dc822302e205ec27e803280374ecc0d583c6802f0114002c11f013204f404c80170036014c00686930d0a0dbc002803b000601bc43d805b08fa06f419d805500420acc02183f68043093405285e9100a0d64349848f0bae12147a292bd041a227c02480eb054d0016002801b809e099a002c027000a006c04c80528037009c04c821f000a006c2eb802901de0a5c1b7800d0c5a1a4c0ec933700b6113c09e8103100a02940cc83590b524d7c2c293bb22fe07cc1d0886a8037000c006821f0566021c00d806102ce008200dc01b0005001604c806f000a05d435c8189056d009e04c8027027a013e00b8050804f0264037804f004e12dc0038253027a005c0604055801a135c14b836f031a057c12c4035830a005c1b34021870a0ffa00fc46b003e121c0318017027a017400781ed0309007e243801f002e00d200fc01f027612141a3806b00ba01dc2029279206e46849268143233d007e2438485000201bc018806b26061912007c00f084e0004017940900d6011400f802100f20504056921100d100de000808500210086213800f000200bca04806b0d72007e02281c702ba098c056808906d900460318002801f003c33c806b0022003434980010232109c06d8003027a09240228161083611a4009c679001a0bec053921104ba0ab401082648023003c33c802f0be2046403580db0022092496682eb1116080a007c5150002047c06d800f0026023c0008119084e000c39b8045003e01dc23d80c500aa13748748ee924220fe41eb825d24ba07ec09c83cd045203ac21e90ea801f004c0478119001e0114038813c801f004c0478427005e0f8402a8685000211ec22a80fd00e2000c0ce84d72422047c1b9825d07ae0ab492e808300fa0d0488d85930e3e031c3898811001e074c3c6803706fe152c34b4071890a034a02ac00108f6004c0478427001a02c486a8263078e0a84116834100ea015400140678af222ca02dc3c701c6) (q (ReplayFast.packedGroup 2 0x9c9f580290166155433b867d005e011c2bf92670c3a1a8a003c0150066016433b8006800b01348668034800300040018015002e0014401800f00124fac006867700b1003e00b8011054e000c00a800f019a00c40ab80eb23b5003e00780150032000c01a8029175e45ec01e83fb051a2b0433e80a8801b) (ReplayFast.packedGroup 0 0x1700320054001800b0002002400291a5000d001600280908013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34248 : (runProg 6 (evenMask 217) (s34248,get4 s34248 0) p34248).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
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
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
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
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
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
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [12] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6523 := (m.poolC false [27, 57] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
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
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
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
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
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
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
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
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h24 h60 h64 h72 h76 h80 h103 h108 h120 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34248 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3824,(R Z6723 u68 68),(R u1 Z3 1)⟩,⟨Z1138,Z4614,Z1138,Z1138⟩,⟨Z1969,Z5234,Z1969,Z1969⟩,⟨(R u120 Z2876 120),(R Z5727 u103 103),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z256,Z4128,(R Z6947 u24 24),Z256⟩,⟨Z1333,(R Z4789 u72 72),Z1333,Z1333⟩,⟨(R u108 Z2269 108),Z5358,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z5954 u68 68),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4266,(R Z7125 u92 92),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1497 93),(R (R Z4876 u72 72) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2411 109),(R Z5473 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3395,(R (R Z6186 u24 24) u74 74),Z3395,Z3395⟩⟩,⟨⟨Z967,Z4451,Z7618,Z967⟩,⟨Z1749,Z5126,Z1749,Z1749⟩,⟨(R u113 Z2604 113),Z5596,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3619,(R Z6496 u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R Z6800 u68 68),(R u65 Z31 65)⟩,⟨Z1175,(R Z4647 u103 103),Z1175,Z1175⟩,⟨Z2001,Z5258,Z2001,Z2001⟩,⟨(R u113 Z2928 113),Z5756,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z297 u72 72),Z4155,(R Z6974 u24 24),(R Z297 u72 72)⟩,⟨Z1377,(R Z4811 u72 72),Z1377,Z1377⟩,⟨(R u45 Z2306 45),(R Z5382 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3207 u128 128),(R Z5998 u68 68),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4314,(R Z7323 u75 75),(R Z748 u16 16)⟩,⟨(R u93 Z1529 93),Z5058,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2506 113),Z5510,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3463,(R Z6256 u75 75),Z3463,Z3463⟩⟩,⟨⟨Z993,Z4510,(R Z7664 u24 24),Z993⟩,⟨(R Z1814 u103 103),(R Z5149 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 Z2667 120),Z5623,(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3672,(R Z6528 u92 92),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R Z4000 u72 72),(R (R Z6834 u68 68) u92 92),(R (R Z87 u68 68) u74 74)⟩,⟨Z1229,Z4706,Z1229,Z1229⟩,⟨(R Z2055 u56 56),Z5283,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z2993 u124 124),(R Z5791 u103 103),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4192,Z7024,(R (R Z348 u72 72) u103 103)⟩,⟨Z1414,(R Z4831 u72 72),Z1414,Z1414⟩,⟨(R u109 Z2328 109),Z5419,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 (R u60 Z3271 60) 64),(R Z6054 u24 24),(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4352,(R (R Z7501 u24 24) u92 92),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1567 29),(R Z5080 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2523 49),Z5535,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3510,(R Z6402 u24 24),Z3510,Z3510⟩⟩,⟨⟨(R (R Z1036 u68 68) u92 92),Z4535,(R Z7725 u92 92),(R (R Z1036 u68 68) u92 92)⟩,⟨Z1845,Z5176,Z1845,Z1845⟩,⟨(R Z2757 u56 56),Z5662,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3712,Z6584,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4020 u72 72) u103 103),(R Z6869 u68 68),Z160⟩,⟨(R u93 Z1286 93),(R Z4766 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2161,Z5317,Z2161,Z2161⟩,⟨Z3044,(R Z5826 u103 103),Z3044,Z3044⟩⟩,⟨⟨Z466,Z4227,Z7099,Z466⟩,⟨(R u29 Z1476 29),(R Z4852 u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2362 109),Z5445,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3337,Z6116,Z3337,Z3337⟩⟩,⟨⟨Z926,Z4402,Z7541,Z926⟩,⟨(R u80 Z1646 80),Z5103,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2555 113),Z5558,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3566,(R Z6454 u24 24),Z3566,Z3566⟩⟩,⟨⟨Z1095,Z4572,Z7785,Z1095⟩,⟨Z1924,Z5210,Z1924,Z1924⟩,⟨Z2803,Z5701,Z2803,Z2803⟩,⟨Z3761,Z6668,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R (R Z6737 u68 68) u92 92),(R u65 Z19 65)⟩,⟨Z1144,Z4619,Z1144,Z1144⟩,⟨Z1974,(R Z5239 u103 103),Z1974,Z1974⟩,⟨(R u120 Z2885 120),Z5733,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z263,Z4134,Z6951,Z263⟩,⟨(R Z1355 u92 92),(R Z4797 u72 72),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z5365 u103 103),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z5964 u68 68) u74 74),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z671,Z4276,Z7150,Z671⟩,⟨(R u29 Z1501 29),(R (R Z4882 u72 72) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2424 109),Z5479,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3413,(R Z6200 u74 74),Z3413,Z3413⟩⟩,⟨⟨Z971,Z4467,(R (R Z7635 u24 24) u92 92),Z971⟩,⟨Z1759,(R Z5130 u103 103),Z1759,Z1759⟩,⟨(R u113 Z2614 113),(R Z5600 u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3635,(R Z6504 u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3982 u72 72),(R Z6812 u68 68),(R u1 Z36 1)⟩,⟨Z1182,Z4656,Z1182,Z1182⟩,⟨Z2031,Z5262,Z2031,Z2031⟩,⟨Z2946,(R Z5763 u103 103),Z2946,Z2946⟩⟩,⟨⟨Z302,Z4163,(R Z6982 u92 92),Z302⟩,⟨Z1383,(R Z4815 u72 72),Z1383,Z1383⟩,⟨(R u109 Z2315 109),Z5388,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3216 64),(R Z6010 u68 68),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4327,(R Z7330 u75 75),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1533 93),Z5062,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2510 113),Z5520,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3488,(R Z6276 u75 75),Z3488,Z3488⟩⟩,⟨⟨Z1003,Z4518,(R Z7689 u92 92),Z1003⟩,⟨Z1819,Z5155,Z1819,Z1819⟩,⟨(R u49 Z2694 49),Z5633,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3679,Z6546,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4006 u72 72),(R Z6840 u68 68),(R u1 Z91 1)⟩,⟨(R u120 Z1236 120),Z4731,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u120 Z2073 120),(R Z5287 u103 103),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z2998 u124 124),Z5797,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z352 u103 103),Z4200,(R Z7055 u75 75),(R Z352 u103 103)⟩,⟨(R u60 Z1420 60),(R Z4837 u72 72),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2332 45),Z5425,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3280 64),(R Z6060 u92 92),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4367,(R Z7506 u24 24),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),Z5089,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2527 49),Z5541,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3527,Z6412,Z3527,Z3527⟩⟩,⟨⟨(R (R Z1040 u68 68) u92 92),Z4548,Z7739,(R (R Z1040 u68 68) u92 92)⟩,⟨Z1850,Z5185,Z1850,Z1850⟩,⟨Z2769,Z5667,Z2769,Z2769⟩,⟨Z3719,Z6606,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4031 u72 72),Z6887,(R Z165 u12 12)⟩,⟨Z1304,(R Z4770 u72 72),Z1304,Z1304⟩,⟨(R Z2187 u74 74),Z5326,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z3049 u124 124),(R Z5837 u103 103),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z483 u12 12),Z4235,(R Z7108 u24 24),(R Z483 u12 12)⟩,⟨(R u93 Z1485 93),(R Z4858 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2381,Z5454,Z2381,Z2381⟩,⟨Z3352,(R Z6122 u24 24),Z3352,Z3352⟩⟩,⟨⟨Z932,Z4415,Z7559,Z932⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5107 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2574,(R Z5564 u103 103),Z2574,Z2574⟩,⟨Z3574,(R Z6462 u24 24),Z3574,Z3574⟩⟩,⟨⟨(R Z1117 u24 24),Z4588,Z7806,(R Z1117 u24 24)⟩,⟨Z1937,Z5216,Z1937,Z1937⟩,⟨(R u120 Z2815 120),Z5711,(R u120 Z2815 120),(R u120 Z2815 120)⟩,⟨Z3765,Z6680,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R Z6745 u68 68),(R u65 Z23 65)⟩,⟨Z1148,(R Z4627 u103 103),Z1148,Z1148⟩,⟨Z1983,Z5246,Z1983,Z1983⟩,⟨(R (R u120 Z2890 120) u128 128),Z5741,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z281,Z4142,(R Z6959 u24 24),Z281⟩,⟨(R (R Z1359 u74 74) u92 92),(R Z4801 u72 72),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5372,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z5980 u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z695 u16 16),Z4286,(R Z7207 u74 74),(R Z695 u16 16)⟩,⟨(R u29 Z1505 29),(R Z4888 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z5486 u103 103),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3451,(R Z6214 u74 74),Z3451,Z3451⟩⟩,⟨⟨Z983,Z4476,(R (R Z7641 u24 24) u92 92),Z983⟩,⟨Z1763,Z5138,Z1763,Z1763⟩,⟨Z2626,Z5606,Z2626,Z2626⟩,⟨Z3644,(R Z6516 u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3990 u72 72),(R (R Z6820 u24 24) u68 68),(R u1 Z41 1)⟩,⟨Z1193,Z4675,Z1193,Z1193⟩,⟨Z2037,Z5268,Z2037,Z2037⟩,⟨Z2965,Z5772,Z2965,Z2965⟩⟩,⟨⟨Z314,Z4172,(R Z6987 u92 92),Z314⟩,⟨Z1401,(R Z4821 u72 72),Z1401,Z1401⟩,⟨(R u109 Z2319 109),(R Z5395 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3259 u128 128),(R Z6020 u68 68),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4334,(R (R Z7344 u75 75) u92 92),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1553,Z5067,Z1553,Z1553⟩,⟨(R u113 Z2514 113),Z5525,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3495,Z6350,Z3495,Z3495⟩⟩,⟨⟨(R Z1010 u24 24),(R Z4523 u103 103),(R Z7699 u92 92),(R Z1010 u24 24)⟩,⟨Z1825,Z5159,Z1825,Z1825⟩,⟨(R u113 Z2720 113),Z5646,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3684,Z6556,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4010 u72 72),(R Z6848 u68 68),(R u1 Z102 1)⟩,⟨(R u120 Z1245 120),(R Z4754 u72 72),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u109 Z2115 109),Z5293,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z3006 60),Z5805,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z366,Z4210,(R Z7083 u24 24),Z366⟩,⟨(R u60 Z1428 60),(R (R Z4841 u72 72) u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2336 45),Z5432,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3319,Z6070,Z3319,Z3319⟩⟩,⟨⟨Z894,Z4379,(R Z7510 u24 24),Z894⟩,⟨(R u93 Z1591 93),Z5093,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2531 49),Z5545,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3533,Z6428,Z3533,Z3533⟩⟩,⟨⟨(R u29 Z1057 29),Z4554,Z7746,(R u29 Z1057 29)⟩,⟨(R u108 Z1858 108),Z5197,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u120 Z2773 120),Z5675,(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3737,Z6616,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z218,(R Z4044 u72 72),Z6892,Z218⟩,⟨Z1315,(R Z4774 u72 72),Z1315,Z1315⟩,⟨(R Z2210 u44 44),Z5339,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u60 Z3054 60),Z5846,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z533 u12 12),Z4250,(R Z7113 u24 24),(R Z533 u12 12)⟩,⟨(R u93 Z1489 93),(R Z4866 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2385 45),Z5459,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3373,(R Z6128 u92 92),Z3373,Z3373⟩⟩,⟨⟨Z941,Z4427,(R Z7573 u24 24),Z941⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5113,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2579 49),Z5572,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3594,(R Z6474 u24 24),Z3594,Z3594⟩⟩,⟨⟨Z1122,(R Z4592 u103 103),Z7846,Z1122⟩,⟨Z1945,Z5224,Z1945,Z1945⟩,⟨(R u120 Z2822 120),(R Z5717 u103 103),(R u120 Z2822 120),(R u120 Z2822 120)⟩,⟨Z3793,Z6684,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3879,(R (R Z6794 u24 24) u68 68),(R u65 Z27 65)⟩,⟨(R Z1170 u24 24),(R Z4642 u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1994,Z5252,Z1994,Z1994⟩,⟨(R u49 Z2895 49),Z5752,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z293,Z4148,Z6967,Z293⟩,⟨Z1368,(R (R Z4805 u72 72) u103 103),Z1368,Z1368⟩,⟨(R u45 Z2299 45),Z5376,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3202,(R (R Z5988 u68 68) u92 92),Z3202,Z3202⟩⟩,⟨⟨Z724,Z4295,(R (R Z7308 u24 24) u75 75),Z724⟩,⟨(R u29 Z1509 29),(R Z4896 u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2493 49),Z5498,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3456,(R Z6228 u74 74),Z3456,Z3456⟩⟩,⟨⟨Z988,Z4494,(R Z7652 u24 24),Z988⟩,⟨Z1788,Z5142,Z1788,Z1788⟩,⟨(R Z2651 u56 56),Z5616,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3651,(R Z6523 u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3995 u72 72),(R (R Z6829 u68 68) u92 92),(R u1 Z45 1)⟩,⟨Z1198,Z4691,Z1198,Z1198⟩,⟨Z2045,Z5276,Z2045,Z2045⟩,⟨Z2989,Z5782,Z2989,Z2989⟩⟩,⟨⟨Z323,Z4186,Z7003,Z323⟩,⟨(R (R Z1409 u75 75) u92 92),(R Z4827 u72 72),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u109 Z2323 109),Z5410,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 (R u60 Z3265 60) 64),Z6032,(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨(R u80 Z819 80),Z4344,(R Z7489 u24 24),(R u80 Z819 80)⟩,⟨(R u29 Z1557 29),Z5073,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2518 113),Z5531,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3501,(R Z6360 u92 92),Z3501,Z3501⟩⟩,⟨⟨Z1016,Z4531,(R Z7707 u92 92),Z1016⟩,⟨Z1834,(R Z5166 u103 103),Z1834,Z1834⟩,⟨Z2752,(R Z5655 u103 103),Z2752,Z2752⟩,⟨Z3691,Z6572,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4015 u72 72),(R Z6857 u68 68),(R u65 Z127 65)⟩,⟨(R u29 Z1261 29),(R Z4759 u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2156,Z5302,Z2156,Z2156⟩,⟨Z3037,Z5816,Z3037,Z3037⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4220,Z7090,(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1470 29),(R Z4848 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2357 109),Z5441,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3327,Z6082,Z3327,Z3327⟩⟩,⟨⟨Z921,Z4388,(R Z7520 u92 92),Z921⟩,⟨(R u93 Z1595 93),Z5097,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2551 113),(R Z5551 u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3540,Z6440,Z3540,Z3540⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4560 u103 103),Z7771,(R u93 Z1077 93)⟩,⟨(R u45 Z1873 45),Z5206,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2778,Z5688,Z2778,Z2778⟩,⟨Z3756,Z6656,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4122,(R (R Z6905 u24 24) u74 74),(R u65 Z233 65)⟩,⟨Z1327,(R Z4778 u72 72),Z1327,Z1327⟩,⟨(R u108 Z2217 108),Z5347,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u60 Z3061 60),Z5862,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z618,Z4256,(R Z7119 u92 92),Z618⟩,⟨(R u93 Z1493 93),(R Z4870 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),Z5467,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3385,Z6150,Z3385,Z3385⟩⟩,⟨⟨Z957,(R Z4439 u103 103),(R Z7580 u92 92),Z957⟩,⟨Z1734,(R Z5119 u103 103),Z1734,Z1734⟩,⟨(R u49 Z2590 49),Z5586,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3615,(R Z6482 u24 24),Z3615,Z3615⟩⟩,⟨⟨Z1133,Z4600,Z1133,Z1133⟩,⟨Z1951,Z5228,Z1951,Z1951⟩,⟨(R u120 Z2869 120),Z5723,(R u120 Z2869 120),(R u120 Z2869 120)⟩,⟨Z3811,(R Z6717 u68 68),Z3811,Z3811⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3825,(R Z6734 u68 68),(R u1 Z5 1)⟩,⟨Z1140,Z4615,Z1140,Z1140⟩,⟨Z1971,Z5236,Z1971,Z1971⟩,⟨(R u120 Z2878 120),(R Z5730 u103 103),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z258,Z4130,(R Z6948 u92 92),Z258⟩,⟨Z1342,(R Z4790 u72 72),Z1342,Z1342⟩,⟨(R u108 Z2270 108),Z5362,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3105,(R Z5956 u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4270,(R Z7126 u92 92),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1498 93),(R (R Z4877 u72 72) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2412 109),Z5474,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3397,(R (R Z6188 u24 24) u74 74),Z3397,Z3397⟩⟩,⟨⟨Z968,Z4452,Z7625,Z968⟩,⟨Z1750,Z5127,Z1750,Z1750⟩,⟨(R u113 Z2605 113),Z5597,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3620,(R Z6499 u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3978 u72 72),(R (R Z6806 u24 24) u68 68),(R u65 Z32 65)⟩,⟨Z1179,(R Z4648 u103 103),Z1179,Z1179⟩,⟨Z2002,Z5259,Z2002,Z2002⟩,⟨(R u113 Z2933 113),Z5759,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z298,Z4156,(R Z6976 u24 24),Z298⟩,⟨Z1380,(R Z4812 u72 72),Z1380,Z1380⟩,⟨(R u45 Z2312 45),Z5383,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3208 u128 128),(R Z6000 u68 68),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z750,Z4316,(R Z7324 u75 75),Z750⟩,⟨(R u93 Z1530 93),Z5059,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2507 113),Z5511,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3464,(R Z6260 u75 75),Z3464,Z3464⟩⟩,⟨⟨Z997,Z4512,(R Z7675 u24 24),Z997⟩,⟨Z1815,Z5150,Z1815,Z1815⟩,⟨(R u120 Z2673 120),Z5624,(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨Z3674,Z6536,Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z88,(R Z4002 u72 72),(R (R Z6836 u68 68) u92 92),Z88⟩,⟨(R u120 Z1231 120),Z4707,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R Z2056 u56 56),Z5284,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R Z2994 u124 124),(R Z5794 u103 103),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4194,Z7028,(R (R Z349 u72 72) u103 103)⟩,⟨Z1415,(R Z4832 u72 72),Z1415,Z1415⟩,⟨Z2329,Z5420,Z2329,Z2329⟩,⟨(R u64 Z3274 64),(R Z6055 u24 24),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4362,(R Z7502 u24 24),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1568 29),Z5083,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2524 49),Z5536,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3512,(R Z6404 u24 24),Z3512,Z3512⟩⟩,⟨⟨(R Z1037 u92 92),Z4536,Z7733,(R Z1037 u92 92)⟩,⟨(R u108 Z1846 108),Z5178,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u120 Z2762 120),Z5663,(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3715,Z6588,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4023 u72 72),(R Z6871 u68 68),(R Z162 u12 12)⟩,⟨(R u93 Z1287 93),(R Z4767 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2164 108),Z5318,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3046 u124 124),(R Z5827 u103 103),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z476,Z4228,Z7101,Z476⟩,⟨(R u29 Z1477 29),(R Z4853 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2363 109),(R Z5446 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3339,Z6118,Z3339,Z3339⟩⟩,⟨⟨Z927,Z4403,Z7542,Z927⟩,⟨(R (R Z1654 u92 92) u128 128),Z5104,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u113 Z2556 113),(R Z5559 u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3569,(R Z6456 u24 24),Z3569,Z3569⟩⟩,⟨⟨Z1102,Z4583,Z7789,Z1102⟩,⟨Z1925,Z5211,Z1925,Z1925⟩,⟨Z2807,Z5707,Z2807,Z2807⟩,⟨Z3762,Z6674,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R Z6740 u68 68),(R u65 Z20 65)⟩,⟨Z1145,Z4620,Z1145,Z1145⟩,⟨Z1975,Z5241,Z1975,Z1975⟩,⟨(R (R u120 Z2887 120) u128 128),Z5736,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z267,Z4135,Z6953,Z267⟩,⟨(R (R Z1356 u74 74) u92 92),(R Z4798 u72 72),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u108 Z2279 108),Z5367,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z5968 u68 68) u75 75),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z692 u16 16),Z4278,Z7160,(R Z692 u16 16)⟩,⟨(R u29 Z1502 29),(R Z4883 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,Z5480,Z2435,Z2435⟩,⟨Z3417,(R Z6204 u74 74),Z3417,Z3417⟩⟩,⟨⟨Z979,Z4470,(R (R Z7637 u24 24) u92 92),Z979⟩,⟨Z1760,Z5132,Z1760,Z1760⟩,⟨(R u113 Z2615 113),Z5601,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3637,(R Z6510 u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3984 u72 72),(R Z6813 u68 68),(R u1 Z37 1)⟩,⟨Z1184,Z4666,Z1184,Z1184⟩,⟨Z2032,Z5263,Z2032,Z2032⟩,⟨(R u60 Z2958 60),(R Z5766 u103 103),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z308,Z4167,(R Z6983 u92 92),Z308⟩,⟨Z1384,(R Z4816 u72 72),Z1384,Z1384⟩,⟨(R u109 Z2316 109),Z5389,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3237,(R Z6012 u68 68),Z3237,Z3237⟩⟩,⟨⟨(R u80 Z806 80),Z4328,(R (R (R Z7332 u24 24) u75 75) u92 92),(R u80 Z806 80)⟩,⟨(R u93 Z1534 93),Z5063,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2511 113),Z5521,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3489,(R Z6280 u75 75),Z3489,Z3489⟩⟩,⟨⟨Z1004,Z4519,(R Z7691 u92 92),Z1004⟩,⟨Z1821,Z5156,Z1821,Z1821⟩,⟨(R u113 Z2708 113),Z5638,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3680,Z6548,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4007 u72 72),(R Z6842 u68 68),(R u1 Z92 1)⟩,⟨Z1238,Z4732,Z1238,Z1238⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5290 u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2999,Z5800,Z2999,Z2999⟩⟩,⟨⟨Z354,Z4202,(R (R Z7056 u24 24) u75 75),Z354⟩,⟨(R u60 Z1422 60),(R Z4838 u72 72),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2333 45),Z5426,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z6062,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4368,(R Z7507 u24 24),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1582 93),Z5090,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2528 49),Z5542,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3528,Z6416,Z3528,Z3528⟩⟩,⟨⟨(R (R Z1041 u68 68) u92 92),Z4550,Z7742,(R (R Z1041 u68 68) u92 92)⟩,⟨(R u108 Z1852 108),Z5186,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2770,Z5670,Z2770,Z2770⟩,⟨Z3724,Z6608,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4032 u72 72),Z6888,(R Z166 u12 12)⟩,⟨Z1307,(R Z4771 u72 72),Z1307,Z1307⟩,⟨Z2189,Z5331,Z2189,Z2189⟩,⟨(R Z3050 u124 124),Z5841,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z524,Z4236,(R Z7109 u24 24),Z524⟩,⟨(R u93 Z1486 93),(R Z4859 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,(R Z5456 u103 103),Z2382,Z2382⟩,⟨Z3357,(R Z6123 u24 24),Z3357,Z3357⟩⟩,⟨⟨Z933,Z4418,(R (R Z7567 u24 24) u92 92),Z933⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5108,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2575,(R Z5565 u103 103),Z2575,Z2575⟩,⟨Z3575,(R Z6464 u24 24),Z3575,Z3575⟩⟩,⟨⟨(R Z1118 u24 24),(R Z4589 u103 103),Z7810,(R Z1118 u24 24)⟩,⟨Z1938,Z5217,Z1938,Z1938⟩,⟨(R u120 Z2817 120),Z5712,(R u120 Z2817 120),(R u120 Z2817 120)⟩,⟨Z3767,Z6681,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R (R Z6766 u68 68) u75 75),(R u65 Z24 65)⟩,⟨Z1161,(R Z4630 u103 103),Z1161,Z1161⟩,⟨Z1984,Z5247,Z1984,Z1984⟩,⟨(R (R u120 Z2891 120) u128 128),Z5742,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z290,Z4143,(R Z6960 u92 92),Z290⟩,⟨Z1360,(R Z4802 u72 72),Z1360,Z1360⟩,⟨(R (R u108 Z2289 108) u124 124),Z5373,(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨Z3158,(R (R Z5982 u24 24) u68 68),Z3158,Z3158⟩⟩,⟨⟨Z696,Z4288,(R (R Z7232 u24 24) u74 74),Z696⟩,⟨(R u29 Z1506 29),(R Z4889 u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u80 Z2476 80),Z5489,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3452,(R Z6216 u74 74),Z3452,Z3452⟩⟩,⟨⟨Z984,(R Z4482 u103 103),(R Z7643 u24 24),Z984⟩,⟨Z1765,Z5139,Z1765,Z1765⟩,⟨Z2628,Z5607,Z2628,Z2628⟩,⟨Z3645,(R Z6518 u92 92),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3991 u72 72),(R (R Z6821 u24 24) u68 68),(R u1 Z42 1)⟩,⟨Z1195,Z4676,Z1195,Z1195⟩,⟨Z2039,Z5270,Z2039,Z2039⟩,⟨Z2978,Z5777,Z2978,Z2978⟩⟩,⟨⟨Z320,Z4182,(R Z6988 u92 92),Z320⟩,⟨Z1404,(R Z4824 u72 72),Z1404,Z1404⟩,⟨(R u109 Z2320 109),(R Z5396 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3260 u128 128),(R Z6024 u68 68),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u80 Z813 80),Z4336,(R (R Z7350 u75 75) u92 92),(R u80 Z813 80)⟩,⟨(R u29 Z1554 29),Z5068,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),Z5526,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3496,Z6352,Z3496,Z3496⟩⟩,⟨⟨(R Z1011 u24 24),(R Z4524 u103 103),(R Z7702 u92 92),(R Z1011 u24 24)⟩,⟨Z1828,Z5160,Z1828,Z1828⟩,⟨Z2731,Z5652,Z2731,Z2731⟩,⟨Z3688,Z6560,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4011 u72 72),(R Z6850 u68 68),(R u1 Z103 1)⟩,⟨(R Z1248 u72 72),(R Z4755 u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2133,Z5297,Z2133,Z2133⟩,⟨(R u60 Z3009 60),Z5806,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4211,(R Z7084 u92 92),(R (R Z374 u16 16) u24 24)⟩,⟨(R u60 Z1431 60),(R Z4843 u72 72),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2337 45),Z5433,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3320,Z6072,Z3320,Z3320⟩⟩,⟨⟨Z906,Z4380,(R Z7514 u92 92),Z906⟩,⟨(R u93 Z1592 93),(R Z5094 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2532 49),Z5546,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3536,Z6430,Z3536,Z3536⟩⟩,⟨⟨Z1065,Z4555,Z7757,Z1065⟩,⟨(R u108 Z1861 108),(R Z5200 u103 103),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u120 Z2774 120),Z5678,(R u120 Z2774 120),(R u120 Z2774 120)⟩,⟨Z3738,Z6620,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4046 u72 72),Z6893,(R u65 Z221 65)⟩,⟨Z1321,(R Z4775 u72 72),Z1321,Z1321⟩,⟨(R Z2211 u44 44),Z5342,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u60 Z3056 60),Z5852,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z534 u12 12),Z4251,(R Z7115 u24 24),(R Z534 u12 12)⟩,⟨(R u93 Z1490 93),(R Z4867 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2386 45),Z5462,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3375,Z6138,Z3375,Z3375⟩⟩,⟨⟨Z942,Z4431,(R Z7575 u24 24),Z942⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5114,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),Z5575,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3595,(R Z6476 u24 24),Z3595,Z3595⟩⟩,⟨⟨Z1124,Z4595,Z1124,Z1124⟩,⟨Z1946,Z5225,Z1946,Z1946⟩,⟨Z2831,Z5718,Z2831,Z2831⟩,⟨Z3794,Z6696,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,(R (R Z6795 u68 68) u92 92),(R u65 Z28 65)⟩,⟨(R Z1171 u24 24),(R Z4643 u103 103),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1996,Z5253,Z1996,Z1996⟩,⟨Z2916,(R Z5753 u103 103),Z2916,Z2916⟩⟩,⟨⟨(R Z294 u72 72),Z4151,(R (R Z6971 u24 24) u92 92),(R Z294 u72 72)⟩,⟨Z1369,(R Z4806 u72 72),Z1369,Z1369⟩,⟨(R u45 Z2300 45),Z5377,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3204,(R Z5990 u68 68),Z3204,Z3204⟩⟩,⟨⟨(R Z745 u16 16),Z4296,(R Z7312 u75 75),(R Z745 u16 16)⟩,⟨(R u29 Z1510 29),(R Z4897 u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2497 49),Z5501,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3458,(R (R Z6246 u24 24) u75 75),Z3458,Z3458⟩⟩,⟨⟨Z989,Z4495,(R Z7654 u24 24),Z989⟩,⟨Z1789,Z5143,Z1789,Z1789⟩,⟨(R u120 Z2660 120),(R Z5617 u103 103),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3654,(R Z6524 u92 92),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3996 u72 72),(R (R Z6830 u68 68) u92 92),(R u65 Z67 65)⟩,⟨Z1199,Z4702,Z1199,Z1199⟩,⟨Z2048,(R Z5277 u103 103),Z2048,Z2048⟩,⟨Z2990,Z5788,Z2990,Z2990⟩⟩,⟨⟨Z340,Z4187,Z7010,Z340⟩,⟨(R (R Z1410 u75 75) u92 92),(R Z4828 u72 72),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u109 Z2324 109),Z5411,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3267 64),(R Z6036 u74 74),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4347,(R Z7490 u92 92),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1564 29),Z5074,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),Z5532,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3503,Z6378,Z3503,Z3503⟩⟩,⟨⟨Z1019,Z4532,(R Z7710 u92 92),Z1019⟩,⟨Z1837,(R Z5167 u103 103),Z1837,Z1837⟩,⟨Z2754,Z5657,Z2754,Z2754⟩,⟨Z3707,Z6579,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4016 u72 72),(R Z6858 u68 68),(R u65 Z130 65)⟩,⟨(R u29 Z1266 29),(R (R Z4760 u72 72) u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2157 u44 44),Z5305,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3038,(R Z5817 u103 103),Z3038,Z3038⟩⟩,⟨⟨Z406,(R Z4222 u103 103),Z7092,Z406⟩,⟨(R u29 Z1472 29),(R Z4849 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2358 109),Z5442,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3328,Z6084,Z3328,Z3328⟩⟩,⟨⟨Z922,(R Z4390 u103 103),Z7523,Z922⟩,⟨Z1606,Z5100,Z1606,Z1606⟩,⟨(R u113 Z2552 113),Z5552,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3542,Z6444,Z3542,Z3542⟩⟩,⟨⟨(R u93 Z1082 93),Z4563,Z7773,(R u93 Z1082 93)⟩,⟨(R u109 Z1905 109),Z5207,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2780,Z5693,Z2780,Z2780⟩,⟨Z3758,Z6658,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z247,Z4123,(R (R Z6920 u24 24) u75 75),Z247⟩,⟨Z1328,(R Z4779 u72 72),Z1328,Z1328⟩,⟨(R u108 Z2220 108),Z5353,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z5868,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4258,(R Z7120 u92 92),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),(R Z4871 u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2396 45),Z5468,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3392,Z6152,Z3392,Z3392⟩⟩,⟨⟨Z959,Z4442,(R Z7582 u92 92),Z959⟩,⟨Z1735,Z5121,Z1735,Z1735⟩,⟨(R u49 Z2591 49),Z5588,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3616,(R Z6484 u24 24),Z3616,Z3616⟩⟩,⟨⟨Z1134,Z4602,Z1134,Z1134⟩,⟨Z1961,Z5229,Z1961,Z1961⟩,⟨(R u120 Z2870 120),Z5724,(R u120 Z2870 120),(R u120 Z2870 120)⟩,⟨Z3813,(R Z6718 u68 68),Z3813,Z3813⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R Z6735 u68 68),(R u1 Z8 1)⟩,⟨Z1142,Z4616,Z1142,Z1142⟩,⟨Z1972,Z5237,Z1972,Z1972⟩,⟨(R u120 Z2879 120),(R Z5731 u103 103),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z261,Z4131,Z6949,Z261⟩,⟨Z1351,(R (R Z4791 u72 72) u103 103),Z1351,Z1351⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5363,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z5958 u68 68),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4272,Z7129,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1499 93),(R (R Z4878 u72 72) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2420 109),Z5475,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3399,(R (R Z6192 u74 74) u92 92),Z3399,Z3399⟩⟩,⟨⟨Z969,Z4462,(R (R Z7633 u24 24) u92 92),Z969⟩,⟨Z1752,Z5128,Z1752,Z1752⟩,⟨(R u113 Z2612 113),Z5598,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3632,(R Z6500 u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3979 u72 72),(R (R Z6807 u68 68) u92 92),(R u65 Z34 65)⟩,⟨Z1180,Z4654,Z1180,Z1180⟩,⟨Z2003,(R Z5260 u103 103),Z2003,Z2003⟩,⟨(R u113 Z2934 113),Z5760,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4158 u103 103),(R Z6977 u24 24),(R Z299 u72 72)⟩,⟨Z1381,(R Z4813 u72 72),Z1381,Z1381⟩,⟨(R u109 Z2313 109),Z5384,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3209,(R Z6006 u68 68),Z3209,Z3209⟩⟩,⟨⟨(R u80 Z758 80),Z4318,(R Z7326 u75 75),(R u80 Z758 80)⟩,⟨(R u93 Z1531 93),Z5060,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),(R Z5513 u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3465,(R Z6272 u75 75),Z3465,Z3465⟩⟩,⟨⟨Z998,Z4515,(R Z7680 u24 24),Z998⟩,⟨(R Z1817 u103 103),Z5151,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2678 u124 124),(R Z5626 u103 103),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3675,Z6538,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4003 u72 72),(R (R Z6837 u68 68) u92 92),(R u1 Z89 1)⟩,⟨Z1232,Z4708,Z1232,Z1232⟩,⟨(R u120 Z2068 120),(R Z5285 u103 103),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R Z2995 u124 124),(R Z5795 u103 103),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4196,Z7029,(R (R Z350 u72 72) u103 103)⟩,⟨(R u60 Z1417 60),(R Z4833 u72 72),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2330 45),Z5422,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z6056 u24 24),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4363,(R Z7503 u24 24),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1569 29),Z5086,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2525 49),Z5537,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3514,(R Z6406 u92 92),Z3514,Z3514⟩⟩,⟨⟨(R Z1038 u68 68),Z4546,Z7735,(R Z1038 u68 68)⟩,⟨Z1847,Z5181,Z1847,Z1847⟩,⟨(R u120 Z2763 120),(R Z5664 u103 103),(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨Z3716,Z6595,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4027 u72 72),(R Z6872 u68 68),(R Z163 u12 12)⟩,⟨(R u93 Z1292 93),(R Z4768 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2173 108),(R Z5319 u103 103),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R Z3047 u124 124),(R Z5830 u103 103),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z478,Z4231,Z7104,Z478⟩,⟨(R u29 Z1483 29),(R Z4854 u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2364 109),Z5449,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3341,Z6120,Z3341,Z3341⟩⟩,⟨⟨Z930,Z4404,Z7543,Z930⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5105,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),(R Z5560 u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3570,(R Z6458 u24 24),Z3570,Z3570⟩⟩,⟨⟨Z1114,Z4584,Z7803,Z1114⟩,⟨Z1930,Z5213,Z1930,Z1930⟩,⟨(R Z2808 u56 56),(R Z5709 u103 103),(R Z2808 u56 56),(R Z2808 u56 56)⟩,⟨Z3763,Z6676,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R Z6742 u68 68),(R u65 Z21 65)⟩,⟨Z1146,(R Z4622 u103 103),Z1146,Z1146⟩,⟨Z1976,Z5242,Z1976,Z1976⟩,⟨(R (R u120 Z2888 120) u128 128),Z5737,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z269,Z4136,Z6955,Z269⟩,⟨(R (R Z1357 u74 74) u92 92),(R Z4799 u72 72),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5368,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z5974 u68 68),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z693 u16 16),Z4280,Z7165,(R Z693 u16 16)⟩,⟨(R u29 Z1503 29),(R Z4884 u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5482 u103 103),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3422,(R Z6210 u74 74),Z3422,Z3422⟩⟩,⟨⟨Z980,Z4471,(R (R Z7638 u24 24) u92 92),Z980⟩,⟨Z1761,Z5133,Z1761,Z1761⟩,⟨(R u113 Z2616 113),Z5602,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3641,(R Z6512 u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3986 u72 72),(R (R (R Z6818 u24 24) u68 68) u92 92),(R u1 Z38 1)⟩,⟨Z1186,Z4667,Z1186,Z1186⟩,⟨Z2034,Z5266,Z2034,Z2034⟩,⟨(R u60 Z2959 60),(R Z5767 u103 103),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z309,Z4170,(R Z6984 u92 92),Z309⟩,⟨Z1385,(R Z4819 u72 72),Z1385,Z1385⟩,⟨(R u109 Z2317 109),(R Z5391 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3254,(R Z6014 u68 68),Z3254,Z3254⟩⟩,⟨⟨(R u80 Z807 80),Z4331,(R (R Z7334 u24 24) u75 75),(R u80 Z807 80)⟩,⟨(R u93 Z1535 93),Z5064,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2512 113),Z5523,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3491,(R Z6284 u75 75),Z3491,Z3491⟩⟩,⟨⟨Z1005,Z4520,(R Z7694 u92 92),Z1005⟩,⟨Z1822,(R Z5157 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2714 113),Z5642,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3682,Z6550,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4008 u72 72),(R Z6845 u68 68),(R u1 Z100 1)⟩,⟨(R u120 Z1240 120),(R Z4751 u72 72),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u45 Z2084 45),(R Z5291 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3002 60),Z5801,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z357,Z4203,(R Z7059 u75 75),Z357⟩,⟨Z1424,(R Z4839 u72 72),Z1424,Z1424⟩,⟨(R u45 Z2334 45),Z5429,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3317,Z6064,Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4375,(R Z7508 u24 24),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1583 93),Z5091,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2529 49),(R Z5543 u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3530,Z6420,Z3530,Z3530⟩⟩,⟨⟨Z1042,Z4551,Z7743,Z1042⟩,⟨(R u108 Z1855 108),Z5192,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u120 Z2771 120),(R Z5672 u103 103),(R u120 Z2771 120),(R u120 Z2771 120)⟩,⟨Z3733,Z6610,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4042 u72 72),(R Z6889 u24 24),(R Z167 u12 12)⟩,⟨Z1309,(R Z4772 u72 72),Z1309,Z1309⟩,⟨Z2204,(R Z5332 u103 103),Z2204,Z2204⟩,⟨Z3051,Z5842,Z3051,Z3051⟩⟩,⟨⟨Z525,Z4246,(R Z7110 u24 24),Z525⟩,⟨(R u93 Z1487 93),(R Z4861 u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),Z5457,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3359,(R Z6126 u92 92),Z3359,Z3359⟩⟩,⟨⟨Z934,Z4422,(R Z7570 u24 24),Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5109,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2576 49),Z5567,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3589,(R Z6470 u24 24),Z3589,Z3589⟩⟩,⟨⟨(R Z1119 u24 24),(R Z4590 u103 103),Z7835,(R Z1119 u24 24)⟩,⟨Z1940,Z5220,Z1940,Z1940⟩,⟨(R u120 Z2818 120),Z5715,(R u120 Z2818 120),(R u120 Z2818 120)⟩,⟨Z3773,Z6682,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R (R Z6770 u68 68) u75 75),(R u65 Z25 65)⟩,⟨Z1167,(R Z4631 u103 103),Z1167,Z1167⟩,⟨Z1987,Z5248,Z1987,Z1987⟩,⟨(R (R u120 Z2892 120) u128 128),Z5745,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z291,Z4146,Z6962,Z291⟩,⟨Z1362,(R Z4803 u72 72),Z1362,Z1362⟩,⟨(R u45 Z2297 45),(R Z5374 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 Z3169 64),(R (R Z5984 u24 24) u68 68),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u80 Z711 80),Z4293,(R (R Z7233 u24 24) u74 74),(R u80 Z711 80)⟩,⟨(R u29 Z1507 29),(R Z4892 u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z5494,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3454,(R Z6220 u74 74),Z3454,Z3454⟩⟩,⟨⟨Z985,(R Z4483 u103 103),(R Z7644 u24 24),Z985⟩,⟨Z1770,(R Z5140 u103 103),Z1770,Z1770⟩,⟨Z2644,Z5612,Z2644,Z2644⟩,⟨Z3647,(R Z6520 u92 92),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3992 u72 72),(R (R Z6823 u24 24) u68 68),(R u1 Z43 1)⟩,⟨Z1196,Z4686,Z1196,Z1196⟩,⟨Z2041,Z5272,Z2041,Z2041⟩,⟨Z2979,Z5778,Z2979,Z2979⟩⟩,⟨⟨Z321,Z4183,(R Z6990 u92 92),Z321⟩,⟨(R (R Z1407 u75 75) u92 92),(R Z4825 u72 72),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u109 Z2321 109),Z5403,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3261 u128 128),Z6030,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4338 u103 103),(R Z7364 u75 75),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u29 Z1555 29),Z5071,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2516 113),Z5527,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3498,(R Z6354 u24 24),Z3498,Z3498⟩⟩,⟨⟨(R Z1012 u24 24),Z4527,(R Z7703 u92 92),(R Z1012 u24 24)⟩,⟨Z1830,Z5163,Z1830,Z1830⟩,⟨Z2734,Z5653,Z2734,Z2734⟩,⟨Z3689,Z6563,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4012 u72 72),(R Z6853 u68 68),(R u1 Z104 1)⟩,⟨Z1254,(R Z4757 u72 72),Z1254,Z1254⟩,⟨Z2136,Z5298,Z2136,Z2136⟩,⟨Z3015,Z5809,Z3015,Z3015⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4212,Z7087,(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1468 29),(R Z4844 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2338 45),Z5434,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3323,Z6078,Z3323,Z3323⟩⟩,⟨⟨Z907,Z4383,(R Z7516 u92 92),Z907⟩,⟨(R u93 Z1593 93),Z5095,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2549 113),Z5549,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3538,Z6432,Z3538,Z3538⟩⟩,⟨⟨(R u93 Z1070 93),Z4556,Z7761,(R u93 Z1070 93)⟩,⟨(R Z1867 u68 68),Z5202,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u120 Z2775 120),(R Z5682 u103 103),(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z3739,Z6624,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4047 u72 72),Z6896,(R u65 Z226 65)⟩,⟨Z1322,(R (R Z4776 u72 72) u103 103),Z1322,Z1322⟩,⟨(R Z2212 u44 44),Z5343,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z5855,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨(R Z536 u12 12),Z4252,(R Z7116 u24 24),(R Z536 u12 12)⟩,⟨(R u93 Z1491 93),(R (R Z4868 u72 72) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2393 45),Z5463,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3382,Z6146,Z3382,Z3382⟩⟩,⟨⟨Z945,Z4435,(R Z7576 u24 24),Z945⟩,⟨Z1712,Z5116,Z1712,Z1712⟩,⟨(R u49 Z2588 49),Z5579,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3613,(R Z6478 u24 24),Z3613,Z3613⟩⟩,⟨⟨Z1127,Z4596,Z1127,Z1127⟩,⟨Z1948,Z5226,Z1948,Z1948⟩,⟨(R Z2839 u103 103),Z5719,(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3799,Z6704,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3881,(R Z6797 u68 68),(R u65 Z29 65)⟩,⟨(R Z1172 u24 24),(R Z4644 u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1998,Z5256,Z1998,Z1998⟩,⟨(R u113 Z2921 113),Z5754,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z295 u72 72),Z4152,(R Z6972 u24 24),(R Z295 u72 72)⟩,⟨Z1370,(R Z4807 u72 72),Z1370,Z1370⟩,⟨(R u45 Z2302 45),Z5380,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3205 u128 128),(R Z5992 u68 68),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4306,(R (R Z7320 u24 24) u75 75),(R Z746 u16 16)⟩,⟨(R u93 Z1527 93),(R Z4903 u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2498 49),Z5502,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3460,(R (R Z6248 u24 24) u75 75),Z3460,Z3460⟩⟩,⟨⟨Z991,Z4496,(R Z7655 u24 24),Z991⟩,⟨(R Z1812 u103 103),Z5146,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 Z2661 120),Z5619,(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3658,(R Z6525 u92 92),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3998 u72 72),(R (R Z6831 u68 68) u92 92),(R u65 Z68 65)⟩,⟨Z1200,Z4703,Z1200,Z1200⟩,⟨(R Z2051 u56 56),Z5278,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨Z2991,(R Z5789 u103 103),Z2991,Z2991⟩⟩,⟨⟨Z343,Z4188,Z7011,Z343⟩,⟨(R (R Z1411 u75 75) u92 92),(R Z4829 u72 72),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u109 Z2325 109),Z5417,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3268 64),Z6048,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4350,Z7493,(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1565 29),Z5077,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2521 113),Z5533,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3505,Z6382,Z3505,Z3505⟩⟩,⟨⟨Z1022,Z4533,(R Z7718 u92 92),Z1022⟩,⟨(R Z1839 u44 44),(R Z5170 u103 103),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2755 u56 56),Z5658,(R Z2755 u56 56),(R Z2755 u56 56)⟩,⟨Z3708,Z6580,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),(R (R Z4018 u72 72) u103 103),(R Z6860 u68 68),(R (R Z139 u68 68) u75 75)⟩,⟨(R u29 Z1267 29),(R Z4762 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2158 u44 44),Z5306,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3042,(R Z5818 u103 103),Z3042,Z3042⟩⟩,⟨⟨(R u1 Z408 1),(R Z4223 u103 103),(R Z7095 u24 24),(R u1 Z408 1)⟩,⟨(R u29 Z1473 29),(R Z4850 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2360 109),Z5443,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3333,Z6092,Z3333,Z3333⟩⟩,⟨⟨Z923,(R Z4392 u103 103),Z7531,Z923⟩,⟨(R (R Z1627 u16 16) u24 24),Z5101,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2553 113),Z5554,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3543,(R (R Z6450 u24 24) u92 92),Z3543,Z3543⟩⟩,⟨⟨(R u93 Z1083 93),Z4568,Z7774,(R u93 Z1083 93)⟩,⟨(R u109 Z1906 109),Z5208,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2785,Z5697,Z2785,Z2785⟩,⟨Z3759,Z6660,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z249,Z4124,(R (R Z6921 u75 75) u92 92),Z249⟩,⟨Z1329,(R Z4782 u72 72),Z1329,Z1329⟩,⟨(R u108 Z2223 108),Z5354,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z5935,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4260,(R Z7122 u92 92),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1495 93),(R Z4874 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2397 45),Z5471,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3393,Z6156,Z3393,Z3393⟩⟩,⟨⟨Z960,Z4449,(R Z7583 u92 92),Z960⟩,⟨Z1736,Z5122,Z1736,Z1736⟩,⟨(R u113 Z2602 113),(R Z5590 u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3617,(R Z6486 u24 24),Z3617,Z3617⟩⟩,⟨⟨Z1135,Z4603,Z1135,Z1135⟩,⟨Z1962,Z5230,Z1962,Z1962⟩,⟨(R u120 Z2872 120),(R Z5725 u103 103),(R u120 Z2872 120),(R u120 Z2872 120)⟩,⟨Z3820,(R (R Z6719 u24 24) u68 68),Z3820,Z3820⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3837,(R (R Z6736 u24 24) u68 68),(R u1 Z18 1)⟩,⟨Z1143,Z4618,Z1143,Z1143⟩,⟨Z1973,Z5238,Z1973,Z1973⟩,⟨(R u120 Z2882 120),Z5732,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨Z262,Z4132,Z6950,Z262⟩,⟨(R (R Z1354 u74 74) u92 92),(R Z4794 u72 72),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5364,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z5960 u68 68),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4274,Z7149,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1500,(R (R Z4881 u72 72) u103 103),Z1500,Z1500⟩,⟨(R u109 Z2421 109),Z5476,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3412,(R Z6196 u74 74),Z3412,Z3412⟩⟩,⟨⟨Z970,Z4466,(R (R Z7634 u24 24) u92 92),Z970⟩,⟨Z1755,Z5129,Z1755,Z1755⟩,⟨(R u113 Z2613 113),Z5599,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3633,(R Z6502 u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,(R Z3980 u72 72),(R Z6809 u68 68),Z35⟩,⟨Z1181,Z4655,Z1181,Z1181⟩,⟨Z2030,Z5261,Z2030,Z2030⟩,⟨Z2942,(R Z5762 u103 103),Z2942,Z2942⟩⟩,⟨⟨Z300,(R Z4159 u103 103),(R Z6979 u24 24),Z300⟩,⟨Z1382,(R Z4814 u72 72),Z1382,Z1382⟩,⟨(R u109 Z2314 109),Z5385,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3211,(R Z6008 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R Z776 u75 75),Z4326,(R Z7329 u75 75),(R Z776 u75 75)⟩,⟨(R u93 Z1532 93),Z5061,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2509 113),Z5516,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3467,(R Z6274 u75 75),Z3467,Z3467⟩⟩,⟨⟨Z999,Z4516,(R Z7688 u92 92),Z999⟩,⟨Z1818,Z5152,Z1818,Z1818⟩,⟨(R u49 Z2682 49),(R Z5627 u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3677,Z6540,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4004 u72 72),(R Z6839 u68 68),(R u1 Z90 1)⟩,⟨(R u120 Z1234 120),Z4730,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R u120 Z2070 120),(R Z5286 u103 103),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z2996 u124 124),Z5796,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4198,(R (R Z7041 u24 24) u74 74),(R (R Z351 u72 72) u103 103)⟩,⟨Z1418,(R Z4836 u72 72),Z1418,Z1418⟩,⟨(R u45 Z2331 45),Z5424,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 (R u60 Z3277 60) 64),(R Z6058 u92 92),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4366,(R Z7504 u24 24),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),Z5088,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2526 49),Z5540,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3525,(R Z6408 u92 92),Z3525,Z3525⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4547,Z7738,(R (R Z1039 u68 68) u92 92)⟩,⟨(R u108 Z1849 108),Z5182,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u120 Z2764 120),Z5665,(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3718,Z6596,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z164,(R Z4030 u72 72),(R Z6876 u68 68),Z164⟩,⟨(R u93 Z1293 93),(R Z4769 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2176 108),Z5322,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3048 u124 124),(R Z5831 u103 103),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z480 u12 12),Z4234,(R (R Z7107 u24 24) u92 92),(R Z480 u12 12)⟩,⟨(R u93 Z1484 93),(R Z4857 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2365 109),Z5452,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3351,(R Z6121 u24 24),Z3351,Z3351⟩⟩,⟨⟨Z931,Z4414,Z7544,Z931⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5106,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),(R Z5561 u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3572,(R Z6460 u24 24),Z3572,Z3572⟩⟩,⟨⟨(R Z1116 u24 24),Z4587,Z7805,(R Z1116 u24 24)⟩,⟨Z1936,(R Z5214 u103 103),Z1936,Z1936⟩,⟨(R Z2810 u56 56),Z5710,(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3764,Z6678,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R Z6743 u68 68),(R u65 Z22 65)⟩,⟨Z1147,(R Z4623 u103 103),Z1147,Z1147⟩,⟨Z1980,Z5245,Z1980,Z1980⟩,⟨(R u120 Z2889 120),Z5738,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z270,Z4138,Z6957,Z270⟩,⟨(R Z1358 u74 74),(R Z4800 u72 72),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5371,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z5978 u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4284 u103 103),(R (R Z7203 u24 24) u74 74),(R Z694 u16 16)⟩,⟨(R u29 Z1504 29),(R Z4887 u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z5483 u103 103),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3427,(R Z6212 u74 74),Z3427,Z3427⟩⟩,⟨⟨Z982,Z4472,(R (R Z7640 u24 24) u92 92),Z982⟩,⟨Z1762,Z5136,Z1762,Z1762⟩,⟨(R u113 Z2617 113),Z5603,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3642,(R Z6514 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3988 u72 72),(R (R Z6819 u24 24) u68 68),(R u1 Z39 1)⟩,⟨Z1187,Z4671,Z1187,Z1187⟩,⟨Z2035,Z5267,Z2035,Z2035⟩,⟨(R u60 Z2962 60),Z5769,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z310,Z4171,(R Z6986 u92 92),Z310⟩,⟨Z1386,(R Z4820 u72 72),Z1386,Z1386⟩,⟨(R u109 Z2318 109),(R Z5392 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3258 u128 128),(R Z6016 u68 68),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4332,(R (R Z7341 u24 24) u75 75),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1536 93),(R Z5065 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2513 113),(R Z5524 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3493,(R Z6288 u75 75),Z3493,Z3493⟩⟩,⟨⟨Z1009,(R Z4522 u103 103),(R Z7697 u92 92),Z1009⟩,⟨Z1824,Z5158,Z1824,Z1824⟩,⟨(R u113 Z2719 113),Z5645,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3683,Z6552,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4009 u72 72),(R Z6846 u68 68),(R u1 Z101 1)⟩,⟨(R u120 Z1242 120),(R Z4753 u72 72),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u109 Z2110 109),Z5292,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z3005 60),Z5802,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z360,Z4206,Z7082,Z360⟩,⟨(R u60 Z1426 60),(R Z4840 u72 72),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2335 45),Z5430,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3318,Z6068,Z3318,Z3318⟩⟩,⟨⟨Z883,Z4378,(R Z7509 u24 24),Z883⟩,⟨(R u93 Z1590 93),Z5092,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2530 49),Z5544,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3531,Z6426,Z3531,Z3531⟩⟩,⟨⟨(R u29 Z1044 29),Z4552,Z7745,(R u29 Z1044 29)⟩,⟨Z1856,Z5194,Z1856,Z1856⟩,⟨(R u120 Z2772 120),Z5674,(R u120 Z2772 120),(R u120 Z2772 120)⟩,⟨Z3735,Z6612,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4043 u72 72),(R Z6890 u92 92),(R u1 Z195 1)⟩,⟨Z1310,(R Z4773 u72 72),Z1310,Z1310⟩,⟨Z2209,Z5335,Z2209,Z2209⟩,⟨(R u64 (R u60 Z3053 60) 64),Z5845,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z531,Z4247,(R Z7112 u24 24),Z531⟩,⟨(R u93 Z1488 93),(R Z4863 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2384 45),Z5458,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3361,(R Z6127 u92 92),Z3361,Z3361⟩⟩,⟨⟨Z936,Z4426,(R Z7572 u24 24),Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5110,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2578 49),Z5571,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3591,(R Z6472 u24 24),Z3591,Z3591⟩⟩,⟨⟨(R Z1121 u24 24),(R Z4591 u103 103),Z7844,(R Z1121 u24 24)⟩,⟨Z1943,Z5221,Z1943,Z1943⟩,⟨(R u120 Z2820 120),Z5716,(R u120 Z2820 120),(R u120 Z2820 120)⟩,⟨Z3774,Z6683,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R Z6793 u68 68),(R u65 Z26 65)⟩,⟨(R Z1169 u24 24),(R Z4632 u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1989,(R Z5250 u103 103),Z1989,Z1989⟩,⟨Z2893,Z5746,Z2893,Z2893⟩⟩,⟨⟨Z292,Z4147,Z6963,Z292⟩,⟨Z1363,(R Z4804 u72 72),Z1363,Z1363⟩,⟨(R u45 Z2298 45),Z5375,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3183,(R (R Z5986 u68 68) u92 92),Z3183,Z3183⟩⟩,⟨⟨(R Z722 u74 74),Z4294,(R Z7285 u74 74),(R Z722 u74 74)⟩,⟨(R u29 Z1508 29),(R Z4893 u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2490 49),Z5497,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3455,(R Z6224 u74 74),Z3455,Z3455⟩⟩,⟨⟨Z986,Z4492,(R Z7646 u24 24),Z986⟩,⟨Z1787,Z5141,Z1787,Z1787⟩,⟨(R u60 Z2648 60),Z5615,(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3649,(R Z6521 u92 92),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3994 u72 72),(R (R Z6826 u24 24) u68 68),(R u1 Z44 1)⟩,⟨Z1197,Z4687,Z1197,Z1197⟩,⟨Z2043,Z5275,Z2043,Z2043⟩,⟨Z2982,Z5781,Z2982,Z2982⟩⟩,⟨⟨Z322,Z4184,Z6999,Z322⟩,⟨(R Z1408 u92 92),(R Z4826 u72 72),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2322 109),Z5406,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3263,Z6031,Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4340 u103 103),(R Z7390 u75 75),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1556 29),Z5072,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2517 113),Z5530,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3500,(R Z6358 u92 92),Z3500,Z3500⟩⟩,⟨⟨(R Z1015 u24 24),Z4528,(R Z7706 u92 92),(R Z1015 u24 24)⟩,⟨Z1831,Z5164,Z1831,Z1831⟩,⟨Z2742,Z5654,Z2742,Z2742⟩,⟨Z3690,Z6564,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4014 u72 72),(R Z6854 u68 68),(R u65 Z126 65)⟩,⟨(R u29 Z1255 29),(R Z4758 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2145,Z5301,Z2145,Z2145⟩,⟨Z3018,Z5810,Z3018,Z3018⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4219,Z7089,(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1469 29),(R Z4847 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2339 45),Z5438,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3325,Z6080,Z3325,Z3325⟩⟩,⟨⟨Z920,Z4386,(R Z7519 u92 92),Z920⟩,⟨(R u93 Z1594 93),Z5096,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2550 113),Z5550,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3539,Z6436,Z3539,Z3539⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4558 u103 103),Z7770,(R u93 Z1076 93)⟩,⟨Z1871,Z5203,Z1871,Z1871⟩,⟨(R u120 Z2776 120),(R Z5685 u103 103),(R u120 Z2776 120),(R u120 Z2776 120)⟩,⟨Z3741,Z6654,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4048 u72 72),Z6898,(R u65 Z232 65)⟩,⟨Z1323,(R Z4777 u72 72),Z1323,Z1323⟩,⟨Z2215,Z5345,Z2215,Z2215⟩,⟨(R u64 (R u60 Z3059 60) 64),Z5856,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨(R Z537 u12 12),Z4254,(R Z7118 u92 92),(R Z537 u12 12)⟩,⟨(R u93 Z1492 93),(R Z4869 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2394 45),Z5464,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3384,Z6148,Z3384,Z3384⟩⟩,⟨⟨Z953,(R Z4438 u103 103),(R Z7578 u92 92),Z953⟩,⟨Z1723,Z5118,Z1723,Z1723⟩,⟨(R u49 Z2589 49),Z5580,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3614,(R Z6480 u24 24),Z3614,Z3614⟩⟩,⟨⟨Z1132,Z4599,Z1132,Z1132⟩,⟨Z1949,(R Z5227 u103 103),Z1949,Z1949⟩,⟨(R u120 Z2867 120),Z5720,(R u120 Z2867 120),(R u120 Z2867 120)⟩,⟨Z3800,(R Z6713 u68 68),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3884,(R Z6798 u68 68),(R u65 Z30 65)⟩,⟨(R Z1173 u24 24),(R Z4646 u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1999,Z5257,Z1999,Z1999⟩,⟨(R u113 Z2927 113),Z5755,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4154,(R Z6973 u24 24),(R Z296 u72 72)⟩,⟨Z1374,(R Z4808 u72 72),Z1374,Z1374⟩,⟨(R u45 Z2304 45),Z5381,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3206 u128 128),(R Z5996 u68 68),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4310,(R (R Z7321 u75 75) u92 92),(R Z747 u16 16)⟩,⟨(R u93 Z1528 93),Z5057,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2505 49),Z5508,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3462,(R (R Z6252 u75 75) u92 92),Z3462,Z3462⟩⟩,⟨⟨Z992,Z4506,(R Z7657 u24 24),Z992⟩,⟨(R Z1813 u103 103),Z5147,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 Z2666 120),Z5620,(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3671,(R Z6527 u92 92),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3999 u72 72),(R (R Z6833 u68 68) u92 92),(R u65 Z71 65)⟩,⟨Z1228,Z4704,Z1228,Z1228⟩,⟨(R Z2053 u56 56),Z5280,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2992,(R Z5790 u103 103),Z2992,Z2992⟩⟩,⟨⟨(R Z347 u72 72),Z4190,Z7014,(R Z347 u72 72)⟩,⟨(R Z1412 u75 75),(R (R Z4830 u72 72) u103 103),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u109 Z2326 109),Z5418,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 (R u60 Z3270 60) 64),Z6052,(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4351,Z7495,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1566 29),Z5079,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2522,(R Z5534 u103 103),Z2522,Z2522⟩,⟨Z3506,Z6388,Z3506,Z3506⟩⟩,⟨⟨Z1028,Z4534,(R Z7720 u92 92),Z1028⟩,⟨(R Z1843 u44 44),Z5173,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z2756 u56 56),Z5661,(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨Z3710,Z6582,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z147,(R (R Z4019 u72 72) u103 103),(R Z6861 u68 68),Z147⟩,⟨(R u93 Z1281 93),(R Z4763 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2159 u44 44),Z5312,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3043,(R Z5823 u103 103),Z3043,Z3043⟩⟩,⟨⟨Z465,(R Z4224 u103 103),(R Z7096 u92 92),Z465⟩,⟨(R u29 Z1474 29),(R (R Z4851 u72 72) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2361 109),Z5444,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3335,Z6114,Z3335,Z3335⟩⟩,⟨⟨Z924,Z4396,Z7540,Z924⟩,⟨(R u80 Z1640 80),Z5102,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2554 113),Z5557,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3564,(R (R Z6452 u24 24) u92 92),Z3564,Z3564⟩⟩,⟨⟨Z1091,Z4570,Z7784,Z1091⟩,⟨(R Z1920 u103 103),Z5209,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2787,Z5700,Z2787,Z2787⟩,⟨Z3760,Z6664,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z255,Z4126,Z6946,Z255⟩,⟨Z1330,(R Z4783 u72 72),Z1330,Z1330⟩,⟨(R Z2241 u75 75),Z5357,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u60 Z3067 60),Z5942,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4262,(R Z7124 u92 92),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1496 93),(R Z4875 u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2398 45),Z5472,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3394,(R Z6184 u74 74),Z3394,Z3394⟩⟩,⟨⟨Z962,Z4450,(R Z7585 u92 92),Z962⟩,⟨Z1737,Z5125,Z1737,Z1737⟩,⟨(R u113 Z2603 113),Z5593,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3618,(R Z6488 u24 24),Z3618,Z3618⟩⟩,⟨⟨Z1137,Z4604,Z1137,Z1137⟩,⟨Z1963,Z5233,Z1963,Z1963⟩,⟨(R u120 Z2873 120),(R Z5726 u103 103),(R u120 Z2873 120),(R u120 Z2873 120)⟩,⟨Z3823,(R (R Z6720 u68 68) u92 92),Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34248 ok34248)
