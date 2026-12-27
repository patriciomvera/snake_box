import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s38622 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16443416757) (lf 118755846742104) (lf 57349)) (node (lf 828746454143238280) (lf 963877532305375248) (lf 13960085584) (lf 828746454143238280)) (node (lf 499755) (lf 6715299469142098378768) (lf 499755) (lf 499755)) (node (lf 53332287234073) (lf 105563719991326) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 13356032135) (lf 3227907) (lf 8781623031379431981064) (lf 13356032135)) (node (lf 15503515783) (lf 1080971123422527516) (lf 882802294994272292) (lf 15503515783)) (node (lf 11806492703664705601592) (lf 131951059927056) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15101313240) (lf 8855392013067104190508) (lf 15101313240) (lf 15101313240))) (node (node (lf 87420906365067) (lf 3506479) (lf 9530507278) (lf 87420906365067)) (node (lf 11142328842320922066958) (lf 1080971124630487086) (lf 130853695914094) (lf 11142328842320922066958)) (node (lf 119310502125765) (lf 105563317338136) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577798375) (lf 139650057355316) (lf 16577798375) (lf 16577798375))) (node (node (lf 117108525670533) (lf 3514795) (lf 101165136543766) (lf 117108525670533)) (node (lf 134702322573461) (lf 1144021520621748288) (lf 134702322573461) (lf 134702322573461)) (node (lf 8929188018558074372242) (lf 7896026204447548293148) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192058031) (lf 131955623329876) (lf 132507192058031) (lf 132507192058031)))) (node (node (node (lf 1597575) (lf 140204310421719) (lf 82472499068936) (lf 1597575)) (node (lf 85837127663780156267462668) (lf 878296495538143256) (lf 135252279214136) (lf 85837127663780156267462668)) (node (lf 1564843) (lf 8855139796094808195088) (lf 1564843) (lf 1564843)) (node (lf 123709622395033) (lf 8855392005370522796062) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 84122371432581) (lf 3162383) (lf 108861046964236) (lf 84122371432581)) (node (lf 15637717129) (lf 10940039198) (lf 9002893903664964468772) (lf 15637717129)) (node (lf 1630403) (lf 7895909108658213191704) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 9371765740242601426990) (lf 1892581) (lf 1892581))) (node (node (lf 44531361898505) (lf 3473723) (lf 8781623034677966864398) (lf 44531361898505)) (node (lf 11879702701) (lf 954862082686738484) (lf 891820486949388356) (lf 11879702701)) (node (lf 128107132035209) (lf 8855392002071987912728) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175145191) (lf 109963377180726) (lf 16175145191) (lf 16175145191))) (node (node (lf 47832447000599) (lf 3342703) (lf 828759098526203926) (lf 47832447000599)) (node (lf 65424767508519) (lf 14228414548) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771141) (lf 123155772080156) (lf 134704738771141) (lf 134704738771141)) (node (lf 70926084202577) (lf 10402988040) (lf 70926084202577) (lf 70926084202577)))) (node (node (node (lf 4630683653) (lf 1108019664322756792) (lf 134149546344456) (lf 4630683653)) (node (lf 8191210140077751713934) (lf 954846689523949592) (lf 13288603718) (lf 8191210140077751713934)) (node (lf 1581245) (lf 8855211853688846254096) (lf 1581245) (lf 1581245)) (node (lf 1728715) (lf 6715425585324827770924) (lf 1728715) (lf 1728715))) (node (node (lf 13624270987) (lf 3375389) (lf 9002749775282748817420) (lf 13624270987)) (node (lf 15772000427) (lf 783720904101576748) (lf 882796795020214310) (lf 15772000427)) (node (lf 12027736542807803314182) (lf 6641602569237720039448) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876069) (lf 7896161322331974303790) (lf 1876069) (lf 1876069))) (node (node (lf 936845489248256136) (lf 3211591) (lf 130851816718356) (lf 936845489248256136)) (node (lf 12953460881) (lf 954863187500105782) (lf 1044943973791891526) (lf 12953460881)) (node (lf 15906513093) (lf 7895918118056491204636) (lf 15906513093) (lf 15906513093)) (node (lf 1071986469458493610) (lf 9371954895824997842998) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 118208171532435) (lf 3383707) (lf 9002947939163911618582) (lf 118208171532435)) (node (lf 9076653869361651925142) (lf 17047249022) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 94568603549726) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132506789224625) (lf 1441947) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 4764803079) (lf 115457138711704186097745982) (lf 8560172030501967134728) (lf 4764803079)) (node (lf 12148121765) (lf 878300893853155356) (lf 15570305128) (lf 12148121765)) (node (lf 8523341871) (lf 9371756716550672252944) (lf 8523341871) (lf 8523341871)) (node (lf 15101321375) (lf 7822284272944942678060) (lf 15101321375) (lf 15101321375))) (node (node (lf 95118293082253) (lf 3309861) (lf 82472901722126) (lf 95118293082253)) (node (lf 130304007577771) (lf 1080958479508570156) (lf 107763951730756) (lf 130304007577771)) (node (lf 44535120453641) (lf 7084360455804573614104) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547845) (lf 9371765743541136310324) (lf 16443547845) (lf 16443547845))) (node (node (lf 29139004465157) (lf 3359063) (lf 7674737328758622568468) (lf 29139004465157)) (node (lf 8929043885775664726162) (lf 12885450816) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101206729) (lf 7822203199355556839452) (lf 15101206729) (lf 15101206729)) (node (lf 15906676909) (lf 8855401031261475225664) (lf 15906676909) (lf 15906676909))) (node (node (lf 48932092846103) (lf 878296495001272336) (lf 135250937036836) (lf 48932092846103)) (node (lf 12953526455) (lf 1080981565829988419) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061571270) (lf 7084360459103108497438) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1675403390463279156) (lf 16510050422) (lf 1675403390463279156) (lf 1675403390463279156))))) (node (node (node (node (lf 548871) (lf 13798732086116386390102) (lf 7674476113383164837896) (lf 548871)) (node (lf 972878684850667656) (lf 1080943082922860560) (lf 15973351534) (lf 972878684850667656)) (node (lf 516139) (lf 7822104113566684741648) (lf 516139) (lf 516139)) (node (lf 14564384981) (lf 9371810767442782191646) (lf 14564384981) (lf 14564384981))) (node (node (lf 40133852274697) (lf 3326211) (lf 9076842994153359736840) (lf 40133852274697)) (node (lf 11879637157) (lf 783715955963707422) (lf 1098975077108449316) (lf 11879637157)) (node (lf 1441222253865304120) (lf 9371900831738748370960) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 876645) (lf 8855446056262632734764) (lf 876645) (lf 876645))) (node (node (lf 96217938927759) (lf 3473717) (lf 7231862345302922264590) (lf 96217938927759)) (node (lf 97318524510351) (lf 819754099167117364) (lf 7674728341350577111096) (lf 97318524510351)) (node (lf 128107132035271) (lf 8855301930079440338968) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911047) (lf 8265105214304626065460) (lf 16040911047) (lf 16040911047))) (node (node (lf 7822230220957885309074) (lf 3309923) (lf 127553416003606) (lf 7822230220957885309074)) (node (lf 134702859460757) (lf 13423370312) (lf 134702859460757) (lf 134702859460757)) (node (lf 48933972254741) (lf 105563585773596) (lf 48933972254741) (lf 48933972254741)) (node (lf 1144046262788374758) (lf 139652339056726) (lf 1144046262788374758) (lf 1144046262788374758)))) (node (node (node (lf 1335443) (lf 16577896681) (lf 8559964864919107715080) (lf 1335443)) (node (lf 103364630364300) (lf 878300893584719896) (lf 118760409858116) (lf 103364630364300)) (node (lf 1400987) (lf 6641539514444890226704) (lf 1400987) (lf 1400987)) (node (lf 778333) (lf 9371909846634584522782) (lf 778333) (lf 778333))) (node (node (lf 110511187370117) (lf 3408145) (lf 134149814779916) (lf 110511187370117)) (node (lf 15637880969) (lf 954870333990141982) (lf 8560181053094384680996) (lf 15637880969)) (node (lf 55531042021381) (lf 6346391613663047041048) (lf 55531042021381) (lf 55531042021381)) (node (lf 1876131) (lf 7896071250339426730030) (lf 1876131) (lf 1876131))) (node (node (lf 1225023080250851336) (lf 3375425) (lf 7305586274501646270484) (lf 1225023080250851336)) (node (lf 12953460911) (lf 1008913530995081268) (lf 936856483223175236) (lf 12953460911)) (node (lf 8560262138234951729288) (lf 9371909843336049639448) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241481) (lf 117659958689846) (lf 15638241481) (lf 15638241481))) (node (node (lf 84022336846697872777953286) (lf 3178869) (lf 96767090622486) (lf 84022336846697872777953286)) (node (lf 65424633258007) (lf 14362001475) (lf 65424633258007) (lf 65424633258007)) (node (lf 1098997070630109380) (lf 8265096193911231774748) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 70926084153425) (lf 85221547442188) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 11074084997) (lf 1007723) (lf 747672313524437000) (lf 11074084997)) (node (lf 417827) (lf 1080947480969371672) (lf 130855843250256) (lf 417827)) (node (lf 12684992669) (lf 7084333429808762830864) (lf 12684992669) (lf 12684992669)) (node (lf 6510321749) (lf 7896017206044386557996) (lf 6510321749) (lf 6510321749))) (node (node (lf 24740957888523) (lf 3490077) (lf 828759097855115276) (lf 24740957888523)) (node (lf 8633859947400709554314) (lf 819749701120606252) (lf 882806693846089784) (lf 8633859947400709554314)) (node (lf 1035945575462789314) (lf 94568200896536) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047258149) (lf 8265105211006091182126) (lf 7047258149) (lf 7047258149))) (node (node (lf 10134659219) (lf 3342663) (lf 6125057704176870785044) (lf 10134659219)) (node (lf 8855301943827497320592) (lf 963877534855512118) (lf 972891877311971408) (lf 8855301943827497320592)) (node (lf 129756332376260) (lf 6641602571436743295004) (lf 129756332376260) (lf 129756332376260)) (node (lf 1639371844329750572) (lf 8855337980866691924032) (lf 1639371844329750572) (lf 1639371844329750572))) (node (node (lf 6715326495144419672198) (lf 3506559) (lf 1044917585512824854) (lf 6715326495144419672198)) (node (lf 1515577) (lf 1008922877850550356) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 8855211861385427648542) (lf 119311441748119) (lf 119311441748119)) (node (lf 1085498367650955440) (lf 12349038648) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 2617434119) (lf 140204243140798) (lf 7674737322161552801800) (lf 2617434119)) (node (lf 125906229502117) (lf 900809546141335580) (lf 135255903092846) (lf 125906229502117)) (node (lf 12953575583) (lf 8855256889685120040976) (lf 12953575583) (lf 12953575583)) (node (lf 1144037465621446814) (lf 9371810775139363586092) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 10537246853) (lf 3227943) (lf 91268994875406) (lf 10537246853)) (node (lf 130303739076749) (lf 810743601377476654) (lf 1071965574777389126) (lf 130303739076749)) (node (lf 48933703852101) (lf 7896017195049270280216) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 8265006135112823734324) (lf 1892455) (lf 1892455))) (node (node (lf 83418980840614172431630340) (lf 3539287) (lf 891794098670321684) (lf 83418980840614172431630340)) (node (lf 64325255864371) (lf 954868679756505152) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101206673) (lf 6715425576528734748700) (lf 15101206673) (lf 15101206673)) (node (lf 69826572574823) (lf 9372026958916594040896) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 48932092846089) (lf 878301992559493136) (lf 107763280150566) (lf 48932092846089)) (node (lf 1515703) (lf 1080987068958376032) (lf 1515703) (lf 1515703)) (node (lf 9076798002144061472918) (lf 8264952079822667284510) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1675403389523623988) (lf 90170356400164) (lf 1675403389523623988) (lf 1675403389523623988))))) (node (node (node (node (lf 1106053) (lf 16577880279) (lf 6051198663690790535176) (lf 1106053)) (node (lf 1286299) (lf 1144021517400522768) (lf 107764488110136) (lf 1286299)) (node (lf 417819) (lf 6346382602065745772560) (lf 417819) (lf 417819)) (node (lf 14564384969) (lf 9371846796239801221150) (lf 14564384969) (lf 14564384969))) (node (node (lf 9740205143286557491204) (lf 3514795) (lf 6051171644292049518604) (lf 9740205143286557491204)) (node (lf 11879637129) (lf 878300893987373086) (lf 7305739405685070168100) (lf 11879637129)) (node (lf 106115624304816) (lf 5829873772398985314328) (lf 106115624304816) (lf 106115624304816)) (node (lf 876647) (lf 98967723868206) (lf 876647) (lf 876647))) (node (node (lf 711647915559436422) (lf 3408183) (lf 9002749776382260445198) (lf 711647915559436422)) (node (lf 131403519221903) (lf 864790088998453300) (lf 7674737348549831868472) (lf 131403519221903)) (node (lf 128106595147913) (lf 8855337958876459368472) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 9371954894725486215220) (lf 15503777959) (lf 15503777959))) (node (node (lf 1237015) (lf 3211625) (lf 6125057705276382412822) (lf 1237015)) (node (lf 9002857885867424759956) (lf 963880277192015939) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762089264516544363790356) (lf 8855301932278463594524) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1144046262788341934) (lf 8855401042256591503444) (lf 1144046262788341934) (lf 1144046262788341934)))) (node (node (node (lf 872488965) (lf 16577798329) (lf 101164197019656) (lf 872488965)) (node (lf 10551960965571011592206) (lf 878307490654584856) (lf 135253084520516) (lf 10551960965571011592206)) (node (lf 4362575917) (lf 7822131135164449013776) (lf 4362575917) (lf 4362575917)) (node (lf 778323) (lf 6641611587432091074604) (lf 778323) (lf 778323))) (node (node (lf 13490069641) (lf 3178773) (lf 792723703766220812) (lf 13490069641)) (node (lf 1044936280432230536) (lf 1008895937332641822) (lf 9076770951952484466724) (lf 1044936280432230536)) (node (lf 11953940565910645915652) (lf 7084261376612771282968) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892515) (lf 109962840309806) (lf 1892515) (lf 1892515))) (node (node (lf 97316511015049) (lf 3506497) (lf 11812372500) (lf 97316511015049)) (node (lf 132504104607919) (lf 1144013269854871604) (lf 1098986069808808004) (lf 132504104607919)) (node (lf 1486246156182241290) (lf 6346391615862070296604) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16175145161) (lf 7896161326730020814902) (lf 16175145161) (lf 16175145161))) (node (node (lf 118207768879251) (lf 3211639) (lf 7305793441184017317910) (lf 118207768879251)) (node (lf 101717107957911) (lf 15033983072) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098997070629994644) (lf 8855401011470265925660) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 13577380161132188991568) (lf 9933119508) (lf 13577380161132188991568) (lf 13577380161132188991568)))) (node (node (node (lf 13221601413) (lf 1999036) (lf 96766151098376) (lf 13221601413)) (node (lf 1466531) (lf 1144021517937393688) (lf 127557845188696) (lf 1466531)) (node (lf 4362592311) (lf 8855220860888101011472) (lf 4362592311) (lf 4362592311)) (node (lf 6510338135) (lf 7379517379178834346028) (lf 6510338135) (lf 6510338135))) (node (node (lf 24740957888517) (lf 3440927) (lf 7969885229540465754124) (lf 24740957888517)) (node (lf 59927477723173) (lf 11544059948) (lf 1098979475960266808) (lf 59927477723173)) (node (lf 1035945575395639430) (lf 8855211858086892765208) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6778560549) (lf 9371954891426951331886) (lf 6778560549) (lf 6778560549))) (node (node (lf 14161207443) (lf 3178833) (lf 8560027921910960783380) (lf 14161207443)) (node (lf 7717953587) (lf 1080971125167358006) (lf 8707908156658962727000) (lf 7717953587)) (node (lf 129756332327052) (lf 7895981168451274506268) (lf 129756332327052) (lf 129756332327052)) (node (lf 1941739) (lf 123158187999296) (lf 1941739) (lf 1941739))) (node (node (lf 7896026205551489900678) (lf 684626310546522128) (lf 107763145932836) (lf 7896026205551489900678)) (node (lf 35737953542169) (lf 1144030862041055267) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311441649815) (lf 7379481342685233922078) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662547) (lf 13288128539) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 10134560903) (lf 70927023743041) (lf 891787501600555016) (lf 10134560903)) (node (lf 10847144912193109418018) (lf 13087506460) (lf 16509829238) (lf 10847144912193109418018)) (node (lf 17114325175) (lf 7822284257551779889168) (lf 17114325175) (lf 17114325175)) (node (lf 12986944728738600517712) (lf 9371846803936382615596) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1171471) (lf 3375405) (lf 108861181181966) (lf 1171471)) (node (lf 8707709976289488486540) (lf 11678277678) (lf 1071971072335528016) (lf 8707709976289488486540)) (node (lf 48933166948361) (lf 7084369463003828371480) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274535) (lf 7822320306140008218676) (lf 7047274535) (lf 7047274535))) (node (node (lf 99516339626131) (lf 3440987) (lf 8560262109091584475156) (lf 99516339626131)) (node (lf 64325255864357) (lf 1008911880586788928) (lf 64325255864357) (lf 64325255864357)) (node (lf 1080987069898621072) (lf 7822230220953321111580) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 13503584177088541573222) (lf 131954818023496) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 84122774184073) (lf 900827137522073616) (lf 127554489745446) (lf 84122774184073)) (node (lf 12953526453) (lf 1144046257687216240) (lf 12953526453) (lf 12953526453)) (node (lf 48934106603593) (lf 7379517371482252951582) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443662549) (lf 11812429952) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 1597573) (lf 17114783927) (lf 7674512142180183867400) (lf 1597573)) (node (lf 1286173) (lf 734173610880778264) (lf 127555697705016) (lf 1286173)) (node (lf 1548467) (lf 7084252365015470014480) (lf 1548467) (lf 1548467)) (node (lf 14564368585) (lf 131951999451166) (lf 14564368585) (lf 14564368585))) (node (node (lf 9731907719) (lf 3260681) (lf 90169349013516) (lf 9731907719)) (node (lf 12416589989) (lf 864780749256523806) (lf 828752499980042276) (lf 12416589989)) (node (lf 581699) (lf 6715317487938654404632) (lf 581699) (lf 581699)) (node (lf 942187) (lf 7822239238048180518958) (lf 942187) (lf 942187))) (node (node (lf 783713206178758790) (lf 3277113) (lf 828759097989333006) (lf 783713206178758790)) (node (lf 8781442908838841073806) (lf 12080930868) (lf 7674737355146901635140) (lf 8781442908838841073806)) (node (lf 128107668906181) (lf 123155503644696) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282160193960349040712) (lf 7822284278442500816950) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 30238650343447) (lf 3195245) (lf 7305649325995941199894) (lf 30238650343447)) (node (lf 1499191) (lf 1080973874818842696) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400518164) (lf 8855337961075482624028) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 70926084202605) (lf 9372026969911710318676) (lf 70926084202605) (lf 70926084202605)))) (node (node (node (lf 1409392645) (lf 15638143161) (lf 118756383326216) (lf 1409392645)) (node (lf 855771350710796430) (lf 10939990040) (lf 127556637229126) (lf 855771350710796430)) (node (lf 4094009373) (lf 6641602564839673528336) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608356753915930) (lf 7895990184446622285868) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 2885804043) (lf 3277079) (lf 7969732107153134878732) (lf 2885804043)) (node (lf 3020251147) (lf 1080971123556745246) (lf 1062939680603734052) (lf 3020251147)) (node (lf 15369674949) (lf 7895918115857467949080) (lf 15369674949) (lf 15369674949)) (node (lf 1990851) (lf 117659421818926) (lf 1990851) (lf 1990851))) (node (node (lf 792713258540826760) (lf 3195205) (lf 114359142055956) (lf 792713258540826760)) (node (lf 16174686381) (lf 900819985864613942) (lf 8560262136579375169606) (lf 16174686381)) (node (lf 15906513099) (lf 7084261378811794538524) (lf 15906513099) (lf 15906513099)) (node (lf 16040960235) (lf 8265105215404137693238) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615582834823) (lf 3187075) (lf 7674737329858134196246) (lf 100615582834823)) (node (lf 135802505322647) (lf 16107724912) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426915254295) (lf 9372026939125384740892) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192074449) (lf 85222218530838) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1105927) (lf 70927023792239) (lf 8560117987306438590472) (lf 1105927)) (node (lf 55528357404677) (lf 774708756574732316) (lf 14496563288) (lf 55528357404677)) (node (lf 4228309039) (lf 98965710602256) (lf 4228309039) (lf 4228309039)) (node (lf 6376054815) (lf 8855256905078282829868) (lf 6376054815) (lf 6376054815))) (node (node (lf 95118293049483) (lf 3178789) (lf 1098955283483230220) (lf 95118293049483)) (node (lf 11068532857727317475340) (lf 954857684640227372) (lf 936856486444400708) (lf 11068532857727317475340)) (node (lf 57729259987013) (lf 8264925054926368129048) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 7822239241346715402292) (lf 15638241477) (lf 15638241477))) (node (node (lf 46731190509587) (lf 3391829) (lf 7305793440084505690132) (lf 46731190509587)) (node (lf 16308936883) (lf 900825483422752832) (lf 16308936883) (lf 16308936883)) (node (lf 62127843385361) (lf 6641611578635998052380) (lf 62127843385361) (lf 62127843385361)) (node (lf 1974509) (lf 8265096213702441074752) (lf 1974509) (lf 1974509))) (node (node (lf 31337759301653) (lf 734172510832263184) (lf 127554355527716) (lf 31337759301653)) (node (lf 106115288719541) (lf 1008923970718318627) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164759) (lf 8264925058224903012382) (lf 135804116164759) (lf 135804116164759)) (node (lf 1108019665060905138) (lf 15570526312) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 11208351879) (lf 3162371) (lf 9076734907762302648328) (lf 11208351879)) (node (lf 11745419399) (lf 963877533110681628) (lf 7305658340891777351716) (lf 11745419399)) (node (lf 9371810785588483047582) (lf 8265042144118633463824) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 12987084341976316444752) (lf 131952938975276) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 25840603750411) (lf 3506477) (lf 129751902421006) (lf 25840603750411)) (node (lf 25841409253391) (lf 954858784151855150) (lf 118759068008536) (lf 25841409253391)) (node (lf 57729796874249) (lf 8264961083723387158552) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798663) (lf 116560312827956) (lf 7986798663) (lf 7986798663))) (node (node (lf 117108525703317) (lf 3408225) (lf 1044916486001197076) (lf 117108525703317)) (node (lf 93089501971846011145191444) (lf 1080969471201927232) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14295916691) (lf 9371756723147742019612) (lf 14295916691) (lf 14295916691)) (node (lf 13503584177088541540398) (lf 8855401035659521736776) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 119309428007063) (lf 954852740864573456) (lf 11141120038) (lf 119309428007063)) (node (lf 1581241) (lf 5829855753602429288464) (lf 1581241) (lf 1581241)) (node (lf 48934106505241) (lf 8264961087021922041886) (lf 48934106505241) (lf 48934106505241)) (node (lf 16443547861) (lf 108860242092102) (lf 16443547861) (lf 16443547861)))))) (node (node (node (node (node (lf 155653) (lf 2023543) (lf 134150821511284) (lf 155653)) (node (lf 972861642219094152) (lf 1008895936393117712) (lf 14496956504) (lf 972861642219094152)) (node (lf 499739) (lf 7084234350616960499728) (lf 499739) (lf 499739)) (node (lf 12691792317210438565960) (lf 7822284265248361283614) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 1122313) (lf 3260675) (lf 972852294893371400) (lf 1122313)) (node (lf 100617059360903) (lf 1144003926019784732) (lf 891809494249029668) (lf 100617059360903)) (node (lf 11806492703664705601592) (lf 139647641436176) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15101313232) (lf 9371900847131911159852) (lf 15101313232) (lf 15101313232))) (node (node (lf 96216999387275) (lf 3375413) (lf 6125057700878335901710) (lf 96216999387275)) (node (lf 11142328850567594852366) (lf 1144009973803499566) (lf 134152230797428) (lf 11142328850567594852366)) (node (lf 128106595147973) (lf 7822284261949826400280) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 8265096207105371308084) (lf 15638257863) (lf 15638257863))) (node (node (lf 117110136348821) (lf 3539297) (lf 107762206408726) (lf 117110136348821)) (node (lf 103916265447573) (lf 13422362659) (lf 103916265447573) (lf 103916265447573)) (node (lf 1744981) (lf 8264961085922410414108) (lf 1744981) (lf 1744981)) (node (lf 140203907735727) (lf 139652204838996) (lf 140203907735727) (lf 140203907735727)))) (node (node (node (lf 1204363) (lf 140204310323415) (lf 7231799291609604079624) (lf 1204363)) (node (lf 103914386137229) (lf 783715955561054232) (lf 12349079608) (lf 103914386137229)) (node (lf 1564827) (lf 9371648630159615164432) (lf 1564827) (lf 1564827)) (node (lf 15101272217) (lf 9371900839435329765406) (lf 15101272217) (lf 15101272217))) (node (node (lf 9731907717) (lf 3211535) (lf 114358605185036) (lf 9731907717)) (node (lf 12416589961) (lf 10603749406) (lf 9076680879959936892964) (lf 12416589961)) (node (lf 1663171) (lf 8264843990133075312664) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 7379562416274619760686) (lf 1925349) (lf 1925349))) (node (node (lf 44531361882121) (lf 3506491) (lf 82473304375316) (lf 44531361882121)) (node (lf 106114751783085) (lf 954870335466537012) (lf 7969930296323065118788) (lf 106114751783085)) (node (lf 8560262142083443769540) (lf 9371900836136794882072) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789404873) (lf 7896107283534492270646) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 30238650327059) (lf 3375473) (lf 936845489583292438) (lf 30238650327059)) (node (lf 65424767508503) (lf 14227767363) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311307415701) (lf 131951865233436) (lf 119311307415701) (lf 119311307415701)) (node (lf 70926084186217) (lf 85221279006728) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 4630814725) (lf 135255501242552) (lf 135249057988616) (lf 4630814725)) (node (lf 303139) (lf 954870333587488792) (lf 118761215164496) (lf 303139)) (node (lf 12685058221) (lf 9371720687753653223440) (lf 12685058221) (lf 12685058221)) (node (lf 1728667) (lf 7084360466799689891884) (lf 1728667) (lf 1728667))) (node (node (lf 7453250302387237781643) (lf 3391773) (lf 9076536751577721241612) (lf 7453250302387237781643)) (node (lf 11745452171) (lf 810742494416699427) (lf 891803994274971686) (lf 11745452171)) (node (lf 98531217821732469624815622) (lf 6715389545532692463640) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315726437) (lf 8265096203806836424750) (lf 7315726437) (lf 7315726437))) (node (node (lf 936845489248239752) (lf 3227975) (lf 134150351650836) (lf 936845489248239752)) (node (lf 16174817457) (lf 954863182198366262) (lf 1098987169320435782) (lf 16174817457)) (node (lf 14027366541) (lf 8264852999531353325596) (lf 14027366541) (lf 14027366541)) (node (lf 1941613) (lf 109964048269376) (lf 1941613) (lf 1941613))) (node (node (lf 100615985488007) (lf 3408255) (lf 9076734915458884042774) (lf 100615985488007)) (node (lf 9076626847213796245654) (lf 963886874261880899) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038389123694614) (lf 7822194193255813709854) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1085498367919587536) (lf 1441915) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 1543626759) (lf 115457101795695841518534718) (lf 9002893888271801679880) (lf 1543626759)) (node (lf 11611185285) (lf 819744752848519196) (lf 130857722298476) (lf 11611185285)) (node (lf 8523341855) (lf 100065222246416) (lf 8523341855) (lf 8523341855)) (node (lf 17114587351) (lf 7896071249239915102252) (lf 17114587351) (lf 17114587351))) (node (node (lf 10537279629) (lf 3326245) (lf 6051207674188580175886) (lf 10537279629)) (node (lf 130303739125901) (lf 1080971124496269356) (lf 936857585956028486) (lf 130303739125901)) (node (lf 57730333745223) (lf 7379508360984463310872) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547813) (lf 7379562419573154644020) (lf 16443547813) (lf 16443547813))) (node (node (lf 46731190509573) (lf 3408215) (lf 8560181044298291658772) (lf 46731190509573)) (node (lf 1482805) (lf 13087801408) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 8264925057125391384604) (lf 16174948553) (lf 16174948553)) (node (lf 1941677) (lf 9371909865326282195008) (lf 1941677) (lf 1941677))) (node (node (lf 31337759285257) (lf 878297594512916496) (lf 11006902308) (lf 31337759285257)) (node (lf 106115288719513) (lf 1080981571400237142) (lf 106115288719513) (lf 106115288719513)) (node (lf 8191327264458147414166) (lf 98966650126366) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1675403390463148084) (lf 16509788278) (lf 1675403390463148084) (lf 1675403390463148084))))) (node (node (node (node (lf 155659) (lf 13798732086116386390070) (lf 7969624018563054534664) (lf 155659)) (node (lf 972878684850651272) (lf 1080971122617221136) (lf 16376004724) (lf 972878684850651272)) (node (lf 516123) (lf 8855121781696298680336) (lf 516123) (lf 516123)) (node (lf 119311441764505) (lf 109961766567966) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 9739988966106397196292) (lf 3350935) (lf 1044909888931430408) (lf 9739988966106397196292)) (node (lf 12416508069) (lf 783713201077731358) (lf 1107982276363206692) (lf 12416508069)) (node (lf 106115691389105) (lf 8855446040869469945872) (lf 106115691389105) (lf 106115691389105)) (node (lf 942181) (lf 9371954890327439704108) (lf 942181) (lf 942181))) (node (node (lf 96217938911371) (lf 3506485) (lf 7305649321597894688782) (lf 96217938911371)) (node (lf 131403519221931) (lf 878301994975412276) (lf 8560172056890246201400) (lf 131403519221931)) (node (lf 114912455614601) (lf 9371810764144247308312) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911015) (lf 8855401024664405458996) (lf 16040911015) (lf 16040911015))) (node (node (lf 7822230218758660702340) (lf 3342691) (lf 130851950936086) (lf 7822230218758660702340)) (node (lf 134702322458773) (lf 954873077803057219) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327403610133) (lf 7822284264148849655836) (lf 64327403610133) (lf 64327403610133)) (node (lf 9372026984762366017710) (lf 131956428636256) (lf 9372026984762366017710) (lf 9372026984762366017710)))) (node (node (node (lf 1597587) (lf 16577896665) (lf 675614719486377992) (lf 1597587)) (node (lf 846763051944411276) (lf 819738699561877528) (lf 127556503011396) (lf 846763051944411276)) (node (lf 855787295240175770) (lf 6715326490739862650896) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 761939) (lf 8855446048566051340318) (lf 761939) (lf 761939))) (node (node (lf 13490004101) (lf 3457297) (lf 135249326424076) (lf 13490004101)) (node (lf 828759099600830600) (lf 963859941058854942) (lf 9002902910864219226148) (lf 828759099600830600)) (node (lf 11953868501719538221060) (lf 6420178589958019465240) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1925351) (lf 8265006131814288850990) (lf 1925351) (lf 1925351))) (node (node (lf 1225023080250834952) (lf 3408193) (lf 7674521155976508391444) (lf 1225023080250834952)) (node (lf 11879702673) (lf 1080962874132160564) (lf 8560262135479863541828) (lf 11879702673)) (node (lf 8560262142083443769480) (lf 8855446045267516456984) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908965) (lf 123157516910646) (lf 1908965) (lf 1908965))) (node (node (lf 84023517546404981246148614) (lf 3195253) (lf 7231952421693516349462) (lf 84023517546404981246148614)) (node (lf 65424633159703) (lf 14362894422) (lf 65424633159703) (lf 65424633159703)) (node (lf 972894631594852500) (lf 8855392004271011168284) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13577380161132323242088) (lf 10403037198) (lf 13577380161132323242088) (lf 13577380161132323242088)))) (node (node (node (lf 13221568645) (lf 16443613373) (lf 936845488643768328) (lf 13221568645)) (node (lf 1351843) (lf 1080971123154092056) (lf 134154378182736) (lf 1351843)) (node (lf 1548461) (lf 95667175669776) (lf 1548461) (lf 1548461)) (node (lf 6510321693) (lf 8264952087519248678956) (lf 6510321693) (lf 6510321693))) (node (node (lf 15944059559941) (lf 3522845) (lf 972874285931233292) (lf 15944059559941)) (node (lf 1417261) (lf 864785690750451747) (lf 891813893100847160) (lf 1417261)) (node (lf 963880284776317062) (lf 7822194189957278826520) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693605) (lf 8855401021365870575662) (lf 7315693605) (lf 7315693605))) (node (node (lf 12013707411) (lf 3375433) (lf 792723704303091732) (lf 12013707411)) (node (lf 1466419) (lf 1008906383028650038) (lf 9076843033735778336848) (lf 1466419)) (node (lf 114362766885004) (lf 6715389547731715719196) (lf 114362766885004) (lf 114362766885004)) (node (lf 1639371844329701420) (lf 9371846814931498893376) (lf 1639371844329701420) (lf 1639371844329701420))) (node (node (lf 7895918115861830975622) (lf 3539327) (lf 91270471270436) (lf 7895918115861830975622)) (node (lf 35737953558581) (lf 1080980469741125716) (lf 35737953558581) (lf 35737953558581)) (node (lf 122610110881991) (lf 9371720695450234617886) (lf 122610110881991) (lf 122610110881991)) (node (lf 1085497268139327664) (lf 13153894427) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 4764917767) (lf 140203706269886) (lf 7969885227341442498568) (lf 4764917767)) (node (lf 8412526040113556504708) (lf 900827138327379996) (lf 15972958318) (lf 8412526040113556504708)) (node (lf 17114341567) (lf 9371765723749927010320) (lf 17114341567) (lf 17114341567)) (node (lf 1843297) (lf 109962706092076) (lf 1843297) (lf 1843297))) (node (node (lf 11610988677) (lf 3260711) (lf 11812323342) (lf 11610988677)) (node (lf 6936768500368374268044) (lf 819750800632234030) (lf 972891880533196880) (lf 6936768500368374268044)) (node (lf 57729796874309) (lf 8264952076524132401176) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 8855301945472603127860) (lf 7449944167) (lf 7449944167))) (node (node (lf 86321931657363) (lf 3277145) (lf 8560226080294565445652) (lf 86321931657363)) (node (lf 29140480991253) (lf 954870336271843392) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948497) (lf 7084360458003596869660) (lf 16174948497) (lf 16174948497)) (node (lf 69826572574767) (lf 116561655005256) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10330573011789929414664) (lf 864780748316999696) (lf 108862791794726) (lf 10330573011789929414664)) (node (lf 12416639129) (lf 1144037461594194016) (lf 12416639129) (lf 12416639129)) (node (lf 9076798001593970114710) (lf 8855247890182446678046) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007283) (lf 91269868027942) (lf 2007283) (lf 2007283))))) (node (node (node (node (lf 1138821) (lf 16577880247) (lf 6789068426640514777096) (lf 1138821)) (node (lf 1302683) (lf 734172511369134104) (lf 108863999754296) (lf 1302683)) (node (lf 1007659) (lf 6420169578360718196752) (lf 1007659) (lf 1007659)) (node (lf 119311441666201) (lf 116558836432926) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 9740205143287027277830) (lf 3547567) (lf 81373255860236) (lf 9740205143287027277830)) (node (lf 15637815463) (lf 819744752982736926) (lf 7969822192339821985828) (lf 15637815463)) (node (lf 106115624272048) (lf 6346382606463792283672) (lf 106115624272048) (lf 106115624272048)) (node (lf 942183) (lf 8264952088618760306734) (lf 942183) (lf 942183))) (node (node (lf 783705509597364358) (lf 3424567) (lf 9076536752677232869390) (lf 783705509597364358)) (node (lf 131403384938639) (lf 900818892459933748) (lf 8560181064089500958776) (lf 131403384938639)) (node (lf 119311039013061) (lf 9371846792941266337816) (lf 119311039013061) (lf 119311039013061)) (node (lf 9076870068535266164902) (lf 9372026952319524274228) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 17044108140563) (lf 3260777) (lf 792723704437309462) (lf 17044108140563)) (node (lf 9002839869819446395028) (lf 963880284506996808) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632852) (lf 9371810766343270563868) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144045712696983726) (lf 9371909876321398472788) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 1409359877) (lf 16577667257) (lf 107761266884616) (lf 1409359877)) (node (lf 10551960982613777399830) (lf 900809545872900120) (lf 13154385988) (lf 10551960982613777399830)) (node (lf 4362575901) (lf 8264852992934283558928) (lf 4362575901) (lf 4362575901)) (node (lf 1007711) (lf 6715398563727063498796) (lf 1007711) (lf 1007711))) (node (node (lf 13490135177) (lf 3195157) (lf 6789140486433576091660) (lf 13490135177)) (node (lf 1044936280432214152) (lf 1008913529518686238) (lf 972867688056160292) (lf 1044936280432214152)) (node (lf 14295834821) (lf 7379409281792660979736) (lf 14295834821) (lf 14295834821)) (node (lf 1990891) (lf 8855337970971087274030) (lf 1990891) (lf 1990891))) (node (node (lf 114910844559503) (lf 3522881) (lf 101165002326036) (lf 114910844559503)) (node (lf 132503030849681) (lf 1144021519816441908) (lf 7969930297422576746566) (lf 132503030849681)) (node (lf 1925323) (lf 6420178592157042720796) (lf 1925323) (lf 1925323)) (node (lf 1908937) (lf 8265096208204882935862) (lf 1908937) (lf 1908937))) (node (node (lf 87421443301511) (lf 3252619) (lf 7674728322658879438870) (lf 87421443301511)) (node (lf 101717107859607) (lf 16107044899) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 9371909845535072895004) (lf 1761367) (lf 1761367)) (node (lf 132507192107241) (lf 96766956363796) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 11074183301) (lf 1933500) (lf 7231952413996934955016) (lf 11074183301)) (node (lf 1351717) (lf 734173611149213724) (lf 129756868477016) (lf 1351717)) (node (lf 4362592303) (lf 9371729694952907980816) (lf 4362592303) (lf 4362592303)) (node (lf 8523620447) (lf 100067101294636) (lf 8523620447) (lf 8523620447))) (node (node (lf 9887652990688889487364) (lf 3473695) (lf 7969930265536739541004) (lf 9887652990688889487364)) (node (lf 59926403915789) (lf 11543273516) (lf 1107986675215024184) (lf 59926403915789)) (node (lf 1646665) (lf 9371720692151699734552) (lf 1646665) (lf 1646665)) (node (lf 107598678076773038304034852) (lf 9372026949020989390894) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 7748434236364146507923) (lf 3211601) (lf 9076536755975767752724) (lf 7748434236364146507923)) (node (lf 7717969971) (lf 1144014371850010678) (lf 1098997064925085784) (lf 7717969971)) (node (lf 1712209) (lf 8264916049926136627228) (lf 1712209) (lf 1712209)) (node (lf 15906726061) (lf 131954281152576) (lf 15906726061) (lf 15906726061))) (node (node (lf 7896026205551422750854) (lf 734170311808974864) (lf 108862657576996) (lf 7896026205551422750854)) (node (lf 1405154423445291032) (lf 1144030864524427348) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 135804250415255) (lf 95668115193886) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443662515) (lf 13288824902) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11208302727) (lf 70927023611969) (lf 7969930263337716285448) (lf 11208302727)) (node (lf 10847144907794593103878) (lf 954852741669879836) (lf 792724804888477732) (lf 10847144907794593103878)) (node (lf 12819226783) (lf 8265006115321614434320) (lf 12819226783) (lf 12819226783)) (node (lf 12987084341976450695256) (lf 116559775957036) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 17043571204107) (lf 3391789) (lf 114358739402766) (lf 17043571204107)) (node (lf 8707709974640019669132) (lf 11677491246) (lf 1044953872617767000) (lf 8707709974640019669132)) (node (lf 57729259970569) (lf 7379517368183718068248) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986864231) (lf 8265042163909842763828) (lf 7986864231) (lf 7986864231))) (node (node (lf 117108525670547) (lf 3539291) (lf 8707836061681529323540) (lf 117108525670547)) (node (lf 64325255864341) (lf 1008911876090257472) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167571) (lf 7896017197248293535772) (lf 5839167571) (lf 5839167571)) (node (lf 110621361578709332567834670) (lf 139651399532616) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 101715094462613) (lf 10939924496) (lf 129753513033766) (lf 101715094462613)) (node (lf 1515701) (lf 1144046255204073539) (lf 1515701) (lf 1515701)) (node (lf 48934106603545) (lf 100066161770526) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007269) (lf 1044936276874952760) (lf 2007269) (lf 2007269))))) (node (node (node (node (lf 1138823) (lf 16577781975) (lf 8559955857719852957704) (lf 1138823)) (node (lf 10478020865789331144716) (lf 711652308504789016) (lf 129754720993336) (lf 10478020865789331144716)) (node (lf 1548459) (lf 85771570872336) (lf 1548459) (lf 1548459)) (node (lf 119311307448473) (lf 139648580960286) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 110510650499207) (lf 3293449) (lf 91268860657676) (lf 110510650499207)) (node (lf 11879620745) (lf 878307491057238046) (lf 7305793448880598712356) (lf 11879620745)) (node (lf 614467) (lf 7084252369413516525592) (lf 614467) (lf 614467)) (node (lf 876579) (lf 7896026214343152943150) (lf 876579) (lf 876579))) (node (node (lf 1187857) (lf 3359035) (lf 972874286065451022) (lf 1187857)) (node (lf 8781505959783715651726) (lf 12080144436) (lf 7969885260326791331908) (lf 8781505959783715651726)) (node (lf 119310502109321) (lf 131951596797976) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621353597059760200) (lf 7896071254737473241142) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 47830836387863) (lf 3244397) (lf 8560027923010472411158) (lf 47830836387863)) (node (lf 31339772796967) (lf 1144024264971190339) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311307530437) (lf 9371846795140289593372) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856946257) (lf 9371954913417183887446) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 2483134469) (lf 135256306680024) (lf 127552476479496) (lf 2483134469)) (node (lf 999886538786652302) (lf 10201096216) (lf 129755660517446) (lf 999886538786652302)) (node (lf 12953559221) (lf 94567664025616) (lf 12953559221) (lf 12953559221)) (node (lf 1827027) (lf 8264925065921484406828) (lf 1827027) (lf 1827027))) (node (node (lf 9597722763) (lf 3326231) (lf 8560027917512914272268) (lf 9597722763)) (node (lf 7181017131) (lf 1144003926154002462) (lf 828759099599945766) (lf 7181017131)) (node (lf 14295801989) (lf 8264852997332330070040) (lf 14295801989) (lf 14295801989)) (node (lf 1990819) (lf 123156980039726) (lf 1990819) (lf 1990819))) (node (node (lf 936828446616682632) (lf 3293509) (lf 118757188632596) (lf 936828446616682632)) (node (lf 106114751766673) (lf 12215148598) (lf 8707836089169320017990) (lf 106114751766673)) (node (lf 14027415693) (lf 7379409283991684235292) (lf 14027415693) (lf 14027415693)) (node (lf 15906726091) (lf 8855401025763917086774) (lf 15906726091) (lf 15906726091))) (node (node (lf 118207768879239) (lf 3219847) (lf 8560181045397803286550) (lf 118207768879239)) (node (lf 135801968320663) (lf 17046683683) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 6420241643651337650206) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507191877809) (lf 11007123492) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1006706695) (lf 115457138711704186634747998) (lf 7305793433487435923464) (lf 1006706695)) (node (lf 10773132750418740527108) (lf 783715955829489692) (lf 129757942218856) (lf 10773132750418740527108)) (node (lf 4228309023) (lf 7822230214356251344912) (lf 4228309023) (lf 4228309023)) (node (lf 8523603999) (lf 9371765739143089799212) (lf 8523603999) (lf 8523603999))) (node (node (lf 10537246859) (lf 3195173) (lf 81373390077966) (lf 10537246859)) (node (lf 11068532865973856059404) (lf 963864884029186092) (lf 972885283463430212) (lf 11068532865973856059404)) (node (lf 40136939708425) (lf 8855220865286147522584) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 7896026217641687826484) (lf 16443613413) (lf 16443613413))) (node (node (lf 29139004497941) (lf 3424597) (lf 7674728321559367811092) (lf 29139004497941)) (node (lf 12282388627) (lf 900827140743299136) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192721) (lf 6715398554930970476572) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177901) (lf 8855392024062220468288) (lf 16175177901) (lf 16175177901))) (node (node (lf 48929945346069) (lf 878287698908119056) (lf 129753378816036) (lf 48929945346069)) (node (lf 12416639157) (lf 1008923975214694486) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 8855220868584682405918) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007157) (lf 16375832692) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13355835527) (lf 3187075) (lf 936823497874341896) (lf 13355835527)) (node (lf 15503581351) (lf 1008895937198424092) (lf 7969741127546529169444) (lf 15503581351)) (node (lf 1581121) (lf 116557896908816) (lf 1581121) (lf 1581121)) (node (lf 123710025179345) (lf 139649520484396) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 25840603750407) (lf 3359023) (lf 130851414065166) (lf 25840603750407)) (node (lf 61026049777679) (lf 963865988708352046) (lf 1062977067220303976) (lf 61026049777679)) (node (lf 57730333745161) (lf 8855256894083166552088) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798631) (lf 117659824472116) (lf 7986798631) (lf 7986798631))) (node (node (lf 99516071190661) (lf 3440993) (lf 90170020102166) (lf 99516071190661)) (node (lf 93091568025198314593337380) (lf 1080971125838446656) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309215443) (lf 7084369465202851627036) (lf 16309215443) (lf 16309215443)) (node (lf 140203907735787) (lf 9371909869724328706120) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 119307280490633) (lf 954842291477438480) (lf 12349472824) (lf 119307280490633)) (node (lf 12953526425) (lf 6346364587667236257808) (lf 12953526425) (lf 12953526425)) (node (lf 53332287332425) (lf 8855256897381701435422) (lf 53332287332425) (lf 53332287332425)) (node (lf 16443547829) (lf 114359612211280) (lf 16443547829) (lf 16443547829)))))) (node (node (node (node (node (lf 548869) (lf 69826975260727) (lf 76974940848136) (lf 548869)) (node (lf 972878684850667668) (lf 1008885487811190800) (lf 15570698344) (lf 972878684850667668)) (node (lf 1007677) (lf 7379382255796850196496) (lf 1007677) (lf 1007677)) (node (lf 12691792317210304249880) (lf 8265006123018195828766) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 13745036271623) (lf 3285391) (lf 8707908112678497615880) (lf 13745036271623)) (node (lf 127005875364007) (lf 1144021518205829148) (lf 972874287541846052) (lf 127005875364007)) (node (lf 1441222253865320508) (lf 8265096187314162008080) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 15101264080) (lf 8855401020266358947884) (lf 15101264080) (lf 15101264080))) (node (node (lf 87420906365063) (lf 3391797) (lf 792723703900438542) (lf 87420906365063)) (node (lf 11142328850567594819598) (lf 1144009971319988270) (lf 135251742425206) (lf 11142328850567594819598)) (node (lf 110514274869385) (lf 7896071238244798824472) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 8855392017465150701620) (lf 15638257831) (lf 15638257831))) (node (node (lf 6641530511650192507012) (lf 3162467) (lf 108861718052886) (lf 6641530511650192507012)) (node (lf 101716973625493) (lf 13423108168) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610195) (lf 9371765730346996776988) (lf 64327403610195) (lf 64327403610195)) (node (lf 140203773485231) (lf 123159664394326) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 1335435) (lf 140204310192311) (lf 7305586267904576503816) (lf 1335435)) (node (lf 86321998758028) (lf 810737553325326360) (lf 108864805060676) (lf 86321998758028)) (node (lf 1466539) (lf 6346391609265000529936) (lf 1466539) (lf 1466539)) (node (lf 14564270233) (lf 8265105202209998159902) (lf 14564270233) (lf 14564270233))) (node (node (lf 110510650499205) (lf 3244303) (lf 118756651761676) (lf 110510650499205)) (node (lf 15637881009) (lf 13087522846) (lf 882795695508586532) (lf 15637881009)) (node (lf 1728707) (lf 8855139800492854706200) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 105564793733166) (lf 1990885) (lf 1990885))) (node (node (lf 1224988445433233416) (lf 3522875) (lf 6789077440436839301140) (lf 1224988445433233416)) (node (lf 97318524526737) (lf 963869282075697204) (lf 8560226106682844512324) (lf 97318524526737)) (node (lf 7969930299079227113608) (lf 8265105198911463276568) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257865) (lf 8265042165009354391606) (lf 15638257865) (lf 15638257865))) (node (node (lf 47830836371475) (lf 3457393) (lf 972874286602321942) (lf 47830836371475)) (node (lf 30239992635415) (lf 14228676692) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704738771093) (lf 139648446742556) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129722695761) (lf 10403020812) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 9463472261) (lf 134155989614776) (lf 9127854088) (lf 9463472261)) (node (lf 319523) (lf 963853888912908312) (lf 127557308317776) (lf 319523)) (node (lf 12685058205) (lf 6641611572038928285712) (lf 12685058205) (lf 12685058205)) (node (lf 1663131) (lf 98967589650476) (lf 1663131) (lf 1663131))) (node (node (lf 1155085) (lf 3440925) (lf 738667313292935180) (lf 1155085)) (node (lf 15772016811) (lf 810742501865848876) (lf 936839990548758566) (lf 15772016811)) (node (lf 127008023060679) (lf 7084324427007554584600) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852597349) (lf 8855392014166615818286) (lf 7852597349) (lf 7852597349))) (node (node (lf 1204243) (lf 3260743) (lf 135249863294996) (lf 1204243)) (node (lf 16174686353) (lf 954870335600754742) (lf 8560262142076933308496) (lf 16174686353)) (node (lf 15906513037) (lf 8855148809891132719132) (lf 15906513037) (lf 15906513037)) (node (lf 1639371844329750628) (lf 7896107289032050409536) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 118208171532423) (lf 3441023) (lf 936831194455736342) (lf 118208171532423)) (node (lf 9076653869361651826838) (lf 963886881576763476) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748167) (lf 7895981169550786134046) (lf 119311441748167) (lf 119311441748167)) (node (lf 1085498367919587504) (lf 12348489755) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 2617368583) (lf 140204243271902) (lf 9076680864566774104072) (lf 2617368583)) (node (lf 15369281669) (lf 878301993364799516) (lf 135255768875116) (lf 15369281669)) (node (lf 12953575607) (lf 7822239221555506102288) (lf 12953575607) (lf 12953575607)) (node (lf 14967038111) (lf 8265006130714777223212) (lf 14967038111) (lf 14967038111))) (node (node (lf 11611021453) (lf 3162407) (lf 792716007318929422) (lf 11611021453)) (node (lf 97318390243469) (lf 1144008874291871788) (lf 972886382975057990) (lf 97318390243469)) (node (lf 48933166964745) (lf 98966247473176) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369543845) (lf 105565196386356) (lf 15369543845) (lf 15369543845))) (node (node (lf 46732801187861) (lf 3424599) (lf 8781541973183208931348) (lf 46732801187861)) (node (lf 31339638579237) (lf 954868679756480547) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027399313) (lf 8855220867485170778140) (lf 14027399313) (lf 14027399313)) (node (lf 1957999) (lf 8855446067257749012544) (lf 1957999) (lf 1957999))) (node (node (lf 48929945329673) (lf 810737552788455440) (lf 11812519974) (lf 48929945329673)) (node (lf 12953526455) (lf 1144031961552699459) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061571222) (lf 7822230222052832739358) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13724904574675183108148) (lf 1269888) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 548883) (lf 13798700558169410289718) (lf 78074452492296) (lf 548883)) (node (lf 237595) (lf 1144003925214478352) (lf 16510222454) (lf 237595)) (node (lf 1007679) (lf 9371630615761105649680) (lf 1007679) (lf 1007679)) (node (lf 15101272279) (lf 7896107270340352737310) (lf 15101272279) (lf 15101272279))) (node (node (lf 79791760533807327459983364) (lf 3449251) (lf 1098953084459974664) (lf 79791760533807327459983364)) (node (lf 11208532105) (lf 810737553727979550) (lf 96768030146596) (lf 11208532105)) (node (lf 869299194305118384) (lf 9371954874934276915216) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 827459) (lf 9372026947921477763116) (lf 827459) (lf 827459))) (node (node (lf 96217938911367) (lf 3522869) (lf 7969732108252646506510) (lf 96217938911367)) (node (lf 97318524477583) (lf 864790088797028387) (lf 9076680890955053170744) (lf 97318524477583)) (node (lf 128107668906183) (lf 109961363914776) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781959) (lf 9371909858729212428340) (lf 16577781959) (lf 16577781959))) (node (node (lf 7822230220957683957892) (lf 3539301) (lf 135249997512726) (lf 7822230220957683957892)) (node (lf 6936804533563976614036) (lf 954873085252239432) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 7896071240443822080028) (lf 64327135043605) (lf 64327135043605)) (node (lf 1080995317913796782) (lf 139653010145376) (lf 1080995317913796782) (lf 1080995317913796782)))) (node (node (node (lf 7158066364012550996100) (lf 16577896633) (lf 90169080578056) (lf 7158066364012550996100)) (node (lf 1302559) (lf 878301993096364056) (lf 129755526299716) (lf 1302559)) (node (lf 1548349) (lf 7084261372214724771856) (lf 1548349) (lf 1548349)) (node (lf 1007709) (lf 9371954882630858309662) (lf 1007709) (lf 1007709))) (node (node (lf 10268844169) (lf 3490065) (lf 9396289548) (lf 10268844169)) (node (lf 1044936280432230564) (lf 963857187447791646) (lf 891802894763343908) (lf 1044936280432230564)) (node (lf 11953940559313576148996) (lf 6641539518842936737816) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990887) (lf 8855301942174068244526) (lf 1990887) (lf 1990887))) (node (node (lf 79724190736521) (lf 3440961) (lf 90169885884436) (lf 79724190736521)) (node (lf 16174686383) (lf 1080971125033140276) (lf 972885280242204740) (lf 16174686383)) (node (lf 8560262142083443753096) (lf 9371954879332323426328) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16175145161) (lf 131953610063926) (lf 16175145161) (lf 16175145161))) (node (node (lf 87421443301523) (lf 3277173) (lf 7305739397988488773654) (lf 87421443301523)) (node (lf 93694038668630720082395158) (lf 15033720928) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098997070630109332) (lf 9371900838335818137628) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 13577312605488510992464) (lf 9530466318) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 10000375941) (lf 1999084) (lf 972874285662797832) (lf 10000375941)) (node (lf 1368227) (lf 1144003925751349272) (lf 135253889826896) (lf 1368227)) (node (lf 1548445) (lf 7822203192758487072784) (lf 1548445) (lf 1548445)) (node (lf 6241820701) (lf 8855247897879028072492) (lf 6241820701) (lf 6241820701))) (node (node (lf 24740152582149) (lf 3359007) (lf 96766419533836) (lf 24740152582149)) (node (lf 24741897609229) (lf 864785697394393132) (lf 936849889374634040) (lf 24741897609229)) (node (lf 1035937878814244998) (lf 7895981166252251250712) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564549) (lf 9371909855430677545006) (lf 7852564549) (lf 7852564549))) (node (node (lf 14161191059) (lf 3195211) (lf 6789140490831622602772) (lf 14161191059)) (node (lf 3691421747) (lf 1008913531129298998) (lf 1044949471350030416) (lf 3691421747)) (node (lf 129756332376204) (lf 7084324429206577840156) (lf 129756332376204) (lf 129756332376204)) (node (lf 16175177963) (lf 116561118134336) (lf 16175177963) (lf 16175177963))) (node (node (lf 7896026205551489900690) (lf 3178881) (lf 11812503588) (lf 7896026205551489900690)) (node (lf 31339772813337) (lf 1080980466318344259) (lf 31339772813337) (lf 31339772813337)) (node (lf 122610110881943) (lf 6715398556030482104350) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986913395) (lf 13154607172) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 4765048839) (lf 1148553160883421374) (lf 8560181037701221892104) (lf 4765048839)) (node (lf 1368103) (lf 10940022812) (lf 135256305746036) (lf 1368103)) (node (lf 12819292335) (lf 7379562399781945344016) (lf 12819292335) (lf 12819292335)) (node (lf 70925010280529) (lf 7896107278036934131756) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 11611119757) (lf 3309863) (lf 101164599672846) (lf 11611119757)) (node (lf 8707709976289488486564) (lf 819750794189783086) (lf 1044949474571255888) (lf 8707709976289488486564)) (node (lf 44535120437257) (lf 8855247886883911794712) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986815079) (lf 9371810779537410097204) (lf 7986815079) (lf 7986815079))) (node (node (lf 99516071190675) (lf 3359067) (lf 9076734914359372414996) (lf 99516071190675)) (node (lf 64324987412517) (lf 963875884313002048) (lf 64324987412517) (lf 64324987412517)) (node (lf 132506252353737) (lf 7379508363183486566428) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826438324271) (lf 117661166649416) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10330573028832560988180) (lf 864770297789153296) (lf 114360350015526) (lf 10330573028832560988180)) (node (lf 12953526453) (lf 1144037459110920259) (lf 12953526453) (lf 12953526453)) (node (lf 1777753) (lf 9371756724247253647390) (lf 1777753) (lf 1777753)) (node (lf 16443662549) (lf 101166881374235) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 1204357) (lf 17114783975) (lf 7231790284410349322248) (lf 1204357)) (node (lf 1269907) (lf 702645109250031640) (lf 114361557975096) (lf 1269907)) (node (lf 94905178124558540946620442) (lf 6641530507245635469328) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14564384921) (lf 117658348077086) (lf 14564384921) (lf 14564384921))) (node (node (lf 9740205143287027277828) (lf 3178761) (lf 6051198665889813790732) (lf 9740205143287027277828)) (node (lf 12416508041) (lf 819741998096760862) (lf 8560118002699601379364) (lf 12416508041)) (node (lf 106115490054320) (lf 6420169582758764707864) (lf 106115490054320) (lf 106115490054320)) (node (lf 843843) (lf 7084369475098456277038) (lf 843843) (lf 843843))) (node (node (lf 783713206245908618) (lf 3178809) (lf 738668412804562958) (lf 783713206245908618)) (node (lf 7010555477762724118670) (lf 900818886352986164) (lf 8560226100085774745656) (lf 7010555477762724118670)) (node (lf 128107132035269) (lf 116558433779736) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 7379562420672666271798) (lf 1908841) (lf 1908841))) (node (node (lf 30238247673875) (lf 3309929) (lf 6789140491931134230550) (lf 30238247673875)) (node (lf 9002857884217955877012) (lf 1008916278633300040) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974708232082422267924) (lf 109961632350236) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1974385) (lf 8855446078252865290324) (lf 1974385) (lf 1974385)))) (node (node (node (lf 2483101701) (lf 16443580633) (lf 108860778528776) (lf 2483101701)) (node (lf 10551960982613777399822) (lf 900803493190197272) (lf 114362497499206) (lf 10551960982613777399822)) (node (lf 4094074925) (lf 8855148803294062952464) (lf 4094074925) (lf 4094074925)) (node (lf 778267) (lf 7084333445201925619756) (lf 778267) (lf 778267))) (node (node (lf 7379382255801213173892) (lf 3277077) (lf 7231862344203410636812) (lf 7379382255801213173892)) (node (lf 1400875) (lf 1080953531370700830) (lf 9003056033251550101540) (lf 1400875)) (node (lf 13490495621) (lf 86871619387416) (lf 13490495621) (lf 13490495621)) (node (lf 1925315) (lf 9371846805035894243374) (lf 1925315) (lf 1925315))) (node (node (lf 97316510998665) (lf 3547567) (lf 107762072190996) (lf 97316510998665)) (node (lf 12953460909) (lf 864791194952532022) (lf 8560226107782356140102) (lf 12953460909)) (node (lf 1663115) (lf 6641539521041959993372) (lf 1663115) (lf 1663115)) (node (lf 1925227) (lf 8855392018564662329398) (lf 1925227) (lf 1925227))) (node (node (lf 100615985504407) (lf 3342711) (lf 8560172038198548529174) (lf 100615985504407)) (node (lf 100617327796375) (lf 16107462768) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254343) (lf 8855446047466539712540) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507192107217) (lf 10403102742) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 13221666949) (lf 16376496316) (lf 7305739390291907379208) (lf 13221666949)) (node (lf 29140078338053) (lf 711654507528044572) (lf 130856380121176) (lf 29140078338053)) (node (lf 4362592287) (lf 6715425569931664982032) (lf 4362592287) (lf 4362592287)) (node (lf 6510338079) (lf 7896026213243641315372) (lf 6510338079) (lf 6510338079))) (node (node (lf 86321394720907) (lf 3490079) (lf 8781623033578455236620) (lf 86321394720907)) (node (lf 11068316684945203691532) (lf 13087637548) (lf 101166881964088) (lf 11068316684945203691532)) (node (lf 44535120453701) (lf 6641611576436974796824) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 7084369478396991160372) (lf 15906709733) (lf 15906709733))) (node (node (lf 1220629) (lf 3293521) (lf 828759098391986196) (lf 1220629)) (node (lf 12282405043) (lf 1144014369366499382) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192777) (lf 8855211860285916020764) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906726061) (lf 139650862661696) (lf 15906726061) (lf 15906726061))) (node (node (lf 1253401) (lf 684626312694005776) (lf 114360215797796) (lf 1253401)) (node (lf 1405158271937331224) (lf 1144030862041055299) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 135804116164807) (lf 7822203200455068467230) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880275) (lf 13288562758) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 13355786375) (lf 70926084087873) (lf 8560226073697495678984) (lf 13355786375)) (node (lf 10847144912192639614982) (lf 954870333855924252) (lf 6789149506826970382372) (lf 10847144912192639614982)) (node (lf 17114325167) (lf 9371810759746200797200) (lf 17114325167) (lf 17114325167)) (node (lf 12987084341976450695248) (lf 117659287601196) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 17043571204103) (lf 3440941) (lf 118756785979406) (lf 17043571204103)) (node (lf 8707709976289488437388) (lf 13087653934) (lf 1062968271127281752) (lf 8707709976289488437388)) (node (lf 57730333810761) (lf 100065759117336) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927751) (lf 8855337974269622157364) (lf 7449927751) (lf 7449927751))) (node (node (lf 86321931657349) (lf 3318163) (lf 8781623037976501747732) (lf 86321931657349)) (node (lf 64325524299813) (lf 1008913531800387648) (lf 64325524299813) (lf 64325524299813)) (node (lf 14430150867) (lf 8264952078723155656732) (lf 14430150867) (lf 14430150867)) (node (lf 13503521126143666995246) (lf 8855392028460266979400) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 119307280507029) (lf 9664225296) (lf 130853024677926) (lf 119307280507029)) (node (lf 12416622745) (lf 1144046259834699888) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348809) (lf 7822239229252087496734) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007253) (lf 107760730013723) (lf 2007253) (lf 2007253))))) (node (node (node (node (lf 1204359) (lf 16577781943) (lf 9002677715489687502856) (lf 1204359)) (node (lf 10478164998020038606868) (lf 878288798956634136) (lf 130854232637496) (lf 10478164998020038606868)) (node (lf 1548443) (lf 7822122127965194256400) (lf 1548443) (lf 1548443)) (node (lf 14564368537) (lf 7896161313535881281566) (lf 14564368537) (lf 14564368537))) (node (node (lf 10268778631) (lf 3326217) (lf 11812306956) (lf 10268778631)) (node (lf 15637815461) (lf 900806791725080606) (lf 7969876235535350530084) (lf 15637815461)) (node (lf 680003) (lf 7379400274593406222360) (lf 680003) (lf 680003)) (node (lf 942147) (lf 8264961095818015064110) (lf 942147) (lf 942147))) (node (node (lf 9346855575561) (lf 3391803) (lf 1071953477867782158) (lf 9346855575561)) (node (lf 8781505959783715618958) (lf 13087703092) (lf 8560181070686570725444) (lf 8781505959783715618958)) (node (lf 128106595131529) (lf 139648178307096) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621357445551800392) (lf 8265006136212335362102) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 30238247673863) (lf 3162479) (lf 9076536757075279380502) (lf 30238247673863)) (node (lf 34638441930791) (lf 1144024269602144328) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311307530389) (lf 116558702215196) (lf 119311307530389) (lf 119311307530389)) (node (lf 70926084202601) (lf 9372026971011221946454) (lf 70926084202601) (lf 70926084202601)))) (node (node (node (lf 4630618117) (lf 135256306679992) (lf 129751499767816) (lf 4630618117)) (node (lf 999903581552459926) (lf 13087473688) (lf 130855172161606) (lf 999903581552459926)) (node (lf 12953559213) (lf 7822194185559232315408) (lf 12953559213) (lf 12953559213)) (node (lf 1827019) (lf 8855220876281263800364) (lf 1827019) (lf 1827019))) (node (node (lf 11476770955) (lf 3408153) (lf 8707601870102859120652) (lf 11476770955)) (node (lf 11745468587) (lf 1144001175226966046) (lf 972874287676063782) (lf 11745468587)) (node (lf 8412670170696942895236) (lf 8855148807692109463576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1597603) (lf 131953073193006) (lf 1597603) (lf 1597603))) (node (node (lf 7674638247921714299016) (lf 3342661) (lf 127553281785876) (lf 7674638247921714299016)) (node (lf 132504104607917) (lf 12214362166) (lf 972886379753832518) (lf 132504104607917)) (node (lf 15906463941) (lf 86871887822876) (lf 15906463941) (lf 15906463941)) (node (lf 15906726059) (lf 9371909859828724056118) (lf 15906726059) (lf 15906726059))) (node (node (lf 118209782161559) (lf 3416479) (lf 891795198181949462) (lf 118209782161559)) (node (lf 7010591510958326464662) (lf 17046986878) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151174) (lf 6641602572536254922782) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507057856689) (lf 11141341222) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1543577607) (lf 115457138711704186634747966) (lf 7674728314962298044424) (lf 1543577607)) (node (lf 10773348923200854310916) (lf 878297595318222876) (lf 130857453863016) (lf 10773348923200854310916)) (node (lf 8523341879) (lf 8264952072126085890064) (lf 8523341879) (lf 8523341879)) (node (lf 15101321431) (lf 7379562415175108132908) (lf 15101321431) (lf 15101321431))) (node (node (lf 86321394720901) (lf 3227941) (lf 6051198666989325418510) (lf 86321394720901)) (node (lf 90673421238057828838834188) (lf 1008900885470511148) (lf 1044942877501489220) (lf 90673421238057828838834188)) (node (lf 48933703852103) (lf 9371729699350954491928) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676933) (lf 8264961099116549947444) (lf 15906676933) (lf 15906676933))) (node (node (lf 46731190542357) (lf 3490133) (lf 8560172037099036901396) (lf 46731190542357)) (node (lf 16308953267) (lf 12885426211) (lf 16308953267) (lf 16308953267)) (node (lf 1513271052884049936) (lf 7084333436405832597532) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 16175177901) (lf 9371900858127027437632) (lf 16175177901) (lf 16175177901))) (node (node (lf 31337759301641) (lf 734173610343907344) (lf 130852890460196) (lf 31337759301641)) (node (lf 101717107974297) (lf 1008923970718318659) (lf 101717107974297) (lf 101717107974297)) (node (lf 122609976533143) (lf 9371729702649489375262) (lf 122609976533143) (lf 122609976533143)) (node (lf 64328208916533) (lf 16375570548) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 11208417415) (lf 3195139) (lf 8560262102494514708488) (lf 11208417415)) (node (lf 12282290311) (lf 1008892084880957468) (lf 8560036937906308562980) (lf 12282290311)) (node (lf 70922862583865) (lf 117657408552976) (lf 70922862583865) (lf 70922862583865)) (node (lf 123709958062288) (lf 7896161321232462676012) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 9961376916589078724614) (lf 3408175) (lf 134149948997646) (lf 9961376916589078724614)) (node (lf 11142112669538808283150) (lf 1008901984982138926) (lf 1071984266475061352) (lf 11142112669538808283150)) (node (lf 99135164195684672269221896) (lf 9371765728147973521432) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6912794663) (lf 123157382692916) (lf 6912794663) (lf 6912794663))) (node (node (lf 117108257235077) (lf 3473761) (lf 91269531746326) (lf 117108257235077)) (node (lf 93091568025198314593337364) (lf 1144019869408149568) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 100066027552796) (lf 14430134419) (lf 14430134419)) (node (lf 132507192090799) (lf 117661971955796) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 119309428007061) (lf 954870333050617872) (lf 13154779204) (lf 119309428007061)) (node (lf 1515673) (lf 6420151563962208682000) (lf 1515673) (lf 1515673)) (node (lf 53332287332377) (lf 9371765731446508404766) (lf 53332287332377) (lf 53332287332377)) (node (lf 16443416757) (lf 1071975465952673819) (lf 16443416757) (lf 16443416757)))))) (node (node (node (node (node (lf 286727) (lf 69826975031351) (lf 7305541231908302716936) (lf 286727)) (node (lf 7969822186296669536392) (lf 1080953530431176720) (lf 15839133804) (lf 7969822186296669536392)) (node (lf 516147) (lf 83572547584016) (lf 516147) (lf 516147)) (node (lf 119311441764553) (lf 8855301933377975222302) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 40133315338247) (lf 3293443) (lf 9003056017858387312648) (lf 40133315338247)) (node (lf 8486322024707295297670) (lf 774708756708950046) (lf 1044931881579905060) (lf 8486322024707295297670)) (node (lf 1441222253865320504) (lf 8855391997673941401616) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 843877) (lf 9371909854331165917228) (lf 843877) (lf 843877))) (node (node (lf 96216999387271) (lf 3424565) (lf 6789140487533087719438) (lf 96216999387271)) (node (lf 97318524510375) (lf 1144021519413788718) (lf 7305793459875714990136) (lf 97318524510375)) (node (lf 119311039013063) (lf 8265006119719660945432) (lf 119311039013063) (lf 119311039013063)) (node (lf 16577847527) (lf 9371900851529957670964) (lf 16577847527) (lf 16577847527))) (node (node (lf 7822122132367603810436) (lf 3195235) (lf 118757322850326) (lf 7822122132367603810436)) (node (lf 134702591025301) (lf 13422362691) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327403610181) (lf 7379562406379015110684) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203773452463) (lf 131955757547606) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 1597579) (lf 9372058511608756486326) (lf 7674521149379438624776) (lf 1597579)) (node (lf 103364630364308) (lf 810731500307120152) (lf 114362363281476) (lf 103364630364308)) (node (lf 1466523) (lf 6420178585559972954128) (lf 1466523) (lf 1466523)) (node (lf 8265118743802991411352) (lf 8855401012569777553438) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 10268778629) (lf 3326223) (lf 127552744914956) (lf 10268778629)) (node (lf 15637815433) (lf 954849988058832926) (lf 7969885242734605287460) (lf 15637815433)) (node (lf 1613893) (lf 9371648634557661675544) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 7822284274044454305838) (lf 1876163) (lf 1876163))) (node (node (lf 1225023080250851340) (lf 3350935) (lf 7231799298206673846292) (lf 1225023080250851340)) (node (lf 132503030849709) (lf 1008905283517022260) (lf 9076734940747651481668) (lf 132503030849709)) (node (lf 8560226109437932765320) (lf 8855401009271242670104) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908967) (lf 116560447045686) (lf 1908967) (lf 1908967))) (node (node (lf 47832447049751) (lf 3482023) (lf 1044931880640380950) (lf 47832447049751)) (node (lf 65424633258023) (lf 14362632278) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470204565) (lf 7896161312436369653788) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926084186193) (lf 96766419492876) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 10000343173) (lf 1040507) (lf 738665114269679624) (lf 10000343173)) (node (lf 352291) (lf 963877532842246168) (lf 129756331606096) (lf 352291)) (node (lf 1548469) (lf 6715398548333900709904) (lf 1548469) (lf 1548469)) (node (lf 122059885199514) (lf 7822230229749414133804) (lf 122059885199514) (lf 122059885199514))) (node (node (lf 24740152582155) (lf 3473693) (lf 747674512547692556) (lf 24740152582155)) (node (lf 15771984011) (lf 810742495423397932) (lf 972868787567788070) (lf 15771984011)) (node (lf 118210990497927) (lf 7379472332187444281368) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258181) (lf 9371900848231422787630) (lf 7047258181) (lf 7047258181))) (node (node (lf 1543675923) (lf 3293511) (lf 9933160468) (lf 1543675923)) (node (lf 132504104607889) (lf 963870381587324982) (lf 9002983999846767853648) (lf 132504104607889)) (node (lf 15906414733) (lf 9371657643955939688476) (lf 15906414733) (lf 15906414733)) (node (lf 13429734148749317144620) (lf 8265042170506912530496) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 118209782210711) (lf 3473791) (lf 972859991474765846) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 1008922875703066708) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415315) (lf 8264916051025648255006) (lf 135804250415315) (lf 135804250415315)) (node (lf 1085498367919390896) (lf 12349300792) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 4764852231) (lf 140204243271870) (lf 882780302345797640) (lf 4764852231)) (node (lf 99517413499013) (lf 864780749122306076) (lf 15838740588) (lf 99517413499013)) (node (lf 12953575599) (lf 8264961079325340647440) (lf 12953575599) (lf 12953575599)) (node (lf 17114587295) (lf 8855301941074556616748) (lf 17114587295) (lf 17114587295))) (node (node (lf 95118293049477) (lf 3211559) (lf 90169483231246) (lf 95118293049477)) (node (lf 130304007577741) (lf 1144021519279570988) (lf 1044943977013116998) (lf 130304007577741)) (node (lf 57729259986953) (lf 7822230218754297856024) (lf 57729259986953) (lf 57729259986953)) (node (lf 9003074085041038983332) (lf 7822284277342989189172) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 46732801122309) (lf 3490135) (lf 9076689878363098628116) (lf 46732801122309)) (node (lf 31339638579221) (lf 954868685058244672) (lf 31339638579221) (lf 31339638579221)) (node (lf 16175079633) (lf 9371729701549977747484) (lf 16175079633) (lf 16175079633)) (node (lf 69826572574827) (lf 9371954901322555981888) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 48932092846101) (lf 878300893047848976) (lf 101166210285606) (lf 48932092846101)) (node (lf 12416639129) (lf 1080987066810892384) (lf 12416639129) (lf 12416639129)) (node (lf 9076770979996205891734) (lf 7896017198347805163550) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13724904574675183108148) (lf 1048699) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17114783987) (lf 81372987424776) (lf 77978150488493595035746308)) (node (lf 253979) (lf 1143993478645571600) (lf 1441920) (lf 253979)) (node (lf 417835) (lf 5829873768000938803216) (lf 417835) (lf 417835)) (node (lf 123709622509721) (lf 8855337962174994251806) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 9740205138888510980100) (lf 3482023) (lf 78074720927756) (lf 9740205138888510980100)) (node (lf 12416589991) (lf 810734798842003486) (lf 7231952429390097743908) (lf 12416589991)) (node (lf 106115624304824) (lf 9372026932528314974224) (lf 106115624304824) (lf 106115624304824)) (node (lf 827427) (lf 6715425586424339398702) (lf 827427) (lf 827427))) (node (node (lf 6420178585566483398790) (lf 3359031) (lf 8560027918612425900046) (lf 6420178585566483398790)) (node (lf 131403519221927) (lf 864790095440904244) (lf 882806690624864312) (lf 131403519221927)) (node (lf 119310502125705) (lf 7822320290746845429784) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781927) (lf 8855446060660679245876) (lf 16577781927) (lf 16577781927))) (node (node (lf 7822230220957885309060) (lf 3178857) (lf 10067378198) (lf 7822230220957885309060)) (node (lf 9002857885867424759972) (lf 963880282359513160) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632900) (lf 8265006121918684200988) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144046262788374702) (lf 139654083887216) (lf 1144046262788374702) (lf 1144046262788374702)))) (node (node (node (lf 1089541) (lf 16577798361) (lf 11812274184) (lf 1089541)) (node (lf 10551816850382935736334) (lf 864774695835664408) (lf 130855037943876) (lf 10551816850382935736334)) (node (lf 4362575925) (lf 86871082516496) (lf 4362575925) (lf 4362575925)) (node (lf 761883) (lf 9372026940224896368670) (lf 761883) (lf 761883))) (node (node (lf 110511187435657) (lf 3522833) (lf 6125057699778824273932) (lf 110511187435657)) (node (lf 1044936279761125512) (lf 963877533244899358) (lf 8560262117887677497380) (lf 1044936279761125512)) (node (lf 97926681115941660810297348) (lf 6715326495137909162008) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 9371810776238875213870) (lf 1892547) (lf 1892547))) (node (node (lf 97316511015053) (lf 3473729) (lf 91269397528596) (lf 97316511015053)) (node (lf 106114751783057) (lf 1144013272338382900) (lf 9076843027138708570180) (lf 106114751783057)) (node (lf 1663051) (lf 9372026936926361485336) (lf 1663051) (lf 1663051)) (node (lf 1974505) (lf 139650191573046) (lf 1974505) (lf 1974505))) (node (node (lf 100615582834835) (lf 3162487) (lf 7674674279463350894614) (lf 100615582834835)) (node (lf 93696104730989123407855638) (lf 15033172035) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098995421161226388) (lf 8265105201110486532124) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13577380161132323242064) (lf 10403086356) (lf 13577380161132323242064) (lf 13577380161132323242064)))) (node (node (node (lf 11074117765) (lf 16376496316) (lf 1044931879700856840) (lf 11074117765)) (node (lf 1400995) (lf 1143997876692082712) (lf 13959692368) (lf 1400995)) (node (lf 1564735) (lf 8264925050528321617936) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 9371756731943835041836) (lf 1826911) (lf 1826911))) (node (node (lf 24740957921293) (lf 3408159) (lf 7674737324360576057356) (lf 24740957921293)) (node (lf 59926403964965) (lf 900814488306475052) (lf 972878686393663544) (lf 59926403964965)) (node (lf 8486466154191170060422) (lf 8264916047727113371672) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 8855446057362144362542) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013723795) (lf 3244363) (lf 7305649324896429572116) (lf 12013723795)) (node (lf 3557187603) (lf 1080963973643788342) (lf 1098992666878574672) (lf 3557187603)) (node (lf 129755929673868) (lf 94568469331996) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175177963) (lf 117660629778496) (lf 16175177963) (lf 16175177963))) (node (node (lf 7896026202252887867526) (lf 3211649) (lf 101166076067876) (lf 7896026202252887867526)) (node (lf 35737953558553) (lf 1080980471888609364) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804250415303) (lf 7084333437505344225310) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577896691) (lf 13154345028) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 9597689991) (lf 70927023743073) (lf 8707754990291166740488) (lf 9597689991)) (node (lf 10846928735012479320070) (lf 10469531676) (lf 16375611508) (lf 10846928735012479320070)) (node (lf 12819292319) (lf 105562780467216) (lf 12819292319) (lf 12819292319)) (node (lf 106390194929471084095537232) (lf 8855337969871575646252) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 6346382602072256233604) (lf 3326247) (lf 107761669537806) (lf 6346382602072256233604)) (node (lf 8707655931444491223180) (lf 864786796906020910) (lf 1062963873080770640) (lf 8707655931444491223180)) (node (lf 57730333745221) (lf 9371756720948718764056) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274567) (lf 109963242962996) (lf 7047274567) (lf 7047274567))) (node (node (lf 117108257235091) (lf 3391835) (lf 936830094944108564) (lf 117108257235091)) (node (lf 31339638464533) (lf 963875879145463872) (lf 31339638464533) (lf 31339638464533)) (node (lf 132505178546321) (lf 98966515908636) (lf 132505178546321) (lf 132505178546321)) (node (lf 69826438291503) (lf 123158724870216) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10330573028832560971784) (lf 900809545336029200) (lf 118758396592166) (lf 10330573028832560971784)) (node (lf 106115288703129) (lf 1144037463741677664) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287348821) (lf 7084369466302363254814) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443662517) (lf 101166881923128) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 1335429) (lf 17114783959) (lf 7305577260705321746440) (lf 1335429)) (node (lf 1269899) (lf 878287699444989976) (lf 118759604551736) (lf 1269899)) (node (lf 1564861) (lf 6715317483540607893520) (lf 1564861) (lf 1564861)) (node (lf 15101272277) (lf 123155906297886) (lf 15101272277) (lf 15101272277))) (node (node (lf 84122371432583) (lf 3211529) (lf 675616918509633548) (lf 84122371432583)) (node (lf 15637733513) (lf 878301993499017246) (lf 9076626836764408348708) (lf 15637733513)) (node (lf 565315) (lf 6641530511643681980440) (lf 565315) (lf 565315)) (node (lf 843811) (lf 100067235512366) (lf 843811) (lf 843811))) (node (node (lf 783713206245908614) (lf 3211577) (lf 792724803412082702) (lf 783713206245908614)) (node (lf 8781505959783715651750) (lf 12080021539) (lf 9076734934150581715000) (lf 8781505959783715651750)) (node (lf 114912455598217) (lf 117657945423896) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621357445551800420) (lf 105565330604086) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 47830433718291) (lf 3342697) (lf 7231862349700968775702) (lf 47830433718291)) (node (lf 9002857885867424645268) (lf 1008916280780783688) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726246480931749908) (lf 7822320292945868685340) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856946281) (lf 9371954912317672259668) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 4630585349) (lf 16443449529) (lf 114358336749576) (lf 4630585349)) (node (lf 122606218043535) (lf 900827138058944536) (lf 118760544075846) (lf 122606218043535)) (node (lf 4094074909) (lf 9371657637358869921808) (lf 4094074909) (lf 4094074909)) (node (lf 679963) (lf 95669054717996) (lf 679963) (lf 679963))) (node (node (lf 1006739467) (lf 3162391) (lf 7305649320498383061004) (lf 1006739467)) (node (lf 3154485291) (lf 1080950779504255006) (lf 9076843009546522525732) (lf 3154485291)) (node (lf 117111478853765) (lf 7822131139562495524888) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 116559910174766) (lf 1925283) (lf 1925283))) (node (node (lf 114910844559497) (lf 3178821) (lf 108861583835156) (lf 114910844559497)) (node (lf 11879686289) (lf 864791188510081078) (lf 936857582734803014) (lf 11879686289)) (node (lf 14027415749) (lf 6715326497336932417564) (lf 14027415749) (lf 14027415749)) (node (lf 7449976939) (lf 9371900852629469298742) (lf 7449976939) (lf 7449976939))) (node (node (lf 118208171548823) (lf 3449251) (lf 882787998927192086) (lf 118208171548823)) (node (lf 135801968418967) (lf 16107044931) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106488855) (lf 9371954881531346681884) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192107185) (lf 10067337238) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 13221798021) (lf 2089087) (lf 7674674271766769500168) (lf 13221798021)) (node (lf 55528894341157) (lf 878288799225069596) (lf 135254426697816) (lf 55528894341157)) (node (lf 8523358271) (lf 7084360451406527102992) (lf 8523358271) (lf 8523358271)) (node (lf 8523604055) (lf 8264961094718503436332) (lf 8523604055) (lf 8523604055))) (node (node (lf 9731940491) (lf 3522847) (lf 972854493916626956) (lf 9731940491)) (node (lf 11068532865973856059428) (lf 954857689941966892) (lf 891820490170613828) (lf 11068532865973856059428)) (node (lf 48933166964805) (lf 95667712540696) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443580645) (lf 100067638165556) (lf 16443580645) (lf 16443580645))) (node (node (lf 29139004465171) (lf 3375445) (lf 7674674278363839266836) (lf 29139004465171)) (node (lf 12148170899) (lf 1144021519950659638) (lf 12148170899) (lf 12148170899)) (node (lf 53331750363153) (lf 9371720694350722990108) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175177957) (lf 7896161332227578953792) (lf 16175177957) (lf 16175177957))) (node (node (lf 13745439023113) (lf 878285499884830736) (lf 118758262374436) (lf 13745439023113)) (node (lf 1405158271937314840) (lf 1144030866671910996) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 118211661586583) (lf 7895990176750040891422) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880243) (lf 14496235547) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 10134610055) (lf 1729453183866896480) (lf 9002947931467330224136) (lf 10134610055)) (node (lf 12282355879) (lf 963859940924637212) (lf 7231871364596804927524) (lf 12282355879)) (node (lf 17114325151) (lf 109960827043856) (lf 17114325151) (lf 17114325151)) (node (lf 12987084341976450662480) (lf 123156845821996) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 25840603766799) (lf 3457325) (lf 127552879132686) (lf 25840603766799)) (node (lf 1433647) (lf 954858789453594670) (lf 1071975470382039128) (lf 1433647)) (node (lf 48933703852041) (lf 7822239225953552613400) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927719) (lf 9371846808334429126708) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516339658901) (lf 3375457) (lf 972858891963138068) (lf 99516339658901)) (node (lf 64324987297813) (lf 1080969474624847936) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309199059) (lf 8855247889082935050268) (lf 16309199059) (lf 16309199059)) (node (lf 13503584177088541573166) (lf 9371900862525073948744) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 119307280507017) (lf 13087408144) (lf 135251071254566) (lf 119307280507017)) (node (lf 12953526425) (lf 5756068777307456864272) (lf 12953526425) (lf 12953526425)) (node (lf 53332287348761) (lf 7896026205547059920926) (lf 53332287348761) (lf 53332287348761)) (node (lf 2007221) (lf 107760730464324) (lf 2007221) (lf 2007221))))) (node (node (node (node (lf 1335431) (lf 16577650871) (lf 666607520231620616) (lf 1335431)) (node (lf 10478164998020038606860) (lf 774708756306296856) (lf 134152767569976) (lf 10478164998020038606860)) (node (lf 1564851) (lf 8264843985735028801552) (lf 1564851) (lf 1564851)) (node (lf 15101272265) (lf 8265096195010743402526) (lf 15101272265) (lf 15101272265))) (node (node (lf 13490004103) (lf 3178765) (lf 101164465455116) (lf 13490004103)) (node (lf 12416491657) (lf 900827138461597726) (lf 8560172045895129923620) (lf 12416491657)) (node (lf 1614019) (lf 85772107743256) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 8855256906177794457646) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 44531361898509) (lf 3440955) (lf 96766553751566) (lf 44531361898509)) (node (lf 8781505959233624260750) (lf 954862087988478004) (lf 9076689904751377694788) (lf 8781505959233624260750)) (node (lf 119311039013001) (lf 8265096191712208519192) (lf 119311039013001) (lf 119311039013001)) (node (lf 1621357445551784008) (lf 8855301946572114755638) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 47830433718279) (lf 3285391) (lf 738672810851074070) (lf 47830433718279)) (node (lf 31339772698647) (lf 14227767331) (lf 31339772698647) (lf 31339772698647)) (node (lf 117112149942421) (lf 117658213859356) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856913489) (lf 9372026976508780085344) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 2483200005) (lf 135256306548920) (lf 130851011411976) (lf 2483200005)) (node (lf 999903581552459918) (lf 954852741401444376) (lf 135253218738246) (lf 999903581552459918)) (node (lf 12953559197) (lf 8264916043329066860560) (lf 12953559197) (lf 12953559197)) (node (lf 1826971) (lf 9371729710346070769708) (lf 1826971) (lf 1826971))) (node (node (lf 11476787339) (lf 3424537) (lf 8781388846397831544844) (lf 11476787339)) (node (lf 11611234443) (lf 1144021518340046878) (lf 7305793449980110340134) (lf 11611234443)) (node (lf 1630279) (lf 9371657641756916432920) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 139649654702126) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 936845489248256140) (lf 3162439) (lf 129752305074196) (lf 936845489248256140)) (node (lf 132503030833297) (lf 13087719478) (lf 8707908146763358076998) (lf 132503030833297)) (node (lf 15906463885) (lf 7822131141761518780444) (lf 15906463885) (lf 15906463885)) (node (lf 16040943819) (lf 8855446061760190873654) (lf 16040943819) (lf 16040943819))) (node (node (lf 100615985488019) (lf 3359103) (lf 8560226081394077073430) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 17046683715) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103366625961301253300994070) (lf 6715389548831227346974) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507057660081) (lf 1441819) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 2617319431) (lf 115457138711704186634616894) (lf 7969876220142187741192) (lf 2617319431)) (node (lf 10773348927598900822020) (lf 810737553593761820) (lf 135255500439656) (lf 10773348927598900822020)) (node (lf 4228243487) (lf 8855247882485865283600) (lf 4228243487) (lf 4228243487)) (node (lf 17114603743) (lf 105564659515436) (lf 17114603743) (lf 17114603743))) (node (node (lf 9731940485) (lf 3260709) (lf 792714907807285262) (lf 9731940485)) (node (lf 11068532865973856010252) (lf 1008913530458210348) (lf 1071964475265761348) (lf 11068532865973856010252)) (node (lf 57729796874311) (lf 6715425574329711493144) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 8855256909476329340980) (lf 15906676901) (lf 15906676901))) (node (node (lf 46732801155093) (lf 3539285) (lf 9076680871163843870740) (lf 46732801155093)) (node (lf 16308920467) (lf 12886237248) (lf 16308920467) (lf 16308920467)) (node (lf 12396716473473078722576) (lf 95667980976156) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1941733) (lf 8265105220901695832128) (lf 1941733) (lf 1941733))) (node (node (lf 48929945346057) (lf 878288798419763216) (lf 134151425392676) (lf 48929945346057)) (node (lf 12416639157) (lf 1008923977362178134) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 6715425577628246376478) (lf 135804116066455) (lf 135804116066455)) (node (lf 1675403390463279188) (lf 16509747227) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 13355901063) (lf 3219847) (lf 8707836055084459556872) (lf 13355901063)) (node (lf 15503646887) (lf 1080953531236483100) (lf 747687706687225892) (lf 15503646887)) (node (lf 1441187619047702584) (lf 123154966773776) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 123709958062288) (lf 8265096202707324796972) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 9961448974183116652550) (lf 3457327) (lf 135249460641806) (lf 9961448974183116652550)) (node (lf 11142328850567594852390) (lf 1080959579020197934) (lf 1071986465498316908) (lf 11142328850567594852390)) (node (lf 114912455614661) (lf 7379562404179991855128) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040927463) (lf 131953475846196) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516339626117) (lf 3490145) (lf 11812388886) (lf 99516339626117)) (node (lf 93091568025196665124454420) (lf 1144019866924638272) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16309182611) (lf 7822239228152575868956) (lf 16309182611) (lf 16309182611)) (node (lf 140203907735783) (lf 123159530176596) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 119309428007049) (lf 963849490866397200) (lf 13288996934) (lf 119309428007049)) (node (lf 516157) (lf 6641512492847125954576) (lf 516157) (lf 516157)) (node (lf 48933972287513) (lf 7379562407478526738462) (lf 48933972287513) (lf 48933972287513)) (node (lf 16443547861) (lf 118757658722392) (lf 16443547861) (lf 16443547861)))))))
set_option maxRecDepth 524288 in
private def p38622 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8ca9e2c72d0ac61f2a8fac7ff0fe21afa8bec675133b12144c2c97f130224c211ec2130479246632f887e917f19242fd866e910b1fd442a487f88d621aa43ec5c1092b2234468418f90a2214c3e786db0d7d06260c48015031d124e24a8417092521ee011801d0cca04423b9c00f10fe21f2043c07f010d134640788690c761f62265c67510c20f569b88976822f26dc45f40878942177c38684d0810b11d4436400780ba017c030805b0236021c0428123130a045c91a90f1230a47fc8f5830d07aa1ba400343b38d920972003c2932472001c0008289051e474c90986c907650f5602c8293247209340038001051e0a1c90982890776474c91f86c90dda0ece38d8991132621fc44288db123209741ea82cb05a611ec91d87bf0691045e08d805d00be016c02c84a107663ed4870917d22fe0c34388811709a24f5c332846f04790ece25081230236017c02d80590766132c90090f323da1dcc388887b27ad132e1d980870236017c02d805909961dcc4ce91f50e124fbc9f484ff23d1267602c871105264f5c4ce83bb21ee43fc37693e909fe33ce9e290ee8ee71dcc874831123e91dce187830d21f5132e87591e524120c4c4ce43b38246021c02f805b00b2001c00084cb240243cc8f6830d05264f5c92283b307760a24375921523aa1b249e9871b244e264443f88db04be0d8c1b783712272492c0a480550b4e062c0fa88428997046c02f805b00b2505c2658cf30ee60a4c4ce90f699e74ff48f84773861a0a4c87b44cb8942261404280870236017c02d80590ee64fb487493ef022e47a427f84cb038e06dc67953ed823601643889419133b4f5c38884a110f7045c0e384d08ee71baca0b808700be016c02c82f728364fbc9f684ff27d2150438691f323ee1cdc3cb86c30e3e263c43d899d0ee621648fc541b861a1c4402c9419a7d213fc9e990eea82f021c02f805923ca1c449fe93e9240a13fc9e991fca82b0fac421541388e2219aa08c7bb0f1d4fde004800127ed503e1aa83bea81b01540c5540ba7fe245aa04c9b9131d4f9e0a481ce9f7b267c48c498580ba017c02d805907323ef44c290e122fa45fc18693d69f7b0e64091808700be018402d8059000e000491a90f123fe47ac186824d050e1ba43858705051248f491c91d30d924f4c38d93e7132221fc46d825d05a6150491d49858246021c08d805f00b60164250940923da3ef48748985022e044c11b80c127de47a427f84cb0bae191a4c2d40900be016409191ed00b643a49fe91f123ca021c17b831123ea4fbc9f684ff27d2150438691f3130a47da9f7c05927fa47c4250940b09a21c349f7540b80b24ff48f885df27df4fbc8fb54098732048c02d805927ae5024900830d21e5502602c839927ae1c4402f805b28124fb427f93e8a8130e6402c93d7010e016ca04830f061a0a4c87d93d321ed5026043805b00b243ac18993fd24124f4c90254078a064feaa02d4010e3522ce4dd88b2a80726e44ce5401a7fe26424c2c6f30012001c36187970e6e1c6c4c7887b130a267434f88050ee524ee4ba893aa7ff26ec46d53fd8a124fee38193e891c7014c1c5818a9117222c47153f9805a030e10b80c2a7ef1b1c38d93c1095d25ae4cf896aa7eb128426553e9894213329f1c4a127d1224e46b86751126260a466d3e311994fce3b2831aa7e31ce43c453ef8dda4f129f6d0ef23fa0c348f453eb850e1c2c387886ca7d31c4426653e7a44a4f5c8f453e5849a0a1a9f1c9c112ed4f860c0817300594f7e0b7817d00594f7638693db894213429ecc4a10e2213429ebc24d0e220a1a9eac44109214f4e37593c4a79b08449e648b5933e22d24cdc9b313352436449890ca7a326ec49c53cf92ee25864e0896092cf22b44bc48f3937a23ca4b2c98112cd22364468964a77f08449df53cd887e08a29e5c93b12ea23829e4c907136e23129e3c3f90e66210a9e2c00900021b1c25693c38e364f0649c89bb13214efe2268228a77b0ca49db49a393461eba9ddc7070f114ee629c8646937f0af418b49a58d5a1acc3c449a3937e27044d1488f911e26929dbc3f709194dae1f7936aa76b0f1c9d9c425063d4ec60748228a75f093c128842aa75b0af417853ab8a6a191a9d4c44b0ec621529d3c07702214e3e228938ea74b223c4558126918724ac456c9bd1185224644888ac847f043411f53a382a208f29d0c37d273f24ac482c9bd12094e7625184a50c8d4e6e1a6837ca73315cc2e0539786aa0af4221842aa72b11140bb8488a72708a4112844503154e46181840f075d4e3e1a683aea71b0f9c104538b842606d411e53898dc212f29c3c8d90f2326e4472478f8f1e1aac3c84115822a006c08b538593961204499c89312654e0e43d89850d3d4e0604e81b9041123fe4d388fe91f7270447d537f829200b29bec213047d4dee2ba85aca6f3083c22a8485046a4dde4949375938223329b9c9c911ab260446a5371938226fa9b7c419077d4db61f6936b887612329b4c48526cf26fc4e08928a6cb0844076844904514d8e22993618866083424280cf1262087c9afc89111914d7610680cf043e049c454c8c3137a22a2113c21102f2089a244c211044d121e24483ff090d4d6e106864b086608729acc20f0caa115411953578166082a33cc5330a9119de33c86290ced4d561e78451090d) (ReplayFast.packedGroup 6 0x262c34f496d93121a7a31cc9730c71253e4b88638929b25b431c492392de18e2298c94f0a6124864a68530882b248c20a491f923e105248ec9210829220e48e8414801f220c00748819102003a43cc879001d221e443800e91132224007430980ce0c22a64c06d29910f1625083c4872f12841cb5479849651e212ec6cb04b951162529444a8af01b4a2b547f8cbe51faa0cc2132831054e10a81528593093c164422584220892115c211045509ae125826a899f1284267436184a20d822c0c4a50b0108ee109823a8483084c1204239842608e2a73c70d29cd0b8612782e0904b11c441253d781024f5aa8cc42508420efaa8bc1ad005922ee27788baa96f1b1c13ac6f1048a541c13a42f5829252da177c2ef08360bd2a8ac1550409544e28293e8a94b13bca525511830a543e01180eeaa1b01d4a5cc70927d15286376950729415026a5c945491cb1bbc472940928f94e5e23693969193232420a8981124524fe1b1818a91df249c47748e5848a1264472893f04ea130c1cc85b3039d542e29a854c914b26cc45280fca87f50fc38c49af839e008c08943d788f60f5a45dc04128424f04a5244cb8ca6132a406c80d135e22eaa84c0932a0f50fc38d54718d8e1bbca3845cf8e1a173aa82c97912b326f44ac54a5892e1b1ca525503849a0abaa75c05f0e3653aca795501918611faa78c49929e153fea12864702a21602a7ec08127b153ee2db8f6c895f125c25754f9848a09d2a4bc2450de2525a170c73d05c153de3779454a98b091418482fb2989173637785cca9eb0474047428780fa09341dd8286a9e700cc0f28090a9e316dc26154ef80f64f6aa76c6c528f9265e44e89970e3153ae4cb889ca9d3051c0ed81aa8bab176c2ea450d80fe14322cec59d0c8d539e250807f0bbe133aa48c0692921002e00580fea9cb1c0c266c4a100ea133234cc7750d3220324ccc9bb133122864dc88a0933f1b644cf54c78cbe1a0a4cfc5a3298d246e4e0891b082922e645c899f1131538e23584909137126444e889b124e25d44a488ed09860684a6454d78b6e535aa70c6b30f19535e24c86fd29ae537e1cf94c8a9bb07ec02380b4a9b7207c1e146f980da1be2a6cc81f0bcd12f624f84bca9af52d426154d58d461e3245bc9b9116d1a3e3478687292f0e7c13a46f98df252d4049c2450125143638184a10a1a525aa69c2f7022552d6a5a8946a9a3008c00a80ee8bab175432343098dea5152170c30905c202fc164545d901e1afa4d7c9271369261e4dd89870d3d1bee4dc89ae812b02ec09781128007000c0d540938df65172000c09300020252a67c497006e12baa66c7390f194f9e0f993e6a9971ecc37f878ca98f127ca635441915a233a49cd4411271088e111818ca98f0154a6354c9848a1bf413a54c78a3212f2a62c947296a09ca37cc4990df216d426154c388ee199c11e54c1932a1c6aa49c39f06e6507ca4954bf8022008437085a1097952f6378839f292650fca5754bb8b46061aa5cd3d1128152de1c3818aa96b25d447654b38d0652c631e8548a95f1b0c38d45cd913a249c4a494548b9317342e48646a95b50b44c75435892e1b342c384ae8bd3128428294348bcf179c31d85e8a7c702049f154ab8c1652a62ba85e4a94f1f3c37086bea94b162425754a38dc21684a1b5389893e4e22a50c3ab2925527ea3e8061132a0244a4ec97511350f163868075099d0f0e1e1841f0789508e1219422a9270914a49549b848a0e8413a943f0e3952664d988a4a92f174426754958022072aa23c24504e6511c04854938de201a413a44c989421322a48c245028e07641cf8275035623aca47c99f11710e5e03d84cc87270e5c20c8392a91b197433f548b836e19942f245cf8b9e13220e8c47110d107360e8801d0399504e40c9412a913115432a93eea90f521c89d921703b2461aa43d48722660784891548783ce076c8c05485829206122b6c56d2907187c34254818046036c9c9547f882e21aa47bc9a711ed51f6377871aa8f70adc18154798dca09aa2cfc59f0c8d51de05d80eea8eb11b41de54738292072a260c4990981265e49389968983130438f54718e36263c4dc893f28a90976121803b05a60972a37c149031551b605d8112a8d702ec08752efa5de4bc43cb92eca747084c9d18646a8d305cc2445467849a0a1e3878286a8cb0cd4a31c3f9092524964e58415126a24924e2c3af138a244e4db89128983263ca1684c084530844114546187f21232a2fc5770fb126ae4dd89aaa87b0184a1e545d874209d2a2dc4670919516600f86bea8af1bf4a2ac4990981514e187878ca8a3126403684c28fcf1f9ca27c8df135b267c4d6544d86aa10aaa25c055030d5126126870b0d7d511e3c88894a88b05442e48580a887023c46dc8db288326ec44b543f8f22263a4aac97512a950f624c84c1011e50ee49f89b9112950e600e80230221256e4db895aa86f127c28d9435809612f2a19c6bf0faa191aa18c453090150be4bc8672895b125c256542d937224faa15c24304b950a603880b4a84f125c36384eb095950963e88646a8470dbc364803f04bd508636384ef0e35507e1e988e513722452a0ec80110a1506e0a48186a83306dc3328240a82f199c23b886aa71711bc9c553ef933a19ca9f6c4b30a952096331882510d14f4e107845b0332)) (q (ReplayFast.packedGroup 6 0x1b1ca16898f28f900f605b80650e3e03f494d803d1381051626980b30abe027c05880ab0a361be40a281e7114a42dc857909502922554a5a48a5823e02dc47592792292019c377945528e6250c11688a491d703f48e948e9a52249d407e90b28df34a9c93d80fd2171157e954927d01fa42ea0a2c145216e42bc03386f90dde515c4c094b5218650b485f83990e0e263c0e78973295e00a486090bd0e7225c20a2c11f13aa27442af80650e3e03f40a28149039e0e6413a94f90d8a23ac9558fbd0b4e24fc1e9455f8abe49fa0a2c0b700ca03f48a7803911d20e640e78145110e26545c2c71d0f524ab2474c0390e3e019405b811f29f2239c3b98145039608b447440fd80ca02dc08f9457296a250c1cc9499039a08b407e46c1854607fc04f80b3016202ac8ea850f0a0a1b024e9d3d1132250824e0cf23126e1e4443c94f9028a25561cc81ce8abf1ea4336855f12aa1c72360c4a10d8227040a49473039e11bc9ed808726fa1ac4a8c863d27f1270689691cf03ce475a360d4ff0942274c36081cb039e00b4237808726fa546431e80c28d8327444ea8145029205448e886c1229242548a88065016e00f4a9046c1a3a227444ea80410d8249ec85c92af00ca527a360d1d10b1216ac60441ff8d8207fc94989c1170a3832a13c6c50e353c8e01e94269c1b0a448c94b85970a34326f8cdf11c1a06647914df18342066c6f84b859eda06840cd8f21170a382aa62c1a1098527068e6952525261b0415189c0a94f1ea4946549f816e5482a4dc417078d5026a8d80fea527526ca62519d8a9a424631e86828e3f1bc437e92a883ff4244a92871f0d8207fc14891cc83ff07fc4e0d1d322f6473c4e091caa32f10fc244510f88d208e2848d5250e3e465a5c2c46f047127061cf94b4936f4a3c8a6929511764a4a38fd1d50e3e547a4a4ceb9034e3a5a38fd5250e3e07eca5391d48e3f1c7c0228949298a1b6430e84bc9293549436091d5040a0aa44e0471f8d824754a4f919d03f607fca8f95250e3e424488490e321ba441c8858949221e20d4888839306e6163430e8ef0929301aca04471fa1324754360949f233a07eca8f94ff2a4a47448bd80b7007a125c0318f6d17062e1463b8b890142025c38f8e0b034a474c43c8889126e25244db5521aa42509aa8fd52523a613548e8551ba9322202a7dc5ab0c82152aa04c03d284e1bbca04535d8dde019c01e9409284d4676a9291d5293e4d748cbc6c122f6474ca7d91d6a32b466c8ca9197233a4644363806513114d769ae80751376546c94e84eb255d1c7e11d863b2a3d1c7638f86870e3953b6330823aa93f4754a7f94ed293d549e2d39388aa4b01d49fa552380ea26eaa76c09d298a012c36c84bd0c3a53b2a8fc2390476107c210863d02a64fe2a76d4ed298954763338240a9db47544dd94a6a98b4754a76807529894ed629a80c2a16311b49da49b7895a1a1ca2a46c1936e0a5c15386c1014601c400a951d039e0e64a8f89bb008a475494194b52162440aa8ed51f0d820114a8e91d4aa3f01c44db89bb0d82011c025801523aa4d740fb81cb039e11bc9be863b0cc2189c41a85ae936f26dc03886c1002a073c0e5846f00960114a8f552190f224daa8fd37d0c7a152a4dbd1d50d82012c02289b72a3b028463b94ffa1ce047c84c49b780e226da858cc77023e42c414890aea7834f04a7f49b7a7ea26dc95484eb253523a603280fd293223a4a7c94c90de24aa2a8dc4f509d24a7a360c6c1239a0a8c8e754eda9da4752a84c6f104e525564aa8994a9ff1b1c38c54b5a8ae52d4a6446c1a3aa1b04a4dc2a723991b0603893f529fe1b040fb80b521ce474c8ec80670dde34348e6945505220d044a491cb1e8623bc1e794c88d8353fc03891d70d823db468681e70bee44b4a4d8f6ea9ff01c4a76d3f5298926de26f84d5253d1b064db81d503e2475c87391d923a644b403386ef11764744360866d23c526de03884cf29ce26f438490e723b2472c8f091dd00ca26daa6fc72b105e20d43ec86bea9af11b41df54c5a3b2137c8e954a7a3ae13748e940d581aa00b2a4fc0ad18ed526e0a49473039e511e23793eb8cc24df29c9c6ff27e127064e092a709be4aba9c7c63b0b594d769ae92a709aa4a729aec4e909ba4a6a4dbc79f136d270627a84dd255126f638884ce93771c0c267494581f21dca360c6ef28aa2514a16896b131e1814a3e85830d8212f24dcd39d29fd26de378949a9367017ca2349a789ce527a4c6c2112725262e21c935c93131bc4a8449818dea53124bfc06d29ad25d612693ea92e7138ca76468f80d21a3a4b8c49f294d25be03694de8767090c1d9421d841a0872117c20f045d08d6107823484b7090c12d425f8486097a10fc20d043d088610682208437083410d44ab892e12aa258c497096124d61e5938e8467083c1194231841e08c2137c24504dd130e24c84c284e709141394271848a09c211fc473047d2176423885c90c7211c431485f908e217a42dc84710b52186423886091af24d446b48cb926a232a457c935115d25764c0897e924f26044ae4889924e2222453c927114d2276493889c910f25d4443494792ea251a455c9a71155241e4db8906924726f44914883937a220a4a6c9c11299243e4e0890e8a6326cc29849219376248243cc9b910f11b4e4c686d28d3f) (q (ReplayFast.packedGroup 6 0x54b63188592aa570a0ca3a529588ae217a2e0d2950b8152662259498aa5315a433f55278ed62182a91c3550721548631e854caa3f1b7425e551b900606441e154ff8cbe1a02a7ac91311a153ce9b88860a9e3197c33f54e18af2054aa69c10706295306465895ea96f11ac32f848f105a21a2a53d3bf05ce214aa52c261071d038607093be8c1f19743078680a9431dac4d1549f87f6124aa4cc75b10a5525e3ae945581ca0bc24d1c9a310c11c7e383871ea84311941f2848ca81719849c552af908e201c1a692aea7f311941f2848ea7ef110495552a188e64a829eec70d09914f660ad821ca78315d42d4537f8cbe4a8a9aec18309114ae61f88492a56f1fdc42852b58cba183434052b18fea2142957c92510c54aae197846709214aa6403885ea54f059411052a38c2e1a02950c10927d54a7e1fb929b8682124a94cc34128c54a5e084831aa52b25944e45293915a22f2948c3e509254a3e0c8928d90060f02945c27706294a2603f93f4a50f11941f1848e8987017c27286fd012250ec261528383e251ca940c5112a4549fe3bb8371217938360a481f5009a383293ec07726fd49ee37e8272a4f305340c252778d9200d444b889527fe1e441d9825f2a1210d415b919ea4eb02440038000a33f1bc402f9509233e53e2939c8fd0605467e1a68459123b0c0c47f891ca337197c434519980f652e28cac03329e624e4a52519392060df28c8c6f10e35442e3789420928b1ab4a7041a9912a22dc3c88897048a42dc1cf81470d2a09bc4a281a884b70dbc12d46e58dca442a49fc6d1127d454e332937ca2a31f4c1b0514f809a127c2d3802d01b60632111c04d044545364b185bca29700cc0f189a68bbb17749ed51498dde139c01a86c9132d445601b8090a227191c0a68580a22300c402d94f4870b05241c2818aa21b174428089bca217015c25e510980621bac091879f132f265c04745c58b9617143234f239e46097a186c30d0129441ea4e94c089831bac3cf84c0a1c70154a9347798102501a3bbc37121c51a463bb86910ef1440e03f93faa1771c0c85d50e38d9e097a86ec6d10959430e37a8031024650f2860c5330e8142fe1aa83c0a17b502c1e94f239e4605a285dc509072d227e099811281a7227c06950b983ee50a24c9c06f025a02ec4c950b780d20e7ca7c509592b6253a445d0951321162631d867e895f010c36884af06de24f4445825e895f162425750b587d20f0a859c6f1215f508c3649404a12b4ffc12f4f23916a237a706c5a503152e1638c899127a212b24eac311022527461888094927f010c257825f0b0624fa4e0c88312220eba4dbc05f29e5264e37e806d0f22534c1394981a7823c8a0d4c14703b206a24b5c06b29e125563f586be807b00f4873473d88560b8e17180bd8e7a02f24a3c8f71239250e339892312f125060a4940c91db0d541c641ff86ba517a07ec2c50d7d00f601e80fd03fd23ae2ad8f8683ff0a5c8ec40fda3aa23ac03381ff09a61bbca2a942d131e00f414880fc817b02f416448eba3a600f403993d8917738540cc8f288e3f269441346f9915a4d6a360c41b04510ec61d881ce8c0b01a4a4b40418e124f6a01ec1ff0e6600f402092868c07052c1e3455f87d20732020c03d055a07fc8ea804109a6157c269850f0a0a1814881910d221201a437886c72842528413a8993222625ac4169111222a161c3014605a396018c378928525021b1ca1094a104ea264c945896b105a4a242c3928d0c0719b430281a10c05010601e81ff23aa0ab426980410abf49cc9419457285a263c07ed4a70e39010604f80b30156134c28785050082438c881910d22121bc436388bb21ba05249f3839907b609d40c5858327ed01068e5928525021bc403286c7117609d41cc919327ce452a01ed1d9007a0a8c0ff84d30082440c88380690de2525c1cf88ed128e09d426986c50d8e444488494a30a0a4434a78910a808300f40ff91d52396010407e82a3251e1b1c378809f09a61c6ca50898f252e50b4a2b93dd252103f6378806309a6525c3c8898f0e361c7436387a92549010615184d30a0a01049489457285a263c38e87a925310106378839f0abd00f687381ff09a6475401e919b232201048cc9457285a263c269871d0f52467a020c2a3013e134c28293dd232900f615181ff013e02cc26980fd007a148c36092a924fa4a5494f9457296a25041cc83a127a2073c95b814922a20104255858d10564ad2360c6c124f249dc03394708d831c7c3609291251e515c36394b512820e649e881cf0292453402084ac8d83019436080930df2474a474c477114b199c9be46f9a8ae50b44c7871b0d8a1b1c950882b25451b064768791128e263ca2b929b028b1b1c38d403d81fa00f40ff91d909a647540a2927900ce1bbca2a942d131e1c743d4927e828b1c7c0a2455f80ca53e44768791128e263ca2b8b84828b134c8ea854723a6515ca16898f0e3a52bc3d492b881fb0a8c0ff809f0166134c287850501fa49d494a928f00ca1b1c0a28149039e0e6413a4145a52a1bc44db40fda3b2472c03280fd253a1b1c4c48087256103f6378806523a21b1ca5b88bb13120e640e78149010e454a01ec2a303fe027c05984d323aa1b042af88e9028a1be401e927926ba49da01ec24501fa00f424b929a8df342dc85790b528ae) (ReplayFast.packedGroup 6 0x5844a0b486d8cce11dc436567d8f0e1afab3dc2c12181598e30c9662acf3196411a567788aa08d2b3ac44901da0bc2b39c92908fd59c6237842aacdf0644102535d888a4d72b36c1a72cd7196411956698c821522b33c0ef28ee0b0c9455665865a59643e25663896616c2b30c6bf2cbe0a141df565f9026207435f565d86960e42b2dc2bd05d959663be87810d7d06a603481a88997211c265563990e258e2b12c4df2c4958063789600ab7f0844adf55df80be577aaeac03b2ba9465627791948983137c260547189b251c2a40c0132901549e2309526ac8b0c9cb2253998ca24e62b13c6cf2c4d557e220955ea94f112ca5353d9886e4f6293ac03124e9525e19f9496a94b110ca5249b789f626da12dc03f04b5275609989d4a1bb00ec86e43b1829e0ec2298c49b0a61248624d8920a9270764a4956518cb65942954c45d255158ce2239632861b01e4186560982665822b2bc04321b949ee036927aa9a70caca695555888255522eec7090bb94a0e0389282a21b01fc88645cf8942173ab2ac46927d54ec610893b0847f084c11f4381887e089a174c6df05d1052e1c0814a937b02044de547980ae51e2b29c4692b495946231885eac9f09dca3a52a98cae4aa20e8c65f03a15936218847eac971934ac656498cb64dd49b882330746217ab23c8730ca619cab22c27b0f0226fab21c819078121f6328864b0ce521763c194168c6b21f411943a7a6e2218442e8635074e246ab20c659033608cab1fc5f70ced58f6339963b87aa217a9ccc5ef27314a2e236928aac73115ca5056378cce11dc4345635836a11bc1de56338fee213ab18c44108d2557ab17c76310a558b623a878310cd517640a945caa3b11dca8e439b88a20adc23f841507360bf2174c04f05d209aaa84c53d0c8d454636d95e4934f00d436489a68297052c8a854e580be542249fd3d127fe24fa28ec51d29c958ae038814903e2073ab14cfa5023a3eaab13c37704bd589603684c0a7d300449f45623896614b2a1fd43f04e558861cf8274ac3f0fdc155545987fa0ab2256c6d1008612b29e5c02128b112b625693cb2855587631f842310d5586eb0d8bff02ba3052b0dc16502be2fdab0cc8d9116e06aab0bc6c709591c2e3db870a8017002c0d554bb80aa52eab0ac83710a11c2e385830f2999584e3fb8394ac231c1c3c6560f89a6023aaf3c5a72bcd3c8e36783771e4558360678ac091b7236ca11560ba70e50aaa21d443285558261888114ac0f1914108821701de01442a4560583ba00024c0c6f70f3e13ac4c056038cb608d2b00c6c30e3157fe9bb8482abfb24ac23f510989f21b2488455fb91ee24baa5dc215042252ea861c4e1218557e640b85e08987077c2db84c2abef14148cc54cb8e72532aafac49f0a9512ae49c84aaabe71fac3ec55f18fd62142af7cfcd09b63f4aa30c41d0846518237ac6f5287956ce02995b2940328042f789fcabdb20a442855eba93a26540a2514980c24522af4c0552909579e1c5818cabcb1ce4a2455e38496093415655e1893e128429455df83d20242aeec83510a122e645c81aaabb71fd42d655d98f2e1c5aaead5d504b9575e28394b8abab2384a4e9274aba71954ac755d188aa120aae7c061011d5076223941cab9b09dc1f382b0ab971b7436d85a8ab93199440f81c70bc9571e226957d10a61facad843ad88a20eb424195c5922624b2ae1c73f0c8d5706127824d062956fe0608646ab7b192c9ec55bba77e0134ab355b98382071401647238ac61d642ba860709661c8c2d4867923e956de3298847041a192c49155b58aea181c2d555b3871655eaad8c7570e9a1afaad7c46f0cca071c11e55ad8ca2194c7b155ab8a5a149438193daab53192cac655a788de06d411c423b8cca06dc11d55a58cca06dc11e55a388de070c11c55a18eb2153aacfc64b2b1a259c339559d8c965634acdc9670ce956664668676ab2f19dc09388af915e260a391c723098a148aacac6e121c612f4ac9c0e904555646320863d0bc9563e11a82df919a19ca16cc2df08020b62ac1c32d2b05563621c80cf043d562e32986551c115626992907509b64cd2ac3c4d509da4152ac2c7f52af9560e13b83188b8f171c323467f8cba183433f55818ae617cc2c942b3815a0d14159557987fa0cacabc557f886254daa69c41b082e09e4a69557d889a2142abdc6e304d555e613c82aaaaef11d418ec8170cc621a218cc31d08420c62abac179044955ce3ac8548aae303142a5556f84ee0f0aab6c2772a320c5aab5c65f08ea21aaab4c0e3277d559e2268488aacb11349df854510a5558e0718224aac30fdca9f41538afa054a9dec467277952de22094b710a14a1e2209286aabf0fec247555d87f65502aadc44110a554e62339538aab31dacaabc4630cb62182aaac46b091d554e06282d4a6d7119c9b55551829a553e3ea858085bb031416e53f381e24fcaaa6d5470605552e1f8848eaa932064434554791aa2402aa2c43b250d550e2b394c6aa8310fc247553f8686124aa9ec6e30dbe2152a9dc0e3279954e619484908c6f0df4481890b1236249c31b8592a6d70cbc9b55537856e0b6aa9ac44d10a554be226822691eb10c4a97892b0902102420382db06fa241c47a552f91e62414a9742b387fa1cbc15955338c461a02a98c6230d0954be16d840f06f9)))) (q (q (ReplayFast.packedGroup 6 0x5f2e462890706f153d60d38659075e53d4119539f88fe4e7c1bd57c9920e2342be3d2b71df95f169e4837caf87129424f85a8ad5b5ab41e788711a595ab6b5296ad079e5e3c65d97af1a595f060ae900e8fd3119c19893d48fc7111caa5468b8fd21a2c3f157bf88ce557ab3ec43105ad41463c2967ca09f10c416d504ba0a2412c3d4904eaf7b00440c357bb8722014c1c757b5af6a36843268f7eaf73009c00c80eeaf6f196c2318232ac93118cb24560388c6580abdad58d1b415ece7c585591edd5ec6312852caf5f592449457ad89065eae9bb970caf5301f418f57a78586036c9da57a588a211fabd1c2b5063d5e86b368f84af3f1d940788318af3b181c2ba952b896616aa0e1c1c32a5559869c28860ab830444ae047fb900e218a3f7c3550ff61fbcb30579b8aea181c25985a8af331d94aab41bf838606fc01643a988ba196cb2883a904655e5e0088112af270844bc99534af2b214cbc9c7512ead05fe222817eaf2322b4ac656adad5a3992bc7c43109095e36468978b822e07b20c1c7fd03055e266ec8ed119b25c3474e528f8cb6118c9ba9371251d5a5e08d9696aa9311c4aa4578788de0efabc2c07f039d59c61aa9670af075df4448578182aa559abbfc38f0856094c15a82d6ae8f19642f99746aa9b03dcaa6418383064deaaa6d54d11215df646a8414ad4f5a9c21540bd817a10aabbdc047030d5de622b8484aeef1d6442a56cfad9e0b6ab92c26d077d0e9e23088fb074d51ae03b81c8a6f718249bd476f8cca09023b6d7251a0d0e6ea35801128ed0d4e2308847056e230446388ad26be23ec48d88ab11ee24ac18182fd0492049416d82d50ede1db402f86cb006a097c46c879129f20d4c1cd8b7327055dd6230876b06055dce2ac812aaee319940e38240aedf11642308f40ae57117c9ba88fb046a0c0c327972aaedb4dd411788911e815dae9af89c8aed309b415557678e5e1f2abb2c45f08c238b2bb1c77f10cd1d3e3bd874eaec306440f6575fa94e483a949c8c3090518d632c863483df4a4c0f7575b8c9a5d6ab74c4332dd15d7632684332eb7057410e5759837254aababd637282e199c38396f0aeab0574ac057538d5e1ad43c45751803200ac0c3574f88d2123ab71c80303225b8aba6cdb50ed6358a06cc63d01b2030aba5c11521c15d263908842ad6715ec40887ef2d655d1e2b98634adc3118c32d96e12aad5d168fc83a124455d0e30a85e6ae831364834537388c64dcab9fc35507795cf611e807726f947968f290eb05f64822b9dd46d04715ce602280b4ae6f01bca365735900620fab99c65908c64aa40d396e0ae63117cb8d572f83ba420ab96c35510320efab95c76510d55ca639982aeae4f1604ae1572581123d1ab91c071039d5b7607b88910ed65b744695373857a0c544df80f10eca4dccb015721802a073a826d0cb209a047488d571fa5ee4bcc3cb92f480e701cca33571d82aa0e52b8dc76b11224dce9b99556ae3309fc1df5717903258dab8ac7430f615c4e32b9526ae2317fc0f742eb81ce0baab87c199075d5c3632d93d2ae1756bc692474b82aa1d2ab84c63f10d125d6333847712e95c1e24384850866328c1e78d8286af0d5c1c753918cce505cb1b823d26fa1d94401819101e24e42452d417114a1d940788302ae0b1fdcabe554d8ed65532b81c32d21395c0622396eaadff371cb258e1e9aa710cc2188d52adfb21c47c5474b818a086a3a4d50104351a263a586890e911d3e3a790c0adf71d943e156e58c4a5b92b7cc74305b55bde3fb93a8a56f111c95b56f58f36049ab79d64d2bf655fa117d37501ee08bc3198234ade34e740c74f339cae592c7994f959d12592c7ca56ef84da03c417e56ed88fe59342198d52add71d6442956e98c9a087ab73c06f00ee080a0fcc1f904795b963998844adc75944b70d37304654a3eb28928f04655b7e320854ead571cbc3e2569b84a25aaa9f9d55727e6580ab34c7870f0a59a2160c2c1085509a622182690ff60e3a117c20f26ea23ec117891a9123196cb4d43a7874e0bfa094c8910251545e0d99516adbb23fc18256bfad7e3b3ab6dc0ed04555b666a180f71ac55b5e23b80f11149554eaa9822aa74b4e9446956d58e5e1f0aa70c1ad29c15b4e08a90eaada3117c11a56b9821a5ae20bfc17f2b2559e607b845f2cf15b3e47b88c6ad9b199c9c5417182e205fc01656cb91861212b64d37709095b1e2598550ad8b4ddc11a56c388a611546ec56c1ab7208f2b5fc0f71c555af60e7823cad7714d4b48497592ea01e445254d58d4253524d7d637103226ba933d26b24c21e5c933427984f2027c15756b9821600b2b5bc23d2746073ab5ac3552d5d5ace1ac87d8ad632b7456f86bead5f09dc1df56ad9cae0f3c66756ab86ae00b2b54c619108959a65d886be874b12ccb3485a8845f0bf41d2822e9123224449856a78a6614d416456078c8a581c2a640fda75e03f421556a588aa11446fc56a381e22294b4a569d88a65a72b50c8c3090d5a7e84e9201023e43aab4ec4511d395a6e07b8234ad33266c46e5697822a43acb4acebb01ee385ab49d5ff27a55a4611e937d00ee044ab47d37708fd26be33384772c6e08f49be881700ee26bab46c023039d5a2e92796898a8a08a2b43c12320895a162f99186ad0708a42a29200ad030d24907567fac6e) (q (ReplayFast.packedGroup 6 0x592c10d8f5927930554939d2d50c3a0a9c1054fbf87d23efcb2748a5819e10e47b28e2b08ae196cb26892912564dd4456823304363e540c881550c3a08121bfc0cf256e046c1bf90ad244654448a3816502b60dcc68f87f524dd0dfe06792b70236229469588711a0e0dfc0ad87a90ab23d1c399913d2a22429a695cf6507a234aa452d7eb114a056c4388d2a8edb088c0678633256e046c3b690c906023c42864d417062223a2180d71707d23d9c5f78beb1f8634b41e883009f870fa413b8fc286030c04696476d8236088c3198277019e4adc5d88efd0eda5fe41e488fd1dfa42b4a8891471f67056c68c48fd836a58d4ab782511f651db621c80cf11fa49cc4388f5086ff033c21c8d0702b6086c46388c5115623dc483812b2fb6020c3b68733055e094c1bf82d90fb64322939c3e9065a2ec413b8f6517ce0f447e18d1891fb0cb41f4811b176209dc95b88fd10e22dc44528fc3836a58d47dfd56f1f6710646dac81d12a923f67b2845708fe24ac456821b1f2a056c3fa8d1910a21064b1a48498dc6013c135463386a6088a1cdd3c904350d4e2209538844739dc1118eba86071d7c117c7f31099088e6d082232b8a0e6c15b843906a60c0c319822f118249ca117c45f01ee4adc117972b08e23b72319c45f01ee033c21c820d056e23f47d98765119e24ac11a864f0c5218cc435958d08e22304bef822f08fe3c72181c0cf056e4adc6f48e052d863ecc495964d1b6a5a541814353819e10e410692b71f7e03dc4248f1106a649ca424d80d056e21247d98f67119e22427dfd80d256e37a44248e048737046c1a4839b2db25b4a4aac85310a21d443af89548737046c7e18fbf056e4adc067909d073643ac07b8de91c0a5b0cbff892b2c9a5f7c6da55c588825bac6d080cf0872110411192b72b8a37a47878e9301ee0adcaa68f1108d65cacc0088f12a6d553622f954cab8b3aec11195c52d46117c70b56a3ad2a0adc7d988fd119e1d9470b887f0c9e08d2ae2cf8d056e088cbb28fb3119e033c21c84411122571495896feab8b110446388f730020b6a111c2231ced543e1fe91fa8607114c15b88c1118e23ec45588f70606049cabf87650aa61d0cb6a42239b42088c75d530388320f0296ac7f52fcd088e95b82231df949ce95b964b1e06273e3ac89998fea2132111d8030446505c3b28f5108ee114cb5188fd856e3ecc93942238446600cc0688fd10930adc7d9892b019e10e4106879508fe12146da88c72fbe23dc423884905aa0b6c43b8257139e1d164cc874491fb600c7a848a59a0e0c060ad97ea8447600c95b8223060235d46b18d8f056e114c452964d125223a447d80f106061d94a0b48a587965c5c6c143018446600c08d8349256e033c4528ee91e1e3a4c22982b706020f2447496f32c9a03c4494892f11f622acb7a830286034adc7498ee9282e1d94b6b82b708a6033c21c92b706020c0cb2588fd1e0623cc3fa82db21931d0c42648a5914a3aea7d9c0cf115a5ffc316958c914b088cc0188a486030adc06784391182231c47d88ab11ee049c09282d505b61e6c04182532ed20c026dac0cf08720834ac6821b0c5a251a452c8a508a61164b8b8f1c914b505c3b282b7019e2294ac6862d2ffe23f4b6b8302914b0adc23b88c111f62292111d803256e088c6ba8ee91e1e3c44749843908a621c42429363125218a49b895268447600c08d8349086a088c1e490c91ac636dc6da8d8f2e9a0adcc06884710e23ecc23f50c99d76033c21a90c90436056c1fe9806a19360341e488ad125659347a84fb392524dc447d83a72e260c0c6c18daf01e23e9e23797708447046c1a482231b6e36d4c028d8e844710d408d8349019e088c7558ed11d9e115c43892d5090a24ac456964b04363b0c1b987f52605088e067820d02360d2415b980d30165f847d982231f4e5f7c8644fb3b01a0adc067820d086a592cac6821b0c5218b4bff89c3125660247d9894786de0d9c4a382d49f676034b268f651ece1dac43187f52b89088e067820d086a4adc08d88c7115a23dc49582db05aa1d0c42687f504463ecc0b2836f2c9a3d627d9d1551f665f7a111c04d2a1e088abf0d80d056e083421a980723f63f0c0ad97e0afbf10d4bef580d88a611847b3580b856e033c21a885310a21d0c16d88f111f24dc49af964b2b1a18a43fa98099f2e3d647ca88712a4d601e6838d2d1a566016438920e923f241c48f576faede3a7422e8ed0b0070fe4220974eb0031d0c42957ff8872083445688f32ffe220ab33c27707d20ac40229666afff086c1b582d4affb09dc85857fb8e660ac2bf8d7f125155fe61f49222afef37a41e58df8afeb3cac22d97a0afe70d0ca3157f1884a593abc5d78b11895fbe15b845305fa220c136834b2c695fb61e58f40afd7427c8999511809a5442bf4c35b2c9d5f9e30e8844afcb0c441a457e388a25932bf0c21b2fbf2304463891b11ee5f6abeec0492af55f6e207836505a9271622e8807138a4aa2becc32909250ed61da8314860f0c1ca8c43059032504c18983be86030c142048300afaf200c42156c78ac65b1ab9ad52b0c824fb2ae2c61d2e691fe6ae289348fdb1fe43f69050ab8b571423f57d5886e19340b2821cafa7114424153f388c64fcabe8c047030959b622d966c85e30ad417857cf8c3a20fabe6c8ad0439) (ReplayFast.packedGroup 6 0x10d415b815f079a0df47e2891e880355344488401056e233c73f8ccf1cae24140af9765879a0df2207c40f069a37e4aa68e9c9c574adc7878f3f069a38aababc44d27f15afe95b8e4b1bd25d5c7494ecf8c224f1a715c847256e3a2476796bf1e1e38ac21a82b72eca580c107977caee3559cadd818aaed3088c05e8f509c1b0fa4abe844d1f7e25546da872710864efc7069566817b54d4abe844d042211a4ba793bf2ace12441f0814b06520cd405e4f9581e23e52b71c46d04ee118c32d964f2dc60efa16bc8f311060db416b5757856e5532ba6c3f9091d5cae1e896a127b157c622595f0ae430f2cb4755c1804a007cae05707a6ee5f4ab7fc44b08551fe61e587f8ad5b153cb56854c85e3031417856f587fa1cbc1584f33886e3cccbea56f3804a007c087569588ee084c9d7969510a55bb6011801d02251f1640b87c4adaf020c10156c38a66191ab56c4b30ae10ebe1e683aead2b1d4cbab490b887a0cd4a714903886e0834481890b12364d7c31693d8accf056c21b820d2cce0de4316891eaccf10dc0ad97cb27b159960aa8378acc30f2c795562f88c65eb2b11c35d077d4dce190827708da4dca1bdc34d06f526fe190827708da26faad0c4572cc115fe2bf87d8875b0d341e583acaa231ae40158360a7e74dd49b893f290b71d9442d5509879a0de29e4c7330c32588a3fdc6570ff54ede3fa93a8a73f0d341e5939ea4e722b4bea4da982be36a2925c1892265477e46197d48447088c7d9c44b2c5d3e7e1e8929327b13d9630a881f108534ae6958f0e9e670594be240eb84c603ac1774d25831205748994bef822609025f3c469276d2e560d089c4914b0d6c1e047c58c1252a2111c2231ced1eae3ac884c8efb114422b8f408c674dd49b896032aae03c45f342238446368223ec3e9077d0dfe181945c8603139437e89b284470c04319822308fa1eac067877d241e3d44b52837f08ea0c7479597c70796543c452437fa56e34941bf83fd23f60f2c79f88711e811eae23e80cf04461eac3bec11b0eb221343978303278a1fac3be4781893e128cbdc95a08efb1f2c3e2877d0f024f2ca5c909d23fe4814bdc85432cca47f426c8b948f5711f4180863304463d443d583fd256e3cac77e83cb23f51eae23980cf02362fbc84e88e90cce0c74a3b810d2e4208f223ec3010c66088c3d580cf08720cb47a896a51e565f1c1e5964d125622b410d81552f6a11f423a831d114a0ff493948a5819e10e41e5964d125224ac9ba88ad2f42086c0ad8cba88fb34947c683fd019e10e495b8f6508ae11f445297f707960dfcbd78484914b488c43888a488fb0ff495b8edd08fa24ac456821b27923cca7b2c3fd019e38147b28f1d08b6196c7cf88c1118e4dd445582332cda06447af86150412020c059812b0ab23d1a7cfc3fd019e10e4a884d259a4a033c21c92b71e823c447cf8f671a5a1144b568fb29a4b033c21c92b723be115c6928de91dba0dfc67597ab2e0d3496067843908fa24a44959375115a592c10d815502b632ec67c8d1f2cda1fd49bd8d24a3bf38147748f1d1a0e5c340ad88fd91fa233a3d5c223065a0c0431990c917de3e341fe92b702363bf43d587f525aa5b9414e85712f664854925837123a92fbe0678439256e2fbc7a08f111ece34b41e584511f67056cb2688c304352fbe95b8efd1ea211f468c892b02b623f6456821a88fb115c23e4849aa1216a23d5c439256e3bf47a884570f5622b4495847c8f57592c7bf447d890a5bb443883cb1e7d0dfe7748f0f10e23c42180c2230c6611f4180430582ca424a180c11b08da09dc06792b707d21eac907909d2f72599c39383011dd22c9c787895510e2106420d8f11060a4a2a180c11b019e0fa495b82770f5647ec180909d06fe5a54898837306de482c42491cc86ff0fa413b837f2dad0c0613b92b707d21eac1808efc8f571d64397884d0edb0ab4bee82b08603046c95b80cf06020fa413b8bb111fa0dfa23ed2b71dfa1eac319876d0446033c23e811b215a4adc7d996d72d2a477c8a3447d8f561db41118633019e10e41f48fb32dae11f446788ad2c96086c0aa96c288fb0fa4236827708fa504c40c8787077e094420c8bb112a911f67b38bef17d638b423e8fbf032206f411996d98cb23e6ab6bc3e908da09dcb6b8825282620643c3956f077e053c0e58251083200844aa56d79ece0f446964fb387d2046c95b909f1f665a5489981652d8749cc7bf56a38fea5f3ab4ad7b907d201340778023004a06343fa92d50c3a2134395883f0ea2597a7d9c11b256e3eccbf547ab8eda088c1968277087218cc95b87ab1dd237a478795c588ae196c4389379090a03c4494937526e208ccb2895571f2b0644401876521611eae319876d0f56088a5f3c765063d1eae08d832d08da09dc0678439256e0fa41bf8f95215a488c5f387ab23bf0dcc1b7926f1092478a3d5d0ad0436451c463804d111e51dc07780230586063418f87f525aa1d9442687150e861eaa7cac277065a0fa41bf80cf087257145f388711c0a2dd45b884630cb63efc0c88233119e22b4b25821b23be3d625f3c3e9065a3d947158be917ce115c32d8fbf032208cc46788ad04363e548efc37306de1fd496a829d23bd57161f4811b065a033c21c909f2f7222944388e0516e2118c32d8fbf032208cc46788ad2a23))) (q (ReplayFast.packedGroup 6 0x17dc50c582388ba3a52c0bc433302d53ce32994f30ce560862e8980caa33115c22984511d41417e82f84eb20f9446e88d95192579607e21c821eb03b22b4bee581baed64d6ac0cd819172617bc5c658198bea17ec5e25817a526087ac0ac6530caa1944714546b81ee51aac09c6530caa30dac08c4552c815b4607b96d0b01f17bc7a2580d80fe133a00dc01b002203bac05d68d0ce95f3ebe597ceb013194c8be5807886645f2be7d05f2f9e41f2bffc6a1099d5fe632085acafef10e410e558fab1e2722b1dd63b0ce953cea798976afd7194c22b917cafd319dcbf3c985090d5f6e12597daafc31894295545b8876516a991c4f3264559c61099670afbf014425e57dd8866087abe5d7cb2656136c99c57db849e0bb2be7c4d920d55f2e27384f326355f1e028854caf8b1b6425e57b59b5a17f465357b3af66340c2fb8f56af6717f42f78d04ac7b194cb1e569b888a5a6c1c8838f049605c2bd7c3450281540e1259502a667092c99957adacda2db2bd5c0df00595e861aa847107795cb622a8484ad7f004c008810ead2f25642c75333849a0aaa851d333268a139c839500da01a5a5c851811d206d5a5e08f812120095a364668232a01b43cc847812320190b7e32a82df046559a63288672ac4301a4b1055e18336461aae0c6ad0b01563e4ae8674aa330bec97b528581c608a2865d0cb05a64a12a88c675119a08d2a71d5ff046951ae22f95d2a7971bdca4852838caa1154ac74f4783be19da094c129090d3c9632885bc9de7006cb464e2dafaa5104b364ccf803a00440c64bdf88ee5afa5cbc45708aa38b2559c61d27be082a478c1652f965f52207c7db081d1fe61a68db4880306e414183c286171b5436d883c85d7116c667422385d6088c200811b06162acc23a95c12afa1fcc3f587f92cd2219a3fcc2232afa1004b828ab308ea0c7408d82eb061657044788819102a20b4415882917be2e5c05995e10ff12f7e08d85712f66132497592cd25c64bb42718f251e8e0f2c7794b9784465c145cb4b7587d209dca8c928a969b1b7c1354b298e4e210a559c30b05d65a5a478c43f29c51fe640a847515651776a3c826b0dbe1522185c40111e211d42ee8223256e1fe4433830b08ea0844226957d0fe61fac9d7842b2a2241423fcc8f1080211d418e82eb2f421774190880304464adc40a87f915652b7e01a83009567084422693af12a91fe65598adf16ea2d345ef8b2908aa069c21a87f8972f55f43fa844d2ee200ac4aa47edaed251aa2eec40110320fa4478956f2826552408d822305d62094238830f2e5a11f40a7825108320d743f681b90bba1224113928303ea210c41f87330e5656542b897b320a2489c91a903709b62e5a3f6c7870f0a072c244802100224f2c0c5872b0fda20f2478c2232f42046c47857a184461004ba6c43f08d65d32bcbc835055d0bae20097930445098e13182ea923b0adc48e579388ee084422693af2f25039e073817504555e5623b9717063a073a3ebc3b70fad5e2622887f8aefb4274817811d21d55dbe0099796aedb004c0088110aed3008c00e810ea8674e74a19570f84a200a400f81cb078d5bf60128110adbb0d8421556db8ec25b063f9884ead7f084c9d7979486ff1d441bf47d7829e1f5c1b054f5869a116ca7a56bba5625dc2953c437254d529eab3816b294e569a953c64d254d5ac6106820f1a852fa60ba8be8acc306bcbf45385a70a4aa2b26c201041218740c655c5837601bc1044fc58cca5b024a3c20d2fbe251c1104fbf88925b6a3fdc45d0ff5224623088909b53056c6d44f3f8cca52a2787c15d228d39fe06293be9c1b0d347994add88824ac247ac42f06f9031e15c80c705b510067c6840115ba23d495b8d2a91eb088c56e8e7f080223d4c028f3f256e3c3c1a6842f2afa1f6c22b8fc491eb4adc77e842f2afa54d419087db1c1a21c43a18487125624149df9567018a05541be88f5069a395a706c32108ae4adc7878f3f1d1210bc1a68fbf2c9934aeb308efc97d303a41124add9cfe100423d82231c1a2b74438975f08f62b7495b8be91a563f0e21784311c9534ae13b95c51c2d247e1ad891e97d311b4108844d275e4adc77e8bb107a23f0c68c4add88da084422693af256e2fa456e8d2aa94f56ecb5c4e0d87d210047068871244538361118e7f256e11b4108844d275e2fa4706519385ce0d227e2c47f1f7f24ac482978106f93a2e74983cb1d3939fe200847b0446046c47896fd241d38ee21784849c571f6c41d4dc78c7a5aea200c4012fe63d42667c8d11226333a6dac2b7086a220a667c34d079a5c3a200d76908023d4256ec3fd089a3efc4aa8db50e4e210c0fa9566923f0fa4b2748f1a94e0d22200c22328ca1002207c15506f91006a9a87432afa113495b953907f24ac4bab976f08024efc062840f1d163c447688e2d086a0adca9b976d11e1103ebb78e2b1d76559c0b595bb277e4adca9a82e92afa1fac36d844d0ea2036c207954d2dba0adc1368adf15ba5ac40168727013a0aba207cab11566255401682818e4e027414082ae88035dbc3ed92b708023a2c7888ed11c5a3d046968f97086a0adc1a683cd02be5db48c944018fb638acb5f840f08023a7471d8ec319b25e2421a815f079a233c482837c880338acb5f840f108e5dbc1fc87db0802371c70f8cbb1bf2) (q (ReplayFast.packedGroup 6 0x128481a9329093e12842789224a65b2ee45e0887116c54ca6250849f245248dc26d9038a643195422d980aa61f1cb429152c58336448a8dbc47326f93f968db84a124824b1426b8fe524b14b862509241236e136c26b9259208a000c41a883924e249bc91182a1052e478c8fc9745008653249c38776a58b128424f923309aa4902961c15d22754b062799740a567091c12488829fcb3f9492752ad88e608f2952c4a1094a57e2944c4a1093e1ccc0598528a37b23144ad8590978b115c2414a01a37a2f145f185fd0ab6280452351bd8bde17dc5e78a430ab628060578a009fcb3f9433d939ca36f127c9195177823a022a88ac05b024213e404750c780ba431a86cc791285a5314a7c50d780c200d4a2150cd8d921c62863c03503ba0242862c6610d01419e83392512486137c91b5097a1ea43cc3369100a11b42348c285b9247d42362db85b52319420e30e85b09fbb1fd47ee5067a0ce49142719234a0cf13d426e9238a093017c2c3504785ee53924e9c9d3286940ae030803303c6024280fc837091d400e38283be9fff3dcc3b58f708e8f0204aeb47378e6e1e5c3a34ffb80ba07747dc438580a60e127f8c9910e393fae36384f3299d0f5e1eb834880af015caf34fe98062048c0474fb989e644527d4c6c32bb13e8e2e89288922f1584372491588822142380d0b90d9b0124156406780ce53da347c87325291a2e36384d928f9176e3cd873705a61d1a2c3c6f1287d0ed621283b4899b0574bc5975a899702b4bd744bf8ed6132a258c4550caa45f21e9c46b10d101a63308469047900be0cc93d3079a5e32001c003005e0a5c8fc402f905e00bc001806907a60a4c96384f120910f4e0178003105e01a4994904480d34b0414992e0800700bc919882f1052612c017806909a613c426b800329ce41c49a182a10d9a161c95680430eee238449d84b0800720bc414984b005e01a4278800307a60a848224003905e20a4c25802f1062000c03484d709e24d0c9a793fd21190f4e4178829309600bc03484d70b0e12fc95691bd06e20f4a25fc82f1052612c01780690b0e13c425f837107a640ac15391a8897f134c38084cd208d01a6269932d26a601a4c249083267a00dca2794e7238e0e7c994927f053a4aca034c2a725f1000e269855320ce12fc15082a7052e4a04a7385b30bb64be42749331254a4c3c8db8915073e01a40f088b7000649fa2edd2c109d24b1a017c82f0d1600bc34785db258d1a3e34784dd122e4d2414b92c2922f147427b877920911a3e96285db852e1de49a4402f8d1600bc92743d383c20f4a017c82f24b200bc26e9240805f1a2c414882f1fd600bc2ed8ffb1ffe3fa427b82a11f45176e41788290d163fac01784d329ce3ee4c25872b0e02147434790832566077412586e50b060f4c1b985db22ed1a3e41788290d163fac01784d329ce3ee4c25872b0e02078434784f723aa092c372858307a60dcc8b785db8992127c2ed468f8a3a20bc414868b1fd600bc26994e71f72127cc25872b0e02411c12586e50b060f4c1b9901f0992176e40885db1f521afa1e9c39f07a6245448b87910d1d3fae9a9934f09ee1474846402fb09620bc34584d329ce3ee41cf872b06e21b3c28e802f097a160c48b83d303c25cba48bc917122a26ac3c898469f7347148e384f70a3a40aa7d4c5330b3d00be0178055264249fa345cfa90d16134ca73984b105220bc84b90031f723ffc0f087791fd63fc47d182a71f813fc61cf803124fe3fc414e8fe8a12f134c34590cd0d16134c38093e89f531a2c2a18fa90ef2431a7d4c543105e435cc2584d30d16539c84b81e11f5220a486c839f219a00bc02b927f218943363f2872b10521c0425e85370b3e613a3f2c5db27b91a2e2a187e5054e43343f282a10d1600ec8f1468b8e56134c3f2804b097a20a4c25985324de160c34558538542478a3f2d85320891a4e34987e4b0a720bc92c84e52481507ea0f94c8a693614cc2a933d09c24d22c2ac4e509ee4cdac29d08320f613748385321a642420c0f3901ea64307a40f19176897f12fc99b932109d24cf2994c4f125f1419e9949067210613a483d5329b0a613dc2789328b0a74cb42769348b093612484184db2659612626b84e520cd12fe25f932d09aa4d2225fc4bf09ba6122956d2ad25651546071855092df4e1c4b7585180de02d2c27d37b0991613601a808e923b116448e584b9062488aa28c6fd28a1612699484d7266d4c3e9879331254a46dc96081e1073e0dc41e958478fca1a4c85b468b86e21a2c3bb53fd80ea4ff2c22d6cb26b5610e2f7887cab1f563c94a5841834224d2c1fc8731e25477e8ef847eb07b1954437867507aa5942c1dc6410b5158ee329963aaf7b0074bde544f89b6077499e94e7238d1a2ea27868ab07316a431d8680a55b4ab426b92a4b06f192432895812a0a19c27e2c4691f8902a6009801101522acac1ad3d9288259025cac34d172960ce1e4884086ff26641bf9636b06311d4433582f8e061322c16c3d50ced60ae30c87250a4560a63258c1ab04f1d4486058258ebe1ffc42a4925908e0adc4929526adcb10dc10e56db87fa5b92a40c2112901598622596daac4f0f9cb3055bd887e5d3aa70c16f29c1239601f96268aff10dcade435f86be15fa036c06d11c94abe22e92aea9bf1c9ca6f4aab9556) (ReplayFast.packedGroup 6 0x3b6251849f01da152a52bd3a50469291e35a86af148e1e22525c4a3093e5ee42a5448d887e1232523d153094a2ec2516c455086612123f1c10911d112962528477063a1294b8b84a508ee199c532802b00425af2252c02114ca00ac55481c9094a4adc3f18bef154a616c5168a4b16a22cb45f185f7005e056c54b4a2d96c621d452b8a2d1452291c1e5842f2e0e59b252bc875004200ac0e48a57231d2aa65328bef0d6a1abc015802108e2206418e8867039629e43c64a9b8c964e1a54bca8102be11349588bce952360449bb95d094f30fa4ab744a58942129433188170bd5295e9f48b4903362a5a3f1d2990fc5287652585fd179d1f8e52b8a1d0fc619545328bef005600845b18a3d08d60c740e58bab14f217dc59f966d26ea25dc338864915ba2e9253cc46b10320f941e08419261d295e5f789f79772156c4fb4a1da88621d43f1845513be295c2438485085a299401592b1143a5d4450b9795228e079c0ec82de94af29943f189df005624a4498937512ba4d6433b85ed254a287453c49df8c9610cc25847e38fc62a6c0158a6513be2876b82844d2d75277e5f78ab910ea299450e8a570b5e5d447878aa88fc72fbc55c89df0ab6299450e846b063a2abc32885f72e9a295c32593870fc62a42987c6b50d5e2064a0983e52842514c1e14a6594ca4c3a970c49f25c248cac33d39d08461074434985390562142b34c46b2abd4dae235955c94cb2fbcb34956926d6189453294430aaa2e22a21cbef17714dae35a86af163b23a4a21941694cb61a45d585ed0c3a5e54c2d867112ee4dd45f786b50d5e2a94b368a650f1a619a532c5ed0c3a5e54c2d867112ee4dd44bc88ad154a59b45328a710bda19c44bc88ad12ee4dd430e8ba52faa2c741f596692c864dac0c8935916c5299630e8a65168a5f5495b8b0aaf2b192c3248a7493e327c45058557173127c62ad855513e15786250849f2bc159a6b34979508ee199c3128bef0cd615c4250849f047a07dc5dc89f71712156caf0d5e12b121364c23c4e720b95e564179636acd361a45d5966930b62fbc30e85ed154a2ee45b189f7174a156c235955d0c9229c4338897712f24dd4456966d2cf25f54ad48b3f15ea2c7456a95490c7e4e5ab34d86917562a945f7861d0bda11545dc8ba510ea192416f94890322069c2178b3f163a0facb214bef97de61a4b349795175559a6c249668af2b19445f798492f2a2a9422a9847240617d430e89f7174a155c324867112ee4dd4c29966d0f06619ea098b3eb08f4c3c3128b88abc3128424f931925824cd25f7d8492f2a2fbcaf08aa517de009c0108111308e00ac0e58a3d13ee619c87080f715ea1e0cb16941310662cfc1e79180abc3611cc248bef005600840e58aa5147a2eac2fb95e083df5d6c0ae81ee8b5f00ac00c849f094a1fd42d7586b8fb6213ac34c6152549619e5d5819b1479560e3c19582863711d418d5865930a120a3c0d8491f661e02c31c44b10a557beaf78fa0b0c317f4338985f92ce5d6ac2ec47706395e56bca834316c55e56a318b6297df00ac01080270cce217423b979517dd59a60139668b0b71954552585982be00ba9c3c67112ce15fa466c8cd0ce12c1e22f983495c7068426646b982b607b21b0d7f32a762ec47d980bd2eae2b8c9c389e30ab6009c35a8fb3059254d4226821100561ae4b828361085611ac583886f2d154e1ebf98fb3017a5d5c013953b0d6a0b24226821100561ae4b828361085611ac9c35855ae0a6152571c0272a761ad416495e70c9e11341088ab916a2282c5808ae3041e116c07b8235119e5c145a8802b0d720d84596842b069a11ac6da884717e94e1e9c382b715a9615e415861103960f0ac2ac02b15ba5dc2c29c23501ee2bd2b34c6672cd1613e3ad9534b0971134b7545afa83a06142d7484f88961d6c42758498ad650faa60d7d52982164ac23c31d08ee12840158021094a20943318817039217aac0cc0e30a954a263129288af5f0d54bd7431b8f060c6ab2dc75b2cb5602e071822aabb310ecaec57cb88ee5692bd7c7f7088e0e42b21c35508e2590aba2c49f094a20042d7574189b640eab97c2772ade20bc157566990ba11dcb4855f9893e12942d555e784224e72461c8c3043957661aa83d90721552e234954aa5c3128492092e109b24982ab9c9670ced53de0788230a99f1184a794a79942e29e40cd8a56a98b064440185e6a61f480c9448b889403480ca6284a1093e19cc33a85530a4a6064250849f0aa64c3c50054c597266064b34544f8ca61a3aa21c1090f190f561ea866ea87f128c24f9572a86b128c2529434a70f2ee45e08aa513ee553457a5153a2a61ccc9c39152a86b084ca1a5387893e12842b08522a65342348c35153a4062e224d0c46922a5229e4d088a701fd480e9019329287e510c250938709de48e2a21c49f09ae138c915543f893e0a9ca1f84d723f950fe25091fe86270c4c08954358cc2191a9fec4732b49480e9fe932924060a9c92853fd893e4ff426c9228a7fb128491b4b8194a221bc5254b7b97022dec4398bf4970321d45c053e98332068455753878942127c9125353af96139427d84f126394d3e26b84e320c14d263fa97c2a66315149df4b8190de2e025e4cbcf179221bc5eb52a58cc64a92994c49f26524cc426b84e520654d0e277906ca663))))) (q (q (q (ReplayFast.packedGroup 6 0x845d884a516f6612c3c04021a2a6006401384a1004219eca1f932c804312848a9801900424e74341841d113a214c5578fc10f7e15840138b9d16b621c45cc401980322ec47f28b892ae6006613080ed0bda006450b85fd130a29d200cc01901da17b401597c313ae129431a865316c61114c2588550e8628742ad868f0cea19245d2468f8ab6194c4bb897d13064dc444789330d1e1ec424388030e2a60ca4ebc02113ae17f44fe402b803203b43fe8a70803300ac00c89db0316559a4edd30f01d926fe2ad97e881db2d8c130802101da12945088a51150a0844226984b17ea156c33b8979130623cc4999355090e2d5c1e483d116661fdcb1983550e86529457384312f1e113cbbf40ed937e008413089db13ae612c505821108ae194c076867712ee260c9b889332a4e4d54243978f13c627a41e889e1272e279a076c0ed13e227845e4843113fa19249f749bf88ae194c01089bf15aa10c4bc793ef126219244ae86770aa6156ca1f8bcf179227c24dfc45704c228845148a31130624cc242842f147a4d5452389bf2dee2c2a518d6470cee19242ab80ed14ea2f2453540ed8aa603b2514c26114ba194cc278b010ab619dc4bb93712d762182510c4570ca60984b7b8a2129e64fbc3b5842f14c2613c5964a21805600649db979503163efa4c2c02b003257e4be18801030916be3259647130a2f12130c027043200ac00c85af030e09845188f0f16d509862d78a7104c118d652885fd17ad098610c802b003216bc0c384a504c218d48a349f78ab619da130c219005600642d781870c960084329964712f2260c456893313ee2f141e48a9713ae28a4acf87f7072609845104a97879210ccbad83cf16465ebc5a246f98df225e22d7c2190b5d1af621786bc946f4dd49b89359298a1a3a35ec3d109051ad60ae97f68d5f11cc94b46a7903e29e21eac55507aa549a251c66516a100862518bb1094a009c010984916f5008697080208c6b29440ae8bd6894700847f284a1004e612499644a1948e1af435a86af0d4e128c32f886b10ca108ca194021804e291c015802109422ec48a9861f0c1a185c2f68b5b146e2e4c5c68573286a2a7c0e58455033618d48c58803231e21645ce8a018cbe2192250cb6316922e245e49331094a2a5c5f18a010c222a944bb937526e212849a44aa5a66219cc538cba50bfa28f2250c4a10d1e200c2f3819126b22a92500c4a5152e19ac3348a012bce29c25f1c4a517c52d2625292ab0c9e19945c48b4917814d262528bc917ae29444bc88ad26da5d745424b49a69221cc5e48b4914e2280633985ed14014db601593e8a6932f24998cb492f294aae109939c94e325e44568a3d14e25d745d24bc98c324d225a4c56516912f162198bc496c7009c5b14bab81e247925c0c5bb23fd07e60fc974e897f21bc25f4af588c62aa6b2085f72b31009e7d9802695031184a504a43866a2f9a1b0c86f06c10f6623283d8926f194ca93436188c212fa173d1f724d20bec87f4027afe60b9c5d8893714862a043258361004e154c2528add256e2e045e485fd15522fd45d58b2c955321bc5e04a81950221bc57a4a43948624dc5384a4385ce2ec41b08a43147a192c5548979115a15fc95589e713c210e410e975b02aa5d144fe52ab85ce2ec41b08a3d0c962aa44bc88ad2b1a2b52901c15504392aa61738bb1004e154c52386750cee193c2f685fd10fe2aa21a3c34708d24f5257ac4a51509290e56e82e7176212941738bb1126e5e541b080270aa61594aa08a4324062bd453a9387256e2c8a901c2e7176224dcbca80270aa60d84521867112f222b450b89f7256e28a257ac2e7176224dcbca80270aa655041b08565148619c44bc88ad15ea29c25dcc32f25212bd6bad843915a9292e21c975a948717b4901945287b30f6485f49f78afe5f545214937926e556a49ec329091924de9988026924b118cb2043b1876210aa44ec0210032147c05a449faf2225e21b0d29f004e0b9ca4f834306c10fb6230892486c34a242b84309841e211c2319782804f2b5401397f31771009e3ca82e71762009c1848b4913ed0c26afa8a4b018a128c24f85490e8611041738bb114e2192c21c821f118e23dca9b92ab15e9009e0138a4b08820b9ca9c8360804f57d4aee84d3148e1a9c25080210032127c0139227246a492418491d504d60d0405883ed26da516c9f281408613046cb2b8043126e24f4a16889d061243cc09695cf206d57765c492992d7a480cbf982e71762292c4f8843f2bba5782b5ed20300424a6452594dd232d57d625195f4aa83194c5e053e588d2046280fc4df09f2416a173d153122a20dc80f82e709260cd41a08a4aa03f245422091530cf64e74211901e85cf10fc244955b2d7a4f348a98915106e124c17395b30042454c48a88372a82119435793e52f2e07ecc2a56bda2a6119caa0883712295aee3b58af4abdf188c8a955739762187c8a95453971a17f451b544382123e9a9f4d7052ee14c3e2f69348a54b02b4b7a51b7ad1e60425f7d5730afd2f8e4398bc0948f291c5f187b52a6a1e025f1d43f148d2eae329938696a304248db4b498946127cc0c4b3f88aa5e3a55fc4530909291eba98a47157e2ec432f9866957f1294ba94ab990de118ca794aaf8942127caf74aa9a2a62ec4329934917ad2a5e3298655157d) (ReplayFast.packedGroup 6 0xd940678367049e09442158447089a110452f944907a2299a1b3c21114d90d96062811b049a005c00f824b082e1194237846d2de60d9c08f811d06ca0d2415595e32d3e148405a4365849a005c00f824b0f2a0d948e691cb205a475415380b50f7e1eec8ec84d323b627c48ee436585a6093400b801f04960dcc05a933306ca0aba1b9c795049a134c39895e306e647cc92d92470d92161c3dd926286e71e543df87b723da49144c2924886cf11bc23696f308ca093400b801f0496439c87482d321f243ac1a483670f7e1edca8190f721e643ec05a86c913025894877850521e1033606783c9049a0944b1a8e7f14a603341b9973f2f4251d420b8a8314b60adcaa696eb14fd0dce12682512c6a046c1258447071a0e3c0f89333055e0dcc1698365023a0d9c41483be86cf119423696f306921ef487c43659f4240f49d787bd08ca07d62368348819b39fc06783c9049a0944b1a8a530236092c52f80cd03ea06440f881bd14ee19647d583bf10060d941b3881915050d9e529820f049a093c42384630466233c46a89c910c61d946da8a5b23ae0c7a1b2c36706ca44b27d5c1f5032210d4529820f0236113c238846d04662a0cb798a5b119e211c07b82b711060d9c86d41f5886a294c1e4811b049a094412583bd28ea11c4b798a5b150603dc15b90e706ca0c22066ce7f0792005c014964d019a39fc0678a5f03ea09341e4843504a258d45298017005206440de8a770cb20dcc16982cd06ca0dbc7d59041201e1fd40c64fab94a6046c08e8231119e294c10791d71f5a3eac87e90f91106113c42593aea3af007cb7e51d390e22a0a1b9c11b003e092c012945c860321d459f41f5849609341e482af04a258d40ea811b003e00941b88373239640b4896811d0246439c8ea810f21760bdcb2791d303ea0c048eb545da05a047408890e6a8b7105c1de545388ca10fc9d754499426033c50f43af869a0ebaa1fc815101e29944cc543d879653d23a0c74d287a21ac31e885308361d02a1ec41710a5208e4118fc49c1b0f2c70654358e0653baa19cc77282b155c2aa8c80a803156c73c53eb9a36156c6035157a2ae409c8d781e32255455e9f5901903ba455a9f5c1d903ae415a9f4c55b1c31416e9a7905a876311a4330973d00d2595410984412ab64f5424782e107614f96aff8232a7c30d541ee8390a7bf1d8cb3a53a38cc22d129cec4552d925b429cbc47327d54e3e22a843326d14e1e1629826a6db155c33b5349833617dc16f533188e6042411c532d8f0e60c2987c62329fd4b8632e8680a5572e6443452978ca22d6a49ec3f9127915f62be81c10bc92c2e011801d16154a2641188210d7d49f62fb887ca3eb5c8c00a90b8a3a3033cb6795a8a2a711340c09592a2a321cc35e4cdfab02337cb2050dd8bde15cc3389051aa0a164a453c65f07a51dd64538774978b1d0c44248c38866230c5e24fff8b5a57a42d4423f8cc208fa7f2d37526b13f1633188649f7f5e341194f5f8cbe21a45cc886a9eb319340b294c09e1f066cba34cdf92b6234249cc4ed127132b601a805f2c1653e25fac65f0f1d2f8e59d8ba1174e2a845368e2d16312f5e1118a0293c70dbc4f14bcf903e06f4ba14a218d8e28848e849898d8652f44c4827522f647841cc8071029258ac03685df23a50c4e03c8312803302ec026801897934df420b822897832c4c0ad8a68825b01bc09694dc97635a84ac64ba58cc2113424482292b764fac11e80bb00312e7622595f12cc2214c3a986be97331c1c4298739031d074640c81d09727056c1e896a104352e3603d93f497131ce438486be96f7493487f812120852dae95889990832105c26888670efe29925b1c81928292d6e324867296af11dc9d14b49896a03a42a54b458ad21a0a599d2a30c2e4e3a596c6552d1a19c200cc01924f90dfe00c837e964700647e240a9803202a2585c0192d352ace00c8ab282e300640b841bf803206fa580c0192a2d255600c895495cf0064a5347ef80321fba56ac01920a12abe00c96b881fb006407e4aa58032517254fc0192bc92a5e00c915095230064b2c4a858032597a53ac0192b7129c600c93de94d70064ae34a65803256c2391c0190e45298600c93e094bb0064a6f4a5180325122523c01923e9063e00c818e8d7f006435f402d803200b2445c6f100be1b2401a8a4729f2294404883cd11164642528c6c9220d291e37886c92a0d28f602f927713c128c637890cc9453198c40b8864944301d4a8946938d8a1a4ca134a1d824250f24a0c14903ea1744bc2807f28e611bc886894107be503a50bc7a90e3925062d181f5128128462d1940c941705240f88047127d27f637594011f5127c6361858693d30f2cbe949e7879e58ba4f1c1d919be32b40d38ce89273437449c8fe893c3017cc2649db816a011c11549d78d9209d24c2c6c90b0f0bec032858692e736d4495489d9f123ae43b58f868f033ffc758468fa95a25ca31ac417091114f622a84330c965b2c10f44ab87a22a42252c44d21c614f442a44a18ab645f206ec01901ae5eaa06ac01901ba0352130d1812062075c8994021af660082047c0370956023a015c015292900867ac8f5f0be6341a00cc021176200645328019251200ac5c440ed8b7648da015c02117622d8c5e0887325c1009e08495a6804357bc00cc0270032)) (q (ReplayFast.packedGroup 6 0xa40c5824b162628cc5c7815f0ae65dc444d8a69086e3d64896837103dd226e5c7857314662c4c00f86b1099e005c014818b2ee229a421b815f049a092c7ac912d225e44dc1b889e100be1bf444d84cc895b019430b86a9002e187c25e80290c46062c12597710d7624fc5198bc113de29a489a9093225a033c256493f80ca188c01486172ee2187c00b801f016a218c358860d099e1aa425e818b049624fc5128a1302ca260249fc24b127e057c4c0c981226e136c89a4981a02e405480884d9203620e441a901306e2407249fc9e514be0224be0486380ca185c5d0406580ca162622695352d121a12290c0892e21019658c8017005201940c285890a42218c51f815b06ce1aec4fc9093019e3ecc56b486382ca28e489d85f3127d16263fa85ad10c61622290c065142600a400b818516321484539815f227617cc95a8a7690c726643fa85410b611aee00b80251f6603ba032c6bb250e2d7c4318455163210bc86280650d760fac49f801f256a1ac434093db0c9e485c90985b72d1e08ca49fd2b5174d1aee95a90c529fe0ff435d4863a18a2a82032caa1079201941b3824f04a24ad4a7f86810c7e10ac22586bb000e27ca35dc6b1002e007c01486bb03a6209c10296a303190d9e2b4868480cb0f2400b801f0052105c958818d256a081410581d3015a3ecc20b93f929fe21443ed806513d6105c958844f163210bc1b3949917c611b45368ba1177a27cc5688af10c9a211c06782b7128d0d9e21784172562113c4318367115a24ac2428bbd10e22ed23e2d7ad16690d9e22787bf0f8a074423683672faa2f4c4fc889115ed0d9e53f8a8313b20d9c52d4863919e4dd445689290f7e1f14217848503a2218cbea91d314fd218e5e9887117951f163df83cb14c65f545a047bf94ce5f545b34731837a536a290c01700521fd4ac28185166514463fa937a862b220cafe426f886e3e7a0fac6630f890446193965a81271584342400784a2092c1f480650fb6001c223838e800f2c6404980650fb60fa4003811b002e00a41258363022202cc18a81f50a22148420b826f031612cc9e04521849a094440f83be8a23093400b802904a2181c0c5826f082e0efc2e983bc83eb046c00b80250496001c1f48065062a03bc014801f0126044405981f5039611bc2c341f582360fa4032824b049a09441de947508de07d218ad09906e2427a088c09307d2046c1268017003e094401280b52c6a04441f48251049a0194049811b002e007c05a96350a2242e4290824f049a11b418a8093054e0fa403287db10891486125811b03e914461f4824d04a2024c08d8017003e02d4b1a8065049651d40fad6f303ea0e2655080f715e107d6876837121cd024e03283e9000e046c125824d05560abc3ed801704a20094397873301260d2417b846d2c9e0efca73882f03ea55f407741f5849a092c84c909b213e429480290a103d22b7a049c24d002e09441258025073211941df83bd105e539c9fc843f01de426484d909f214a4014850837103d2507a032c3e902360934125838908ca11b403282ab055e1cbc1a4406587d207d41c4846508da046c20b824d00ca0f0c41495e32dd60d22032c0650236005c00f80b503aa0e6400383e9071211bc23684170d62094412581f1037a0e34267809304de427c84990a121320dbca0f426f802e009424480ee8127046cb79824d0496479c8e590e90a4244ba032c3e903ea0e24232846f08da046c126801f00521cc4059985702360e24232846d07d20e6423787332bc60d243ca87310166134cb79824d049601948f391cb23de47c4874884b0e3a44bc4c787bf285a141403391ea80cb046c1c4846508da0fa41cc846f0e66578c1a487950e62134cb7980930a0a0194a5a923880cb1bc438e898f0f225324a7c806521e1024e1cc83e907121194237846d02361cccaf183490ada1e5439880b309a65bcc04986f10e3a263c3c894f900ca33ca049c0170052092c1cc921924a2476487b922b0a22019449f88e7012609bc92f80f7103e2aac55847bf89a61e544c48065130a148c3df898110c5262612680170052092c8e591f123d224fc7f849858d62092c37894f90f22263c38c90cd14411cc6126824b05560abc3988348930301944eb4863849a092c8e791cb23b2439c8ed8065131114861b78520871307d41f480070236093400b824f04a200941cc83bf077a161c0778fa50856427c1259099002e20ac41490a52a06429c4259093071207c4a42484b86de508c0f390bc8b0f09441278211089a10aa288d21924a2476491584af227907d6905811b002e009400390a901de14447ed844d275e5ddc0fa4521951a03dc57445118422514a138c6550cb63e3207ec11d2089001e00380cf018a4efc53640cda1ce0b4c87c400787d2033408d8007158203f42378a872de603dc87640fd800e093406691e70496473c7e3811b04a20e641df83bd275e03f446c93ff0f222644a64921329ce09c48fd8441069109c626987950e6228c490c40fd807650ac1d986cf243220a490f4007849603348e7803b049a479c7e386b10d521aec128839905ee11b4b2780fd077e001c47393ff04ba50ac90d86cf1096487a003d4c904e209bc90986f1000e539c90c851120610dce0599728819b0334568436790e25c6a1b2d20705a64732066c0cd0792) (q (ReplayFast.packedGroup 6 0x1fdcb8e821c821f198c51940cda50a001e4f98065021e001c2c380cd30960cf423b8ac0867b046c0878007277e2b242c3833d08ea612c8c996f300ca2f5c226968321d6156c267433d819a001c226810f00ca5bac56040cd819a0fda179c3cb069a23d2066c065175a001cc258007277e0314226858700ca033421880072ebe2b42066c44f090a24a4497893126ea22ac4ae80cd176a2a842ad84b126b204ac33b864903be2e841138a38819b24a49b8847308ee29645de400794da043c127839505e611cc12882130856112c003811b002e0094077842d067a093432580cd16be1aec84d821f115a24ac2438485073a2cea35dc0cf15a1033608d8017004a093c1ca82f308e60944109842b089603bc19e810f00ca033456090c9213a033c541887515c10bce19e80cd07ee0bcc43a8bb485e729b41fb833d05e60fdc19e824f04960314067878b0d1310cc22a865513be121408f96c487ef043c5af4395867a043c066839507ee299c5bb855b15062b121fbc11b072a5bcc19e80cd07ee21d435d84cf14fe423c0678ae087ef0e5419e80cd07ee114c19e839500ca033408d83f70d12294c325824f0496280c9b080c50f172a1c2258a728d13046cb7980f722010fde52d8aff13ba2a221cac11b021e033435b86b1003e0094089878d11d23ecc08d8017004a0d240778a7687131fdc1c7839507ea061a1b2c43302ca611219ec0651759033612580cd02221d6419e838906ca2b421c4c32d01990cf608d8017004a092c066811101de5c0a092c0cf2e0504462258110819b046c19e80cd021e01940928007071203c44748bad16be2b445368b3b177a1144325887326c10e26092811b003e092c0128759022643e48738a31211d03363ca811b04965bcc1fb87590712439c87c80cd04ba5a6434443f782360cf4b798389211d0cf600b802501de0ce44f242f38a7a2a82092c24f0496112c3ad82f2821f043c19e834307ed043e032810f0b0e27ac233812515fe156c2358b0310de11049df811b2d162b22092c06513ae043c2c389eb0236119cb7986b70d6211ac3c593bf018a1104126824b1446287c07b88d3115604948f281270106122c42885532f2e425a511c6b70d62119c235878b15762ad43b5886f24d527ae08d8bd6821f043c4f5832907ed27ae233832313d5043e032811b17ae275c032811b0d6e1ac4574844f08d611943c58a2314be043c55d8ab514a6154c5344a5f93ae2ba4235846514461adc358878b02365bcc50f80f7119e43ec4568a5f2b524404570886f1f662b92570cfb315c1288e1268a891606296c57f8aeb0c9621bc2ad9321307a06641d583a314460fec8f34ae988824ebc08d89d72de61aec248848f2c520a8c7d04adf8ca62a0256bc43330892b26a9a86ba958b2bbc5318a98958326141114aab8c9219d2549c4310c922a324c2ca93130a2dda549c87510de2df2267c4cf15692a3622b887330112a0e0678fb31599019695b806493af084c4eb4a77849a482484e91e52c1a297a25fc55b097d29ce3b182f294d3192c25f49dd8ab6277a087c01f004a043c1268a89156a2774558855b21e647b417d924894c7287c07b93a4940710cc242892912564dd4456821f0c52192c5588afd2da2280a52fca5b14fe1dac5414a5995e22ed449b8bac949b5c3c1f583be947f22b44bc927c941b20645064a33902e12b2518c2d315a128962b98f5887b70f6cb5a4a21841a24a4495891b115a0b34c0f4a1992524dd49b889f8942722b42bf4a0d849a0944238847c940f19549e949f9ac065e7caab49f1a6e227be3298860874f211c15b876b074d26164398bf0927f033c10d47938bfa2d6a3aec7930eba28fa3c9c93f130a2c7a35ac45327dd0fde95c89f108d20fdc5098a8d08ca00a400f949f03922864234846515260f3412683f92576578c8d092d1075620a496943f793e2119c232846b08d2093400f824b004a1ad45978b53160627e44f783f70f26043c50680f7220a445c88c839f21ca0dbc0f890de93f327c4235846516a629340cc8029003e11a40e4917e8d6b284c4f884670d6a2b04a4f846508ce2bac5748a23033227e446797b693f311942338aeb079a0d3421a890506fa05540ad956714b51e4e05689ee8d6b1e4c45689f108ca2884a4f8065115a00a456e97710d6a2c9c53d97d5178d1ad64568847041e27c422789f90d6a1fe458f46b58c92281c51286b514bd28860148b0915ba527c5a097d52ee2298a3c9c9f1089e196c467823508ce11ac35b86b1049a1e4c5d54a1f8caa5b42509c7db13e2105c4284a07869a083c21a8847056e36d448d88cf11825f54a4f970d142527e64f8846508d611a45728ac5150e2b2456b8a592faa23049ba970d293e287a4f8c24f04a21104a30842a93df0934125961e93d7093c128843d1f8210aa4f2c76308965f6a4ebc46913ad27662fe92c293af11049d7498990e227123aeca2502ca284a19ec43d067a1d74bed498582b629ca432c24d003e00a412881cb2f0e073a256c6b70d6221a425688649303093412894d691370ff4056933290c759bcbdb44cf940e03dc57f43af900e0eba256c4750f19019603286231472019431186170c1a187c43184ad0bda226c3548017097a00a40c59771099e24fe0ae815f14bd133e00f86b1099e44d489b84d50ad244e244dc11b002e) (ReplayFast.packedGroup 6 0x49c22e6d14524ae0a74821803324be13ec03086f52442173481546f58066497c8a29257053a410c90686f50e330a648f046f583ca269a14ed25704b6478414e920d0066497c8a28291054647dc85992208d0f4f8c8fb429da41a00cc92f914509c613d491f924d0a82275c9329269054648844fe942284b70a6c90641a98d862a0a098c5432155022e2d086e48067483438c914504b61bd43de924d21fe0484019805b054a0a74149922123c247dc098836f0116225c0d493ff231a097c2868687247e1f062708a1c8f7b150c41c90ab244200e4153904302620a7437b91e08deb1bd438cc2a720851bd692b825b21fe4514041805b00660794152829d2442082c8f0836f0dee49345bd84f7011a1bd444b923f27fe140c12f8c050d9629fc09d46f7a1fe016c2a190ab22ee225c9ff83d784ba0f5a37ac05b011a2254a169457052647da12dc25b00f247dc16885da84b7096c2edd1e10a330a74906425ba28a096c8fb82cf8526483212dd20d054e410c12d923f0a0626ec8cc90bb0b6649a492686f7054a4884167949109ee29cc8c6425ba41a0a9c821803f0db23f84097924d0f8204cc2a185152156096c28c84e524ae1504932825d11b21e4493d82f70ae2044c33d80130b351466aea83d78a82499212dc1e303ca29ec910412fa41a0a9c821825b09c2046c09789e10dea42ac44b926927fe0c44a65825d24c90b4690682a7208600d436c801100ee01ec8c6923f0986495c28c899f297e12f48a2926d0b06075c0a38f2284b74834096925f054e410c152922104b6134c27084f7247e495c4dd9199133e17442d99269228a4f2c8c6425b825a497c90682a720860a949108131006a017c0488897112a4ffca16877724da096c8a290e30a06515c91f425b825a497c90682a524420a9c821803500be04c404888991f7a225c9ff836f04b6097c16586870d9626cc93282f70f7a0f5a167d20d054e410c01a805f0262024444a942d0b665144a03923e826307a40f19257133e4512096d20d026242ac028812f0a8e49943d282cf20860b4426984f524ae0a8ca5190b9025a2a6491042d180de483409780510de21b2438c8991131e4ffc3c88993247e141405a82a32442508c85b8a88859f04c4855920d025e151c93287a50d9203c47ef8fe3006a13e4b0090491322263c17b93ff0f220ecc12f82d1059e467cb12923f00f651b2098c0f11fbe3f8c098904300be13e40919109147904c637886c9241a01bc09885db247e137c543851b24ae02cc151922112fe42bc8c69145029201b2543c04b241a02d41519221150e495ca5190b929ba2a66936918d29264512543c6f112fe42bc54445db80964834098806f0de21b24afb850524d202d42ed82a324ca4884a8f8a8724ae13d48579621151345140f8918c950f14143058b8c950742ac53fc54724c929ee41c925694ef1ddc41a926c94e7174492b44af8d8e0a8c14d8291244247848fb9621095e442c8c68a0ba28a282c4c84a6980324512533c81306ba0f023a5c63d0c764fb43a5952a94bf19340b2859294b71fd44cc87570e9a214441d84190e42517c35f46d7889a215236ac6d70daa21322cdc4bd0a6e166c32345c58c8e171433d862694a7005400881ce8bb71b2c12e96990bb528fe51f857e949b10cc9f74a398796230a519d43f0fea2daa518c433125224ac9ba88ad26b2076c10e45518eb215ac2a8487f885e21fa3f7c3df0fdd288e3338b56927b119c49e44ab885e12aa50cc43b2a95280e272934e8e6f1b0c39b49f389d64b021dac41f076927ae1e68b9493cb1bac7d4493790de24da398c3eb0e6115f6332857c8b0f161c5d249dd802a2c2a1c2c3df2c8507ce0f9838480cf137c03347558eaa59ea4ebc50b2a19261622c939085af10d416b49478872251a4c0d73d2d6d220e02f927690ff11449cf47ef88da1fba3ecc657255d1f162179788875b10bc1d647bf87d63d923c5c44b2d2902163318085270e4a2235dc663251221a235bd3bf0fea1824358c885099f151c2d443f7888211ac1fb441586ba1f621fbd2ab10fd0e762268389ad1654d217dc5b10a8e089217cc46b0639093ec32867283a7112c3b19454804b2864ae8401f849a47e417b86b70d62007c012878d023249ac17d9100821f2bac544801f0052074c57d81a7231d03361ce810f000e093412883f7067a093c0668417085a112c223844d063a2b345878a670c960be440c8a4c85f32db454c820f003e00a41258b3503a61f1422d834d034e233c7db917b115a220c166821e819b043c1ce8007067a093c2678a990caa005c014825104964ac406693af089e11d42388aef166a0e245338b67041e093400b8029161e063421b87bf069a0594460935f1f6244bc9ba841505f208d2267ca99084618fc108841d256e0c74aa48a6725622c3c5b68b351c5a2d9a127c24f04a21104aaa846b10a210ac416970887ef0e74003929913090e76087800700ca4a645b8410f821e2ed219ec6b70d622c72087c0070d6e1ac443a887100ca2fac58e86b70d620934558810f0b0e0c7453d8bdb08660cf42238b27072a2d2c40c94130f1a26041f5970e872b1154b90966c867b0c745ed93af10a218fc3fb954910d22c9c5a588032879043e55882510496105c23892b116962f1c0668a7b086619340878bdb2cda38b44678b27115a)))) (q (q (ReplayFast.packedGroup 6 0x47dc041803300aa048c145801d00fa08244c68186800300ec26980330de200040188897112a4ffca1684b300ae144c27f85430a82495c91f90ab24ca25ac12e918d03e6478202bc00104ea4934018949d132a1bc401d84d30dea4332018c05f0076134c04180330062478401a89e10122075402b851324ae04d60ef918d029201542598543131a506a02bd24d025a2dea018c71900031bc401d84d300664884445920d23c2092c02b803121560b94ad9926d0d8a509cb10898f231a50b400c854309a6020c5bd9457000248fc0f4850124ad015e378803b09a600cc44a949d0f2226543029427231a49b40a495b326ca015a018c03100be134c7f495df0269022e040808a826b4934289925682474834045923f0dde00ec0d49269061e0a3c144922123c204d401a92570a2649343e090ff03f6046c091946d215507ee8a487a50e1649920d4c08b247e06a492b8135113106a6030803b0a26493426090c3035104d60f489a705124782045c24d0076134c019850109fe495c926808b24d21bac3cf920d0512478401a90cd132a527488a90ff051e48840f490c724ea463400c90aa8117022c1399220811700ec27f924d0a02495c12684d3006607a49068289061e47849eb86c9006a0e6493f926d0e1649943d295d50e3a42ac4c8899527fe527412f90c706c646340a4914e807700cc02a90e324da1b14045803b026a410c0fd91e1006a1ddc9ff8991053a547c93289e524d20b9ca3e923f010252e2173c4fb09ce13e492b923f0e8e493214ec1fb23c2022c01990e324da04d482180350eee4ffc4c888df135a0dc42c185a30d2613ec92b41fb8066438c04583c90e2a1b942d18840826b00ec098c291241900ee01990e324da022c36291f7026a168c37291e100765884445918d208607c4098403b806604d42d186e523c247dc04590e324da00ec82184e7006a48fc3bb894111b246343c88604807747dc01981350b46022c0fd8131231a181447393ff007504c602a84bd0d5205240388131005900ee019813503f6168c37291e1241a0154a8f92650116438c936825d007642ac05a85430b9904d604583c90e2a00cc871884080770a6c09a91e1215600ec3bb408ba442022c13ac71923c1022e910808b23ee09ce147920c82630154a40941a8117488414e803321c649b43628fdf1fc61bc490682a3208600d402f808b24ae464413a8991131e26549ff8791293a0ecc12f827301220db41ba8459056e077c4e0408ba41a0a8c821805f0de20a7401980551fc207f42d1951f24ca04c404585430a6e05340a490ab0b8a463412e95d5247e436446c429d80663f8490682a3208613ec27384f924ae48fc92681fd0b46022c0a685370b8904c6821805f0de200d401990e324da1b14926812d0f4a2dec4cb408b80aa168c50881870706150c1144033826248fc44f859b231a022c1739221241a00cc92f9145053a49b48a594930e6e410a14ec89f026248fc1739221053a00cc92f91452946168482186e509ce40ac46d91e0913f04c491f82e724420a74019925f228a134c28d8513208649348158883a93a265450b92708b37166c045c29d0066497c36486c523c2022c936459b826248fc1739221053a00cc92f914511064784a1188e1293a166c93694a32086139c815459b85ce4884019925f228a220c8f0942327fe2644098923f0b360a74906914b284e410c26f804b217204dc9264883826248fc1739221241a00cc92f914522960a6c821413185ce488414e920d0066497c8a285010262478414486e523ee168493694930d473e8c8c64131853a14042cd82e724424834019925f228a1b24a1193ff132204c4821804b294649b438b86a3231a524c39bc29123ed1a8e85c9821026e1c24926879f24d104c62cd82e7244200cc92f86a323ee04c444546a3853a172e28093e28b370b9c910829d241a00cc92f91450dde1bc4375923f23ee49a42808289221a26f4148830f23c246342d9904327ae508c02e81d7028e0e64b0c42e7a41a00cc92f884b241a1ef48a2871923c20b9c1eb904300be166c009801100a242ac2e5926d11ca23644708791293a09cc4f0911105ee046c08990fe8b9720dc14e459b8e324784019925f05ce0f5c821805f228a00fc14e8fdf1fc6166c85585cb24da1b842d084bd0a02144c91f924d21861f044418fe88b9700cc92f86c90b9645122cdc71923c200cc92f82e707ae410c36491450b3649b42e5d40511c9166e019925f228a00fc14e86e10b4212f42a18501249a48fc09687c121fd0f5e151920c85cf1c648f0920d02620a8c821413189a600cc92f826d053a483402f84e709f248fc92681310026004402895d721560f5c46c879104e60bdc44f82e682631504932859b05a604c22cdc54124ca00cc92f9145007e0a749068fe10766236446e8791133609cc17b859b0e6e49a22cdc7bb0e121e3426486a30b96166a38cc2992419173603a924d09be48fa14ed20d0b9a488438c803324be48342e692211096495c14e904309f64514364897f29d647da4bfd20d0b9a2266147922090971bc43dec28f23ed17362e6923f0066497c92b829d208613ec90691450f7a478444590af109647dc375839924d20c3c9eb47bd8066497c92b829d208613ec9069145051247dc37889b7293a2654a57871d24ca150492686f58f52) (q (ReplayFast.packedGroup 6 0xe0e190928a86ff06d4ad382010202041409a43758e8654d219ec43115190c3e96383ab238d0c3620f93b285eb042418c42e78c464312172d7150dad0b462ad959c859f0b3c1688c9d02ca343a168c15b02be365a167cd6d19c60574778405f86ee1f9c12f4007800e017a02dc00700b50a960038a5a853b001c519429b800e0fda145c0070d75021600380848033001c00c4289800e2e2213ac007173109ce0038b9c84bb001c7af40d5800e035206ec00701b9096e003837e84a3001c59140a9800e02a2126c007156505c60038170837f001c0df424b800e2c0211bc00712a907ee0038ae683ef001c3f741f3800e2b520f4c007155d06a600396f0831f001c5524187800e2a420a2c007150904de0038a74826b001c5384133800e29aa098c00714c904be0038722825b001c5304123800e2972087c00712e103360038a46805b001c0c74029800e1afa00fc0070059005e2178a8c800f048c00f920f019a001c00b802904a2092c0878447283a061cb09410f802e00a40c2810f139e1d72087c01f2261001e00f889b000d007e0038345000e0d0400f4065a7a64ddc9aa401f80ca04b4066812f003e198c003832b141a043a097c0cd000e5524256801f102e0cac087412d867a001a032cb5f02462ef4536843300ca115c0668007090a24a49b8832b14b1048eab4800681fb1fd4bcd4095856e5dd2048c42f0729022e23084be80cf4dc49ba865b00ce08ca040c0cf215901e6a22864680ef19842b3868280d74dd49b897b700cf546cb284061a20203f4856405f8882255202ec7c90e721f2a02dc10d021600b40df891e80af1cbc196803b8d9a0ac201ac14700c621e2018c063016e5022000c03124be0004918803509e6410c01d8057244200d42698001246200c492f84eb249a136491f807909e6410c03a84ef24ae48349f1813723ee53748a2942311b21e4485b86a280af00c492f8001246200d427983d7208500d6018925f00ae493444180310002022c01a80570a5a149c9269231208600dc92f911521fe01ec02d805f23ee1c4402e405b806200d4000808b00ae149c296904300b64884918925f1ff646342e88037249a445487f80911fd207540f190ab10ca29a202dc0310002022c9189043006e497c0918031000248340339231028a497a02bc08b2086015c91f806100ed015e90680012462022c8218037006a00c492f850724ae01ac37486f10dd6212c8fb926924420c3c04081e927ae4f6cad7960921fe016c7dc8057112d01ae00092310062497c3639507006a141c92b803124be0004918808b208600dc4e9926d241a04b487f813300f604bc04a90ab24ea07540f481df03ca48848c6914500d60e1c14791f729ca53e417b8399022604549f38013046e175cadf9484812b483404590430062497c1868095208e47da097c001246200c4af5925e825b00d428392570062497c00092310116410c01b89d324da1b1c0968feb0b06441c04590430062497c000923100b646548a291111f7242ac0ea81e903be013491082f5231904b6018925f000248c436393c280bb01749ed85d12319022e90680350062497c000923101160a6c8f0829123ee00c492f86f1000248c4021803124be1bd400092310062497c3638b848117493428f84af24ad00d60458001246200d482180370062497c091c0571321022e00092310062497c363947d0e3648fc03cc03124be1bc4343406b80be1ef2033c0311096497a01ac03124be019c91f86ef006a47dc0009231051a0a548f0922100d61a2c8578a0a80d7463403580778062497c00094712461019e3438035806a00ee12d91e0806b00c492f803b132200d202bd3d12c2d00d600092310d8e4642019c1f723e900c6019803124420a9490640318bb600c401a889700774f440009657246100d616791f7000248c401880372bbe495c000923114ee238449d965680630b3c8fb8001246200dc26d84f1247e495c286918d106a07741cf927f24d90006018925f000200ce82182a7241900c601991e10002410c01d8517249a00c491f8035131e50b403390ff025a04c48fb403580664784364803b09a600c4a3e923e806700ec0009043006600d493685a72b660e2c9b280b3031100d601d84d3006248fc37780012086146c92b8035231a1a3c4b540358002410c01a828d23ed00d60009043007600cc0a481f1006a49b4362807109a600c4036923e806b169c47140318002410c28e85050076497a000c03123c2000428c925e806300cc000925f133e495c018923f0a061de48fb9103231a077c01a82d127f500d601a80570dee493202bc0330002497c018923f0ef247dc906805f0a06438c9368035133e495c27b8091112e4ffc3bb82a5244100c601891f700020b3c92f40318066000492f899f24ae139401a86d900aa3f8426186fd231a00c492685430a2a150429b90ab097a49942cf86cb04ba0b4caea88d9195a435c0ea87910732046c08e927b21fe0bdc11b87ec806300d4019800124be267c92b84c30dfa46343e090ff00ee04ba000c00123ee022c91f803b09a6020c018924d00ae4784091828b00f201f491090ff16f64634033943b2c09015e00091f7011648fc37780350f8243fc03c8122806300ec26980330a26150c2a092572156499401891e12baa075409a40318a8600ec28984b30002) (ReplayFast.packedGroup 6 0x1dfc51445d3ac6e174c2ef933c83f707ec53746c990ea27da35fc0ad040107eeab481fa8a3308a420b838904722f240d986bf04950e260828388892b569c28c83898202007a113c179044e2fa41c443d9893a126424a4389aaea106406d94e10496007c20b861d2dce08e218fc47303d208e20fdc31f025207ecc2583d92afa1f6cc258497093a19441c0952f071219242c7895912f21b244f68b790ab619c2364d57d0fb60e04c25952f0712127424b86490b1e25644bc887514121b1433843898d922da21c0d84b2a6a125c1c09567277e05542a38fcb1f9e17345e6886f26d62f520fdc31f071207ea2e6c497093a126c32485cc87135fcc1c0956702aa1ba43288497093a0e24377c6490b222564a174389afe611344fd8bcd0ab60e22374c12907b107ee09481fb175d0e161f5827700cd07ee5b081fb070a194424b849d30961bbc5e64385aa5e0c7a0fdc31f2a5e19441c2849d0936102c206845108aa114c4a1864916862a9c0fd8af8870b1ba43288497093a0e144fd86ef8c922d6cabe89790fb65a5a1c2c651093a126424d855b137e19dc4bb898312c224cc79285bf090a06441d18405080610bc4a6864916862f541c28b208dd3194424e849b108e115c4fa952f17461924374431f863e28ea374c4a10806250a28cc1052b450c7e537831f0a311b3624b849d09363fdc7fa89428d9321d4c258bcc8d8b156c5db46c1825a089235fc63d070d17a60df962a863f0c7c28b407580ea5ffc2f4431f863e1b042c185b30252125c24c8fd71fa21afc7e546c18c92125c24e86cd12ae163c3ed957d14dd13f64398482863f0c7c27e8a6e8d7f1404313468b92c2200c79245bd810e490228fc49d09323c949e792968a2f04a45d744fd977e5e4c551431f8252127424d820f0b4619640cd831f12d2223446b8233081a253c3248a7d16e610fcb75953b07b3088c502412987b22efca5b812887b304a43608497093a211c36286570b7a083432686cd12ae0f6427e85f10d7e17442c8858f0322201c0aa81650fb601a454a95d9151d13f632b8847095e258c09486c10a362a7403481910d7e145c2f98b39281628d21ecc6c50cae211c36085bd0c9a083425788cf0d9a2304094851b08c659041ec8a352cda5f5459c954516290f662de84630d8a195c42386c10c9a083425788cf2c821b344ab894b0432147c0948497093a12642f884fd0d7e17442c880830322069c401815507b20fec10045bd8d82147c09485830a36125c5378441122a5594aca92268a3f147c360864d14de04a4220851b2ad25bac4fa868b176d147e2a994c7177e154c36288470d06198432786850bda04a43608497093a1264a98851f0d92465c21f815527f216444ab89610d9a16f4107880715291b2652a8a15041e1b2228fc84702521b0410686e90ba2147c23283e527f2200c0c893028dd3211c24b849d093608344a785d112b6201c2c8815d14550f6609486c1142a28ac0b283d9144d1b3624e849b108e195c4a646c98336147a2e8c49d09321742363c67b232e4f34108853b0b391b1695a8ba88d8304a456e8ba28d7f211c32b851e825304a45b0451f893a126428f468faaca531a2d5c135003e12ec2d5412982521a3c354c62306cd1a3e0948a3b0d1e4e8c2b4867f0d522a8a347c5690bda523428d868e892b069cb3684950b7d1a8e3e387eb030d1a3e5c385f9175104a609480770d1e183435146bb8ace1d6418186830c7a5484bef85488d471a3c3118ba90bda2a8c2d18a3a8d2701449c4468f82521a1e2b386848bb716e4b28412993ea146c5db868b0d0e1a4c42b8871170e28ec04485db0d1e2cf41e7812901e24e5c579878f0ed640fc90e82a324111a3e330851b093256bc237973d27ea49022edc8710bb62a8cb988af300ca2cf4351868f167e29bc9b28ad28d4724a49ba93712f6e59440c8880314f11a4e28d86870d262efc32f94ff2a92183459e81cd0bda2e1c3518a3b0d53168c5d446a394362ab404483cf034240848bf82a323011a4e3438bbf03a2198428d8497093211dc47494c3282e58dcb9e91990d061a042e989811de614dc4ea92d68d0f1a1c5db468f88662a8c22a8a2d08fe21c45df865f2a924adc59e83cb16351a2e2ac8b868d0f188ca7f8bbf10e2146c24b84990d0a4ad4920923309921504384870324cd18169dc89988bb7196c5514397a916178c40d83968baf114c22a8a8a8ba312bc8a645cda12a16422e2d52f1745170e02580750169169e95b8b248b47196418f84953021167e21983d12a024f622cdc81f152912de25b95b48b33125c24e85958c9a05748de975c8a3f12bc4b185be8a3b1984341451b8ac2520a28cd5851745145e24e8499100e170a28ac20f093a126c31c88d70465144e05893c88a1b5edc119845516fd047e107849d093618e446b88cb046a047c10f4507815e081a12ec47104b90c7e24e8499033616fa183c27707d211b45ba8307063d140e2ca862b0b31130e75e80f71c3113060f48240862b115c42382b708620c5218bc46d04ee0c5c012842507925b8a25fc87513bd0bee3fa82fb0dad0c9e19381872d5512be24d849d124512b6236956c87ef10bc0ad83d7a526086a1d9c7f5307616a42a4857707571d44014439f8e5a158c2964395906e20cc428841723350e2e71f88731c690e1e06a86c10185))) (q (ReplayFast.packedGroup 6 0x4bc28b864b093a126c0538847041a194c4a185ed10861c9400345cd8b9a28ea378cadd0b45173624e849b0a2e04bc05386530c96211c10689430b46173456e85188b9b04bc28b864b041a029c24e849b0ba2232c9ec88470ca6250c2fe86010de22e8c3fe8b1a8b47145c053812f093a126cadb892b16c210ccbbc40a78b461bd409785170c96110456e85cd118a232c4ad85d117aa4adc4288b310fb6029a2e8c12f0a2e192c106849d0936211c32986388b9b168c56e86f50a2e17345ea886f2fe62f322e6c6f5025e5f542e692b71661173609797d50a2e21bc44197f30b471bd42d1812f0a2e192c1068b7f108e194c3a3873716de273c5b481830b9a17444038b368b9b04bc28b864b09361274106894d12ae230424b85cd2faa163c0aa815d16221f6c517844727c11cde09785170c96126c24e820d129a23043f78b690e6e1734bea815d1622222c51747ef825e145c325941d0a222c440aa96e48e6f145c0978b690e6e5f544458b108deb168c37a87ee90134adc43247ef8b46145c5b0846b0fde2b74aaf85188fdf2d8438dcadd17461c6c425477f952e0f0a3bdd3db010e01eca8e474f8bda210a345c8192a9218ec1ae94130baf1dfc3bd8131045e00a21aec35d2be5168e28b887310ea168c228845308aa1a2c2eb8b4f2e2e2ada2ebc45108a611542eb8a9510ba2bb22ebd717103258b42eb468b97e62af45828b550d16273c404468b97e61fbc7d38599021a293c3df8bcf0e5a4fea2d1c51710ea21cc097864b0b461a2c3f7874f17e6293c4458b310e365f542fd88c51736256c424488b8c2a5accb1987f707ea04c440d883e8e9f1a2c28b887310ea1fbc5db8817025e145c32592b716361c6cbea85ed0bf623145c3895b0e5a38ac053468b8d16145c43a874f17c22f342f7871b11074adc595474f8d16145c43988750b4620243a788830807100c28b4883a56e220c38d9499158d220ea4c8ad890cb2f0c38d8b248e9f1d3c425d2b716351d3e09785170c961d3c5e18a452faa1c6c46285fb12b62e44424c0a70fb65b6a3a7c12f0866145c42485ed0a3217d42f78b8b0e5a2d8c5a183cb2a021cb428b812f2b5227ec2b280af2dd61eac18187592fc2106c3f587c30e121d3c014484997461c6e28b812f2faa0594462895b0e35202628b812f093a2f545f285ef0eb24adc42687db1eb22cc2345c51710ea21cc345851710ea0a745db45a38b321fbc40485a30d17273c5f945a38a2e04bc24e8499053a50745f08b2b0bee168c2bf8ab711821a2cb1b48098b322e8a3f7c7ef063a105c9588ba28fdf2f545f987e79332182415287570e9a1f1e40d88110051166628b812f0bfa16623e0c2c3037d1ef610e873b82aa14420d4c86b2c3a105c0d486470e76214a3c8c77b0e81165e066979a814f04bc24b849d02ca165a04ec0a72c4e027400f47798aca5cd209bc665026e0902097c129025e2eba3bbc80307a519b63fa92b71ffd04be0978a6e8a3319b42fe85188cdb29042fb8bc2825f19b4097475d954e17ec54e474790e621bc5bc473796d217f4517472394521c24391466da77e54d42a38497246619b4ab292268e47113411b470b892e127432485968b8b11342e295950e16089238ec1bb277e1bbe06d80e9003d1b1625985653076152a25bc1c5026e04b425b46358c6a17f42fb8bd505f22f0a31aca4f14820be428cc5ef148910465f285ef17a9100e5d485ef17450e06ab180e317d205ac28c430193fe17bc4fd41fb955a17bc553418396de17bc5b4417982f208ec0ba816b071105e631a95a4825f07ec5d481790602145c537812f0dee060c50d838115ba2a9a1c0c653108e125c24e86492e0a55f454787db02be163c2e686ef12be100c208886f121a0df455b83c92a7d060e56e97f3041e194c423818310de29245e697050b9a057c5954183908e1ba43248ba2825f05e418085170ca629bc226838102aa2d8443981830dde4a145d189f50d8a155c0978b86830721cc38e81830cee260c4998b1b08ae454451d471d90e619dc0aa897912b22e8c38dc497093a19242c845c580aa438ca8f86d68703559c537417994de05e42e283010a2e21bc1c0984b16f10e062e283010a2e194c1c08a6e8b8b29bc18085170ca61714bc086ee8b8b171453741798602145c537956710e6194c0aa817917461bbe24b849d0ddd1c66099861510365d22388c7db2af91c2e2a386d68def19944d08469277e559c00c823c8ba7174ca6146f197465e6c5c3430194de07ec18046e9893a126c107865512850e862ba87f5110a18244244301889a04a424b849d2a6a55f495887db06022fb45f28bd50c921d642c78bf312b225e41d08b7f2a76283c2ad86f10dd22af2378d653290256ec12843a182522fb43649569141d0c06abe87db089a4ac40948497093a5e4c37883a117ba2f0c55686490b1e3eccb75895f15b62f844998300874355f4a9a844d0742151c9df46f1889a4ac409486fd0e161bc43248bdd05f22dca378c6f52afa1f6c24e8497089a4ac437e858f12b225e4bc9812917ba1bdc378470b8e16612c5f0470b889a0be4b758b788dfb2f0c17c8b688def156c37a8b6f2a7627fa37ac2f916c11bc655686e98caa19c21d0c7eb0db61a7424b80090d2a126440b8a2905122a5c98f931b257e2024b0a89b5260e23bc1d094f88bbf) (q (ReplayFast.packedGroup 6 0x3852222c4451c29163e397883c8a7b4d8473a451f88ae115471443b188aa0ec228cc78f113a4822118c5591ed900d611884bc800b001401a4031800a00c228bc0051101003e002800e8a2b0014444450d800a21e2283c00512d914060028986895f001434f449d800a4e0a24dc005110d12660028772892f158430f94f088d70224bb9444581ee3ae20e1d3a52c0505fe2298ecc82e305fc222835507be548c0e189dd02e207a4bd34405a6c63ae2201c45726c10ffe9e693b128d2036c0df831e87df19d43298f8887b33a1c71c83611d090f4e1e79692876311446fb433b8d1214f2180d3712ca2200c9ba97b703220f0c141928f06b61bba17cc19916590bae8cb93cd0422197c45394c729fe14ec36395510c8d0a2e17593d2846300542c041fb88ae4da4a9341f98cc211a422083b103f21a020fad56702d64efcadd831f01b6092a0d4c45322f9060e38394cd2c6504f62318847041e4dd49b883a9123504be15e832127bd04a60b9952a82431084947411f896a56aa053c0dd097653ea006c70d0ef500162cd8bbf02422e8c006859914760014be580a6801b00345b040a7824200340538517025204f4401812f023e2da40c18b6e825f029c28b8b4303062d1a08fc12f086604f44018121023e029c28b97d30796169c0c192b71641060e2f7851e827b58dc0024129ae2e0012090c25b0009047e08f8a3b125622b4097851702524d6c0aa812112622574053864b24fa4f6428885a68253048408f893112ba00340538517025e0864517927d16de07d42ba86090cd9048608f893112ba0014c2e800d014e145c097851910fa2f0c5b785991489047e498895d125622b400280a7025e145c08f985d0242100c43e4121800a61740978bc32faa169a08fc92b115a18742e54005800a2a8a006c71b000a047c006851705f22b740fd411f801a11ac333823d014e12642de83d2801b166c00680052c622af2006c0a7025e145c325820d093a126c0068183023e168414d864f1285047e0c1800d023e060c00680a7025e145c325820d0252127424c849b12861b348008ff90a020be4313411f800a2a8c28b8651014e12642e98ba8801b2b740064009815a04f2002c11f000a002409785170c96029c3748405011b19543398979115a1ef2004c11f000a15d42f680090cc60484ae5808d10a21fc41188fc5104606a2118c27505121782046c663011904863318575109a214c3ff808d882e107414595c310d50026097859b000a50745988437023e029c28b8add0a222dfc0aa84553089001628b80a7025e192c0028fe70dd1001605384992482029c24b92330a2e1954053812f0c9608342c784af12f219d42a9849b093a18e446b85ed023e0c042828009000a0ffc21984370a2a08d45b0819101e24114090800d0a0e08240a083ef06763912006c59b0c6a145a002c5170caa04bc325820d0b1e126c24e863912660f6409785170c96195424d849d041a163c31c88cb043e031410e83010a0a134c05384af12f219d42a988d7023e16cc00285170caa029c097864b041a163c25789790cea047cb438506800b046c00240098602141426985170caa029c097864b041a163c25789790cea154c24d849d0c72232c49988d7023e16cc21c958d303e087406283d90a0e001609d85170caa029c0068009000a03c411a8231208a116c0ed88b90119141e0c182f913d90c0609785170c96195424d849d041a163c31c8933023e3ecc180843907b216cc2cd85170a0e17ec37e8bd48a0f166c5cd82f916b10f66053972c8603145c56c85fb159d060e2cd8bbe823f029c7f385cd0a1a0f6428b85070a3217b432a80a7025e192c106849d093618e425788d7126625e433a818308aa4d64241811f03220f241808411815a081a0c1c51707b2141c20881830a3117361ec85170a0e104428c85cd025d14361ec85170a0e104428c812f0a1a17362198183acd2060a286c1550a2e1954053812f0c96083424e849b043a23047f3894c8823166c20885168a0f0f642f685170caa166c053812f0c96083424e849b15ba163c31c84af11ae24cc46589790cea172c5bf8be50a1a10cc22a981109064d6c2fa8191023e293c1e481551736141c50745cb8fea04bc28b864b2562266420b842d043a05542d885ad0dba18ec2d1c86910d61ce40c7458f814e3f9a1ecc5170caa029c097864b0dd219cc4bc88ad0b1e0f642d3857f2002187452243d98b1e160c09785170c96029c37486550ce625dc4b0859b0d3a127434a868d09320f64792880b136226ac3ef8fdc8b1f04bc28b864b014e1ba420286550ce625e4456821d081a0b7c0c8895912ee25842cd869d093a1a5424c880926920f647928803101626c445989ab0b1e5f545208b4307d61b347fc90010b960f0a2c7c12f0a2e192c34e8497001a001424e868d02d21f842c745078c36141a2d0c0a7092e24547fb85a12001166e053849d0936145c09795b71386194c2e888cb0c96166c0aa821d07fe217c40196e50de2168c2e683fb108e08344a185ed129a255c41f87db0fee1c2c590459b8de2168c2e683fb0a2e194c053812f0c96127424d95b7108e08344a185ed119e58c42cd88630eb9166e2d185cd2c621bd4378849d0936145c09795b71386192c0538847041a194c4a188032ca2217c0fd845d0b351bd62d185cd07f6) (ReplayFast.packedGroup 6 0x24f41fc97692aaa0e741118bf50b4d0e76ab381550a320e742448a630a29062e00e80110315153e742886f1d0d14662ad8e271a4e3c2c79d8519005d14f669485fd1f25146669385fd1f211456765886f1d991226c0a8e271bae38a44378a80876302f401a417191d63e1201ac171076200d21ecc27707ce588a1d8c9cf0ada1aea01ac0351f0d0a3e4cc96a304831d440a2423187a2056c3a440359e9e05c4118803504823ecc28c8c7d256e12246cf8e7507623df430b83d918fa39d41d88f7d2562106c20b851f1f1212149b08e15125218a49f993710c664a54149828f2fad0ec628f864d07b24d82120c03504623d3c63e81711f66197c95b830303a212241d88d9f0a2a11fc12092b11332105c2d145159df60f2c7944241925622b473a964b1ef900d663e81711e9e08c401a85150cc2084c95b830305ce185c3fa92b113323ecc2448685082e1d0c3a88d9f1cea154c3028541019e15e42d88155030a086c46388ad115623dc4958127209e03c4204824108fe294c1e4851b828a20fa28ad2b705ce3ecc2448f7d1b3e193473a83d9019e4d8422b8f0d172634a201ac23102e258dca0b87070f1619841098303092e096c25f880f031e533429995c3006a1604a68854e84633d3c63e81710a2a08c228ccc7d113a1e3c08a844506924472118cf8910e2146c118839c8a2b1a3c0b844afa6ea10bc1e8967287b321c47c44283850642c21d1c4730b0d05c60b88f84864f1d6c42796610fd60c9a117c32d04f651620b8c17118fa0e8c7d996eb309610b422383d9095e3d3c439822e895f38542228f4f08aa195411a8873119e4dd473a88ad125256a423f8db31ae60f2c3458d8087b33d3c43983d8845f3e243c187412c5a2054407817f026208ba1f7c15505e50e8e0b883a307de0cb490743ef8b3631f21d1c3a31f663d3c63e83ef08ae367c325853c87df05c41eccf890f5658dca0b87cf0bad0e8ec25817082234ea408886e3057a084c23996ff2c8a1f4c0c38755005105fe0c7983082e305c47c24167885e115c242892926e259449ba97b7125624140b387dd04ae21fa0b8cc7d07b20e8c0b8817f1ec236c4475864b08662a347ce417f87b20e8c0b88c7d0ab63d3c0bf855b0746112c3b188852c660fbc2448a8d0c9619246d34489886610bc6b943ef9b663c3432583a9115a25e41f743a99b665f547c943a389123d844378f6282e305c47c341778ab60e720b8cc7d02e20f6434a8f4f0ab60ea4a9783a302ee19247be43a39d0e3e4c21885bc82ef195422a844d067a2a34c1e8675085e25dc4c18e4926ea24cc0bb87f70466121c9f083a31ca90ea663e817107b2146434a8f4f0ab654bc7c481f51b8a2a4c70e4167a6e2555c379880503460ea425781670a290ea621a93712aae1bcc9ba88052c920ea40d183790937095412b849a8d2b04bc28c45d3900a068c24d451987b24d941a4851887b30f6431a8f4e87b30f6434a8c7d1e9e367c19d8e15097f505cb1b83030d391016b3094170d3a58da1eccf4f18fa1a547d98d9f1cea192c2024301889a55f418182370fd607cc40a98308387523c00741719f0a31f47d98f4f097e05c4180855b03850c062448e851f3a36c422b82fb8c964d820e1c48902ff05fc7c486532b3a367a0bfcd511d0e10cc32597ea82e331f44758c7d1f663d3c25f8171277e031428f848902fe349c7428f9d1c4e5e3c494892f12624dd4455895d2f6e3d1c095417f9a2e4efc062851f091231f40bf978f125224bc49893751156257409586c903be4d6470a417fa77e031428f9815089a122463e8dc51d0e0f640e1806501e239540bf8e7d110a60943a18751134605143b2830682ff11b42fe8793137e25dc1e4830082e331f44758fb31e9e12fc226848902e2349c7428f9d0ca6115c19e978f0c9224a44988f9126e225748a987f5110a609443086770ea217b430082fb1ef205cc25985a9113a18ec2bb847303d2090401497a7037e1c94b1597850a5105c668b8c7d1f663d3c25f844d091239d4218817f08e605c48a987f5110a60943a187510ba61a7c314845713465e3c3b28929125e24c49b8888f12ba513c3d886c910061c542f6860105f63db40b984b303d216a4bd3863b0aee04b4120802900fa01fc389469f889a22143a1915308e64d7478683d1090e26fc49785ed0c02223c17d8f7b0f6205cc259871503d216a4bd3863b025a090403f80710a51174e244935d0ba505c67be8649151a174c3fb8f930bfa26fc1e883cf1e1a05c479e417f98fa39d4226848902fe5e3c4978931111e257436485fd113a3df45e287ae87b33a1c1ec8e390c922b7c5e28e7c897f3d3c63e86950d3e4adc47586c71a4e328425f8cb88d8f23ac31a8d9f0c96277cb958de68d3f530c23b86672e2e3bcca0b963706065a4434ec80f03e51a567d9844d18fa559411b88eb240220549968348825315e4094468daf4e06fa344c15f03d919b63ea81510b0118d643a8f868ba70fbc4c18933090e0f4477d45d18ec21d4c014448990ea21cc7ce40e7a90a44ca06cc473057a11240738489063e07a412580d926f912260b584888b9b5b5c09545cb886e087a2dec649096110f621e8a428b4f111444e90fa8a0f06d440c8a7882ff115c0bf40e78892039a198c331293d126e24d85068b4310fc9de459b822a111488045998caa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fee3fd966c94cb115cb654965aeda6142480c96512012986403943c8d73114c1e5834d12e61ae218ac3cb069a0c5252ec3252759296e95a81f894b30cac9454a5587963262527c3e907692926992934509e241d21adc2bd08da0d6a523ca3d19ad2916be7935320b5290e64d8d0302ca3382520c52d0e06149251ec76b1a39171e3b58cd685d7229c32f8211279a0bac34094c70a76171a03ec07d055d28ee49486b894630fe4aaa462b879a28c49ec405f8d9e017a2e0c5f70ca6117440385c10c5658f22e0d2a90342170251bc59f1dbd1f5e1e8842f08fd1ae6218845308fd10161e886b885830f3c5714183880a11dca0b96372986060cb0887d7058128d6611886f184128ce6d9886f1b6128c60ad978a945f06840cd8dee9457201c7874637856e18da3b6c72f068a0fa43e487cb00ba1d5c0a2883d0fd62a5c3b6458f8fee58cc1ef87570e9a05142c742a5933218641524a2782ba3c1a3fdc8d513921fea3fec7fd2d5128864b68f2c8d7b114c35e4a1d90ba26ba50dc1a1033630aa132c26503e5285e34f848693570b0c4d54a158c0a3cba507c3d112d928364a586bc9417396c47a8ea08f8310c42178e4e865b372c47a8ddc84d30d5423782132dfe0afc22182c104d1015e1f4832d04ee015c02d928b0f825fc2131c26300b60e0a2cec59d2485255e0af89568b83201c2e04a0995ba3c12191c32328410ec6195827707622dd2134c3df0fee09a4bdd8145037e42fa502d2a91af927f6add89fc93ff4aa478b49fda8de559a4fdc463269127de4cc82a5854a1d5c3a6814493eb19447c449ed88be4d224f4c5fd12d927962aa867687a711541e946f98866192c32a845503c219cc12786f905bd064e0c980d10061127e24f867693c321cc7c749dd93ba21d44378d0a93bb34bc4398d0893af33444378cd293a70cb4b554689879a1a224e0c431085e30e24dfc1c70d4d26ee3298f54936f15ecaf949b5986e21bc61a49b390e621d464749b1988621bc62043b584ee55bc1df819129ee0ed24d6c4572f1d26ae236944c934f0fa4195827701625fea449c87310ea3e3a0f0c433134e224cae888c103c23f924d3d35b0866224c0f395d093472cfc6a4499f886234c24cdcd4510de351a4cbc6550bfa6162464c20d119256324cac44127f1264e07b8e0a8ff3118442387f8931f194c70d498d997e18047084987889202d237cc1d90df123364668c828eab21cc3aa44fd88ae13f24b6c875137d07ee43881fa87ef0f441fb48938c9628c2424c65112d91d1e3a39432902710dc44943d988da0f6238ec5ef252d06c60d8871c901321bc40443af88ba0eba2d7c8730b5d141622a884880eb141403a435d90260d722e1c5050b850e0e15e838287b711b41ed498588625fba4bfc477130925c621c8a2092db192486e496b88aa4f924b4c653146d258e1f4972e92af17dcc1b43af83420eba4aac43923a1253e32586709297114c22b84551bb9250e22984551bb525062fe8d9c9277192c219824e916b0f349cd400f916a003a491c6551c0123d6229978e91df3c0477c86530f26259cbae48eb8c223972473c15d1dcd2396218943091c73204625876b190523863b58f52809f09ac029804f04491126022844891bf0ab4158804901690be62fe82f891bb1daca6748bd917a045c4ac897b2a5a19c246dd07b238a075c8b748d982be3252177c54305dd235e6cd85fb1b59233670d80f71d7d09460ee900e81835dbc2348665042608f412880c10b9122e69eb94670bcd22ce1fc8b28913f335c07b8cb4913719544668a1e8d771aec41d48998f8e210a44bcc6f10e6320a449c34d02b65d92445c4fb09de4172444cda51f06383479748878bbe1e4401448838c966182432c45510c922063ed88f490ff17f40af867106f224344c1487990ea3202435cf5310d321bc7aa4865ad1e287a2f2c5e524c1216e42d8f4c90c7155c7a1485b8bfa3402427c55b1ea517862f08e009097148c025852a9093115c2288dfc9047115c2298ebe901711442298e969013156c56f47efadca1f860aa979c8fbb07cc04247d588a209ba3e9c65319051f3e7018de12faa34e23dec64b0c92362a3c5c64b0ef719246ce47739b121d86bea8ee48bcb136492045e181ee3a920ddc5e50bc206eca5c40cd8c123cfc304881b01991d767ae8eed2faa364a3aac6532b1d1d2639787be872f06dc33283968e8f50542ad8f708e831d6c4cc473783121c348a3472998325f5462b47238e461ca426c97408e5348e427990348e47489491584e720651c6e65e85fd1c411c36b0d8c1d1812056c62d470b8caa544237ec0f71d6d1bd65e793e30e611bc622b91508bd715ec2f546e9ab1227ccc2393188d9b115c23098228d8f1a7c67e83cb19dd1aee39287290051130623984c08d3f0f3c1e88ee0819b15d406687c70d2b12e42d44633898a00a2131c2bd0642098a224c0470449098e22482628c0b10bc4f4435b86b65bfa2ebc5fd1e9916f62fe8f828b4f0f442fe824e8b471994239937d047a07040f4459b905a55f22c3c4c70a49146640b87232e85145649b8d1a891319544498a1e8763200c42d8318873b0e7401a93cd272a556c174c2e905030fecab3816b279a001c14086ee873b00d4bf982112ace00d4b828add2ee20534aad93cd0a7e191c327874308824fe406283b118fa) (ReplayFast.packedGroup 6 0x2b409d40858c1615d416b8663010a1f7441087f103750b162b2861b0749064e0c994630682064e0c98f50849319941d041f388a210c423f8249125506f6b1b9417101e5844238972683273e2c73b95691aa606f40c981f3059a0b1495b837c85eb598c0aa82f486fb1df41be8a8f12563cac1e782491df90df66db8d831aea21c44f584a31b5d0bd61eb81ed018a17b43624249841a0922166c1f3037a55a46a982c5256e5a7439d892912560bd41068efd07a2056c2cf82cd0c520d3454a42f59b6e358c6c18871074d0b160c984770cce07cc0de81d530ba58dc181818f0a6626020f9c19303e61f8c138c109065609dc52c8b7505ea0b149dd41f3832655a40de81f308de084c6a98ebb08a62a3c494892b11f622b4479874f01e23e9c1be82712eba111c1aa96330e863dfc40083df2efd09c60de81f32ad23bf475d84531aa60df42cf8629152107ceb8b8193837a12bc0c996a502fe2a3c494937503e6385a124c15b069a0b320f9c271150d064e25781bd2ad2354c0bf81932c661d443af81f283272e5cb588a8f125224ac9ba8e1703260f4477e419382360bdc6d08193103e22b4bae846d03aa09244388f111f2e056c16685750c121fd41a58fff2f360f1c9f194d88493046c17b8efd04e2056c1fb82cd046a08cc0688249069e00c20c9d64115323e6c7848bd9046a08cc438819307ed12be0de95690efe12bc95b969d2d623bf45338d431bb237e42cf862d0d71299eb4e87d712524dd46d0859f0c522a1a3bfc77f1c2d12be95b81bd1dfa0f4441281bd2ad23bf40ea84af02b62064a0983e9249626643fa84d0895f12bc6a14695815e159409d44d1a99620f2169c7432cf906f60de82d31c2e04242398d19047206cc1edc1ad01ba1e12169c2d3037a55a46a98e1707b6134495b8d530e7624a447d869504763aec078874f812a3e3234acd530e7624a41be820d0e9e1a547cd8ec9074e3ce23a7c8711e823c4453383cb0e9d1a5639d892926e21a5453b8e8b07965c4c7a04a778e9e299c2568f2a94cf3b4435c8f408e9f0ff47e4473b8efa5e3c23f887114f91a5678897131d250df66db837d0cae36ba268ccd91a5a33e443883a7125223d21edcd5307b64e2c3278a911d750f6e69686951976195cb8542d382fe4adc0de956905a60f6cbe58d4309a25a7410681bd2ad2354c6f48df9069a0f2c23f892b115a0b34bea81550a22387a268c82505a50f6ec2e8cba85a74adc0de95691b420b4c1ed969d060611c426882130cce58dca0b94c3101e063c0d6972689a338946f48a771bf111c618192b10c3a1fd44cc8419082e13443a8818f0052219c37f883a87b70b4cab481bd1b4211c4b668dd91c4a37a422982b71032504c1f5828f0eca387cbea8573118223ec17f826d077e106442888530fb6532c3a78f5885a755a46a981bd1b4233646758cbb08a65c5c67c83cb08fe24ac45697d504b6347a0f9c14507b506f695b81f304e22a5c5338455041e55a46a981bd10e25e3c494892b26ea4dc445682350466218442f80f103221d944018da11dfa3464169860b0bce165c795834d07961cec1664597a70e42c4142859727c506f654b8a6703e61154ab48d531b6e34b47888a7b1e8206f40788235119e22b4bea8aa094f71154107834d079611fc49588ad14f60b320dec1bd06b92a5e0f98a99256e2a5a54cc65b2db12a5e54b8a6703e6115477e8d19153a03c411a88cf26ea22b449497d52f1e21c454c8aa1851e3e5a54ecefd08aa3e34438978f1f0a24a4048937107623caa54ccf9b1e2202447a04a97aad2368254acf4103f63a72533c1f30eff2a5475d428f87d60c0c147469599b207ec696437d9b6e07ec6b141bbaf3606ea16bc7ff0d290b4e77e97d51efd07ce3bf84552ad2354c0f98da1256e3bf418e8d2b082e11fc958892b24e63dfa166c905115a087410d837906fa18b416982cd05ad26a6aa3947a8eff55a46a981f3256e34ac22a847f135224a20f9d2b708aa55a43bf83c903e6064440c95491a323bf4b51864f1efe08cc46788ad2faa36820f9c3c908e220640f9477f88e21154ab48d5308fe24a49ba88192a92346432783eb046606440f9d3030efd05fe23a830302fe08dc20c878703e64e1c01447878fd613420bfc6ab0f0e05fa4d4d3752fe91f7e4d487de8eff11c440c885114ce504c3bf8852952b09c42188a9183f63e32547d78f0fae21c495b8f10951717cc2664a8987a24e843eb44af88aa35d42578dae950f4f4c7954a85900606443b297fc895f12bcb20404f889a54f40274397872e08ea016c791005a58b2484c2b7121223dc1ba82da86ff02b41f3837e95070d14952435d86560d7253fc175044912b622b938487b306dc30a820885571dac9804121884a0482132c3eb10321004056832b16ea09dcb1382ab07b212b40818265003d0a262f3828910a5060e225821303051e16056832b027105ee04b957882db05b40bd801e86bb0f9cbf8430baa922064a0983eb0c761e1c3c2835d00521fcc185884c94fb5fb47884a7bafaa05542888f9694ef10cc04883cb23be387a53ac2470492246a539c1a719e9249e32b8d1684cf099c00f48f9924e23e24bfd431125223ec487897e94e321c46804a6f9a3a29b667a88071a2d07e633092a2818307e4060868094d70bac68e4a6988da09dc1f481452c45)) (q (ReplayFast.packedGroup 6 0x2f9a0b8c1712c62029a0b8c1710536242c053d2b7014e3b9214dd2b718b205c4333895505364adc05381712f26199caa48477063a390c6b58349019e23a4a61909d14a651da4aaca1d02e12406acf8e4491df1dac77f486da8de062cb9d41719f6605c23f8cf0106c23bfa0b8c86d256e05c477f886f1e011c062ad8efe82e3029c95b8ee510da02f456e818908823be4672830310a6001c3a888510fb61c0439285fd07f221544778c590cd61fc4328817091df17f433b897712f24dc445688ef149605744248e488e0317f433587470ae219dc8b7897702ba4dc447742b18e020ac2477c1831af12296bb798508bd317a4b9b910e891b11a4246489990de35e2445c2ad00762d32436c0a7256e3b941fc92b7014e54fc77248558c222262006c00d008221b2410c9790e39203e6378f531cbe156c4c548018aaa3d0a3fbd85f0f251fc6a00959f06b11f76652959f19a11f266ce959f1ce51e4607881368ec717bc7a644af926e4aa478f42f5b08631ea0f3c5ef2b3d060e49b8da2822702242ab812a817f17dc2f78d22814f4adc74892b705ea02fc0538762817f02fc95b81e705ea5b344ba8a832986064447480f12f96114c43a94172c6e3c2c3b287071006060ca668e4d133251ec0898f04814f4adc05f81e705ea5f2ca6188e90202092c0d684770cce5cf432584531df6194456b874f300e05542f685ef0aa6029c77c43f590ea60fa17ac0bf03ce0e0495b8d6f05ea4adc160c4331e02194c16042f58eb212bc05f42c19e0207ec77f41e783ce11dc22992b72f260bd443a8bdf085a0fdc6bb8ced0c960c7412d97171e163c1451b85f705810bd60f39793256e35bc95b81e730ba114c12d83f519ce33a417a85ef0e9d0fd612d83f51df1079e0f392b7017e55a46b741e7a56e02fc0f3887510e6182c78941e7a56e02fc3c88f010fea4ea44e781e68f2323bc672477f8ca636923abc5fb13c91b7e30089e487eb114c0ae8ad685eb194468b41e78ca610cc0fd84531cf2346c47a83f515ae1d3c496815d0c02076c0f381171f020bd43c044cb940a367a223c56b09950fd6325865329e656844f781e730350e86b76951c8723156c75e43598ab6368a17dc4311a9d0b262dd9240822724049cc40bf9f6602fc3ab8113189621d423d82c9187223d4494893126e2257449b8c6130ba00d438e825b18b50b2643a83f5088e4e541648c1111ea24a49b8893717be308a164c7f7088e114c43a843315ae12140aa892912560e4c1c8937111e6094c1ac89370592505cb1b9633102a1ce436f80288593310c15b83a12cf9044e3ab80bf02263a442ad8875272a0bec6af864b08662a3416442fb888e2f7a164c64b1c7e208c9b0411388a60b2408982fb0ec63c0217dc87508f6192c17d93610ca2393cc2e80348593111c3bf8bdf272a0b246d2477f88a621d423d864b05f64d840458651006a617473d47578eae1dfc95b8c448eff1d5c05f8c59272a1dfcb808c208eff1fdc22383f508a65c0462082b717be10cc10689b3191e5e3c56b884712520554b2e891a8eaf1d5c13444038c9621cc2014763af2635ba3abd2b70eae21cc77f83f71e011d5e3ab8eff309635ba3abc64b26c6391239dc2b712a90e3e6ab92a91a950bee43a864b08661282164c8090e8658ca146c43103f502fe05f8fb310ea1e5423d968084d34adc74841138ab621d4329808b150207ec3248743085a10c44428e46817f02fc68d811310e65c0450e8cee8227044cb808bfe82275c0466a84531f66612c66082fb192d02fe109811308de02fc1468c5f18a25c5c1ef8355088e1fdc13489b310aa31043a1843111ea57ecbbf428dae2e0a34439970118c10a36b80984b139e1cda05fc1130e763bfc237847b07be0d5422387f72dee58ccb38838f06921d7c3a882e3059202fc0a2940f051a5df23a7c64b14991cee237847b0cd65c5c3ac97013096273cb75884d03121064ad780350bee1cec4398f008e7749648a388371056189c91183bf278a078c14890448227044c64097013096273c39d88730e6d044e089874da56e3bfa39ec7931f01044e39e81132e023a3cc258fb308a2356417d8e308227044c39ec8732e021ceec2589cf07ee1d640c48d791e0e1b1c42689d902ba20dc8994113ae02044c4c1893326aa23d47d98e4082275c0423d870f02261c7493e984b0ac7273c6b84113806a3ecc332984b139e1d640c496eb228e105c167937d2e7a158c089976f28ee542a387c60126d915be3c98ef887b704241ed449588aa46da0bac0ad036a08040b58175092913a63c187c8867f15bcbd842bf841656cc42241af835e2292052c1930149077e20c949a8327064c4458a48832713a427a84f720c104fe89d912303be403a08cd0752146138c83440a5a0be41ca04dc0a50136007a072cfb3032502662259497057e15ac19f80e50ec629740a1813f0132046213ec43303f5034e2da85bb03d9001600280d282434dd409080672c0609f407880dd276a007a351c5310a2d00b6016870f063118a60a5873c8327064c305c759095f15ac1a2976687ef1d6442687eb2dd6105c1818791031e5d8c01443d78832516a098c74d0eae04c43e389b6878f5c34be482f2874f0ccc3ac856b06061a8c42643a5a446000442c921c85bb1d0c16e43a18e8621521bec7f913850b36056938c8377) (q (ReplayFast.packedGroup 6 0x22b44958a1503534adc7804153afaa3184b258e4e804f009c366413b982223d46094027804e054c053842f0c9200343bf813b27de12142f789291b3e357c6a7873111f63e9c15b96ee82a7114c22b8d668277306c3bf842f0c92546402985fb22fa12142a98da506b224a46ca937102731cb44f787592df5014e21793ee804f4ff46cf864927fa27d40068473150619cc4c1893312ee4dc401395a7021606d4b13809d07ce0c7c100820900a6258a013d2b7071e009caaf80dd9b264aa46bd40959af24aa46b440279ade18144d68d84801b4a7c01380dd2f963df404a80dd004e3d3432887e3014e10dc32588e90202530c12580a12f9600340c896cd07ee3adc22981390352154c2aa874f1ed617b425a85248273114c328820d1e6a3a041e586b912761f142da8fd481bb009c04a96310fc6029cbea88ad12565b34be589790e3a12047a74095804e1f8c2654027804e029c06e864b086e04e49c581b50c9e02541f182cd0bda19cc35f8978812b04e406e8027012a04ec7a6820d1d6e569c0788e73108e23d4494892b11f60fac4c2413b812a3e0a09cc095004e0374b1881391e9a029c7c1813b07963c9a09dc6532b4a113c20f81b70476192c461893b02aa17b40a98389040504e60538f4d041a04e47c98f311cfa0c5476041399f063c9c082d2a926ce181206ec0951b39009e04a92b727fa02b49988109004e27d40c881b3035a041432580dd065e3be40a081390aa6031433a89670b95037695b864b13ea037409d85530cea25dc4c193711266120c2198a8d07b63c1a241cf5d13fe3c621edc605002e3cda187ced925523c1a082cd711b5a35fc6d3834d138a0f2c94f8d8a812b0f6c1879631014e5f544568979125623049b884370c920254ad7823b020a120c3fc84ae8907569422781b7047656bc05386050906282c1e48653252a591c40185ed0afa08241c4c0a10711025605397d5115a25e438e892b0c9227d433985ed012a0b34240c6051d3623d472a430fac620f6c18795af1b3e1c744c18d4f1266357c47a8d88861f0f6c0538481140a36941878d9f0bda08ec0db81050d2925fe95b8d6e89975b3426586cdac623622265c0a7085e35f46af83cb12fd12b61e584ac861f35f46a786cd15d61dfc494937110be200c26581b72e8618549eb830e940b4adc6b78da5140a272c4998d4f15d710d46c48d5f1afa0f2ca18491dad9a319447480f1293e505c8648765123a3132574d2b718b12a0e2f7955f006922fe40188b987d655ba166c1b505991dde3bb93988ff306dc30a869591722a0a04ac60b137612bcad380f11d4a3d5423088e110c2271c47f8e5f012a3d4a257c9bb014e083475284af04765694078844f1eaa238443089c3138e23fc3fc44af9eaa3a944dd820d095e270c4e389c9115a23fc4ae8ae9254e031434a80f10ff3397c3fc80951e3d1a5634a81bb0aa622fa574ce610ff23c62257c9bb095e549c7c34ae7a8f20aca240cd89014e54646d28ae5139624cc2178481079635f2572c1831abd22fe33788bf301d228e9b888a293ff4aa47a749b38c963672490c6010bea3412451c9ff1e9d1e0e620855b18750a3669c8d47051a3512322c6452d4d1b4e2aa8d948b0b598c3a3450188625222016c783005a60c2254c64908aa10c432a820f2f1e1284a4484b1125224ac499937526e24d6411a8da5108e555c95987670ed21e6c3cf8d7d04b34dc4b28884700c6083c09e81a3100a0ae407f88a3124212642808639095209642c286d2848f192c19d84551366091c09e48b18676192c22a86552f1e2b5c494892b26ea22b49ac8235303e018c0a380d1019205a407f88a11161267e3298457133d2b8e42392b295c314142424adfaf6e00c4b014a219442305a56dc1a712d505b61aa9759135605b256cd3110b764c5a56ac655131d26ae10b89aa87b74cc40d983da86230c443e14325a3524be42dc930483a70c9415e81d295a753ccb1e95d31f2a0b7a2abccb90bea32ca29ec0bf0a7905c62ab817095a3351c61b958d1b952b3e2fe9488959b155433a4a6d94da217a564c7931e992b1e9bb8b3e958b233c4568aaf1b112b06282978e957b10e4b67981e85870b0c081853501ae030a55dc56527d916663288598954b19e43c4494f8cd615c455242f988b60be20b8c171129d2916be6897894075f3c522935314064d0a55bcf6d0aaa3e1a4fac65313e92ad62a993c90e8d092610982489567138499c41c58cd615c43a3924e838320d41c94137821211cc3b781c5038204dc06e8aa284a307641284ab190c631b2557c4390c960872556c55327da1d1a553c71d10fa3672552c7472485003603f800c95470b0c9da4aa19f1e2a762ad8c8295331a943508826913f227c6034a979eb65c4c7ae4a7b9c0e380c53d8e088d7f22b490186be952b54ec1ce4a91aab23e02547c5151a392a1e70d876b1c310be632482f8950323d46e0499fa7de1d3c4cf4a7d8c96192469f4a7b8c92237253bc4c31901299e2ad848894bb3864526c5551c1528de9f48c2e943306440aa83c9082119c62fd85570ce127960aa8ad6936719549ba964926b208d4c0b88c3034600e4018412188c604824c5c4310c9252224bac6491d6d25562f08c48921716ec000417192ce56a2053c0a7143205c474841bd8cce084c0de4171814e4a640b8429b8682) (ReplayFast.packedGroup 6 0x19ac6e3823d047218eca3b85a92d5a12cc2a08747171a468c97585b725c502ee00c9681001a028430e83990b66040406e800d0b660e6430e80a1020211cc05d864b0ca200640d6824b03d22a8c9be80c50c762ad42d685a902aa151c442842d2b36088205dc01912fe02ecb1883491b120f2ca8740bb88e6557c05d40a9863e05bc10240458c3a004c008817d097602a41268571008a53ea05dc00d0fea003430e83990b66028405d810182020c7c0b785790b59040623981ad2c5607a42d6863b26f902ee00680a10c3a02ec06ec31f02de080a05dc00d014211cc00c897f0c3a4adc0d6824b03d22a8c9be83fd156a18ec2d494790966150c8ea921507960dc46c385f5268d02860be84bb210501be229874e804f505cb3f87391331006600c94c311d2040412580a108ee199cb9e800d07fa093200cc00d06fe003430e8019014e0e0456e87f5139e014c013806f13ea227475c80bb1b023cf479d827d1e3502ee4fa834d01763d8c7318d8d1ec210d410683ec817727d421783cb2b423e22037c575072d009e00680190f1e029c1c0802700de02ec3258d7c817719447978f210bea0f54796406f80de18b4317864b0176364c06e837d1a9902ee22c834d085e0f2c256943112e6355a037c65100de02ec7348e671cba17d41ea40bb817603562fa8f4281770adc21a8f5511c23ff43ec406f885e116432884ad00de17d47b9406f8e9e3692013c00d00323a5c0068019014e0e04013864b1ace04146ae4027801a006405383811d4a009c0828e3e80a71fd430e80af058a12cc2b28a410ebe0eca013d5190796009c2fa8d5f302e041406286c51d69009ea8c84350ca2093a00ccb5126620b0c31d81b3035a16aa006c00d2f26003401380a7003258c4c258f830ca639cc7a68eb71f0210d40fd402783ea003200cc00d17d2009c00c9567277e05ac06d86ef0496014c1ce823b00de01ec1ec859b2e85014e32985ef0ae6014c05d956702aa4adc02793bf03ea029c324963130960d24427866f12f225642c987db0dae15148ea92eb06e207f496640bbac6231ba029c5ef03ea029c329864908ae014a013c019001a009c11d95a527fa1854b76841704521bbc1fe95c4804f009cb188f54804f4adc3e0839d0bde27d432481f50d6a3afa00cc019004e58c47a640278032003401381792c623d3a013c019001a009c05d8f17087e0a6a05dc5730bde1924ab3963102aa3d5495489c312b21c442c94019801a02ec739801902f2035409d8ec081ab009c00c80a70272006401380a72ace4efc0aa80c501aa3c9a09cc42f1d8e12b474c40bb801a05e405d8e75004e394c00c80a7085e12b473d40bb801a02ec09c813b8032009c05381792ace4efc0aa80c501aa3ca209cc01902f23ae205dc5ef0ae602ec3249567277e0554062957d2a6a1f6c3a1859311f255fa06ac2b7085e0f2c48488e505e624ac3ed88f32df21b5a05dc5730bde19240138019014e559cabe81550fb6164c4af890d05e63a5a013c3eb02e900665a89331021218f40d981ad01aa0e1c53f801e801b009c00680190ca261741c740198272080400c96311cc100660068027027204ec053820105ea11dc33381e7019e567c2f68f4d07f608f49be90ad017603bc00c80450415079e09c820103cd0bd661e8c1d18e210d410696cd18ca3f9c1a6891c8403009cc2e813b027200341c78e730402367432593631d6d080660e8c4d11ea24c44ae82f483cf58c46c5413b897e009a09cc02730ba009c23b8667001a04e4100838f0ca21c744bb897912c222b4bea813b03cd0806b188d89027304e43248027001a11ec01a86510bde1c744bc88ad04025f54219959f014e4adc283885d1c82393422884a08403003423d80350e3a260c49980270402029c2178605157e5c5c6ad4201801a11ec01a871d130624cc1008605004e141c6be4201801a11ec01a871d130624cc01392b71a925e3c22885071ad104e601384770cce003495b8c7d0e3a25dc4bc8961115a04e4394813b847a06443bb4139801a31f438e8983126625e44568139014e5f5409d4139801a31f438e8983126625e44568027256e04e4bea8c390402141c62a420188a25e3a09ccc150c0a0c2c60b40278662594c09c802704023e0c1888f4c866304e401383e30662029c10084831f0639cc423864b019e3adc23082b707f6251c9114483814e10dc3258f5d1d4e3984ad6884708c20adcad488c911820d2c1a693711e32217c0da846f07d64a32198c3e30272009c1008f4d13ea39cc16883311f010f8e09c802704023e0c188c4031ce50806013800d18f504e66ce8027801a1924013820107c6194c24197d5118222b49b889790e3a2d6c33a85fb06220e3cb298c6f0aa63a94558884f08c204e2188c55308e60e3cb299419156231bc42787590e5a0c443e5448387c6120c95b96531dc9120e95b8c591df6194c95b85ef1201079e95b803518ae079c7214481a50e00d21f1c3e32ca63d521f1d2b702a622b44bc871d071f58c401a4201804e08040538165071e115c56b438f814e5f54456892b08662afc75f4201804e003410081b5071e0f8cbea88c126e222fca2743e3a56e2ba41edc4031c890e3e23d92b702a622b44bc871d137e00d2100c20108ae0d9422b8649256e2ba49b08e448713115c166c98312665e3a100d2b702a6)))) (q (q (ReplayFast.packedGroup 6 0x232c0bf8f552c065edcaab81910ed21d9c3cf879b04b20d7478b4159915a1d8205cc00902b24adc3de800d1c0219543398979115a002c77385cb05ee5b940ab8b6512ee4dd408d8e6101a202e20acc0090f7a4adc0068e010caa19cc4bc88ad12ee4dd400582f702365f547218b0d155e607c0ac816301732b7c0bf875c80173624004c095047606cc05c800905ea4adc722400981720024159800b048e03ee12288470866192c22a8655041e23d4532892915ae087c9ba937114ea05840ab80c926b208d442f85b901f6070ca7442478016091416083a70ad64adc3b68e98848b083c18a802d88661814123892880170b041fb8f82801302e495b8ef908661e5422a865502360acc2fd85ef001223d415b892913be2b5c2ae937511f605640b1895312a24d6411a88b72806018c07c94e9093204f4122869b0d2e1dc417f4009856617bc2fd856b0866192c3ca8655023607541348333005a09341c486750016230410f80c50011002e2199375048e002a126d2b7049a3bda159c4330c96115432a893b05be19cc1e4819112f222b410e8155082106ee1e58ada83574dc4031820f108e218442f86f30356246c07f813d06a220320d5c2b905761dd205ccd4f0ef6367432a82210cea19cc4bf879508aa046c0ea92b70e3a17ec2ae895128061bec05c892911ea18141fb82b3001623544e4886110be1bcc34c400b88aa19549ac800b046902e632a82210ce617ec3ca811b0cea15744a888b70e3a25fc218845503aa4adc9ba9359046a018c05c82b701fe0fdc6d240ff841e211c09e891b069e06aa05cc0630f2a046c2ae89512806228421881d5001603fc0dd80b9027a1a420ddd3712aae06ec1fb8d66837715ac19981bb0567366c126c2b3015e51e41cf41bb8e5e13a20d9c23b012a06cc12681bb05eb0b0473941bb847606cc219864b167e24ac4ef88ad0aa6087c06281ba859b2b8c5e842c188aa0d92005c0630aba254445088b70015093695b8e45049a192c32a92b7058a19d42a982c11df2046c2f784330c962cfc166892912560bdc9ba88ad26b2087c0c880c51df6205c51495910bce1c24a66854c858310cc32a81d5256e0b047838f0503f622c2160c11b256e0b04166c4330c96115432a8b3f125224ac56b9375115a05640b19359046a087c58b8030858b10cc325897712f2260c9ba88ad12664d6410e8a192ba10936219864b08aa195449d82df0ce60f240c88979115a545410e41b39a9e08ec04a824d1b3a06cc4bf85ef085e11540bf84851b3e24a49ba93590513064440b8a2906060c744a28417051109366ce897f04761954217824d1abe368c14dc1fb1b49093611d865505ee2cfc49493711b4612a41d88da48443115416641b3801a08840d9423b801a08ec0f4824d048109f62298dd2849b00340f4817d049a384c2f78265aaee3852126ce132faa22b46e0824b92565e3c22b8e1a847700340f4823b048300340be8dd31c26114c1b2423b801a05f40bf8a7d131e19cc4bc88ad04035f54709417d801a34f2016c31b083600b20bac17d12f1025604a87bd0bda003470086550ce625e4456820102ea079a100cd89012b17b4100809508aa19543a78220812b0254100800d14fa08ec69e8dc10bda092c4bc8983115a24ccbea860511ea37d4ac18dd48477003453e85ed04760904125c6730c2a1662120c979130622b449997d50c0a37d46e188f504ca375211dc00d1a7e3514113871d0eae35043098d3a844f003469889831266181447a8d37061634ca100c5ed03fa115432a800d0e9e06ca0fec00d03d34adc6f14179930624cc47a817f04d102562f6800d012a1ef4ac5867312f222b40bc81e7a56e3b9204ac1e9012a154c2f681e703fa195422a874f0bda02542a981e903ce08840fec00d256e29f40fe82012c8e16bc4bc83cb115a5f543b68df48403388cbea88ad12560e9c19641fd801a07f20f4c0950bda046c00692b703d208043de958b0ce625dc4bc9375115a1d740d78847041e118c6c484372faa5b942e58a751eb600e40ab88dd15bd08062f682010caa11543a785ed04431dec101c42f291108062f6800d14fa267c71785550c4a38420fec99f1a8d07a695b8ee503cf17b400681b30c9610cca4481b7a56e267c6f641b3a56e35c46a4898b1a6902562238094835f34e4bea8e0282fb22b4bea8dc3067a388a0bccd8902eb5f547a640cd818a172a04ac6150bda025433b897712f2260c9b888ad126603340ba8d892faa3a9c54b8f5682eb00344a58e3a819b4adc134878b0fe1025630a85ed05861e1406280df012a05ac0224095801a4adc33b897712f2260c9b888ad1266025477d83a902ea033204ad371001a4adc04a817511461d720bac5051c75025695b830f012a1924bee8ee482d720ac1818241109903364ff8f1a808b0fac200846d035e007a013c29d004d006632385350b550036006804500320e3c30e82130cca06dc2ba85e32956033429985d4808b00344e7800d044e011209dc55b0c9610cc54640dd8c96115c56b980702aa1fd42c240bb81ba35f2022d631008902a633a855b1e59011605480bb0ca2006402280dd98c63cb41688e52815358c405d8d7d008b11bc0da8019001a19ac30e83eb008a02a41a487f501b904e60598733055e4f5c29440bbac6200343fa80ba8203566c10e40dd8b66) (q (ReplayFast.packedGroup 6 0x3c72f800d1246002a007cd89001300240028039010a0cec61d92b708e2003a042c00d1b82014e51b864b185e4d8cace8dd30ca2099201cc17d1a9e19542188c1b273a05fc6af4009801a001400489231b12397c005cf5305a231ba004c00d000a0024005803900120cec32a80dd190500e6325800d146e263c33a8979115a2b4419e8094801734f46a78455041e306c1ac877f256e10c459f84b1273a24a449589310c5a4dd49b88a75120a25749ac82351ade19dc0c88da31b4a357c03180f30bda513caab88030de616e43b28767006a25a42cb80bb069a0f2c0d18805093659942884009801a0024005833b256e30ec007c33b08aa5e3c4958c7b24e63162005c64b256e28dc6f1898f02ea19d2004cc1b02fa353c1ac84310ef612c2002c009139e002c7a9800b1cbe0014007800b0012021423880530872192c32a88010cea25e44568aaf043e055406280390a223d3a01cc655100219d44bb80c301f5001605c800f0016046c042800501aa3d4a002c6550c9619cc4bc88ad256e2b2c7218e350b965b9422f80392ba60b7c07c800481ab0024238811b001e0214068800b1ea9034632a864b0ce6237406840c38c3a1fd406b83eb012e16c4bfc8577018612e42128421058e05140149003108102e60058f530016397c05c8085001e002c004847105ee195408d80530fea05bc06a814682df192c9bd880102aa19d44b38aae828f192c32a8f631e8a034456640fb8bea3d2cb998f14817302e4238800881a325dc9ba97b712f222b43258439155e607c06880fa81730024005800f0172021207dc147016d035e30e95da8173192c32a867312f222b44bb82f702364adc77280b9086e172cb72816102ae02dc73440b98c960b0c32a867312f222b44bb8aaf02aa025a05bd375041e0286423846314ea2b7a04bd37126ea18743fa8511014216b42bc801f012e02dc78b89ff2cda3d8a05bc3eb0372081a042c00b1b1100c60068e00805b01143fa80a0801f0034700800b806239e4004800b001e02140188da3256e11c42f681b7016e00b40bd84b30aca035c29a854a805b06dc01640b79d963c2c07d8f9c805b00b405b8efe805b09a475c8ed30dea00b474f40b781f63e3a018c085001e002405b8031017100660578565096614942ba86632f3a05ec263816f042e006205cc4710866195471b81fb1cf500c6004800b001e021405b864b167e24ac45697dd018a115456b89df0aaa154c21985ed03aa00c40aa85ed2e6a195423881fb1ee502de6a784310caa11c414d8d5e810b021405c800f001600242388053036e1d342f6864b05860bdc95b87f501423e3c01680b7156e06cc79d41b780a617d47b840b9801e002c00480b9010906ce02288030ea902e617b82c308e207542f68031256e02e473d8e451cea00b40bd86f51ca502e62fa80531cd500c632584550caa160c08d88b1167e277c56b89291256154c2aa815502c2055c9ba88ad26b208d4bee80c500625cd45c140859a9e0024005800f010a17b405c8d9e82f702bc25985652f3a1494263813481734adc3fa80a1058602de2ba851105ae04d4135817a810b2cfc494937526b24dc400485f50b72513c23880531b35003e0058009001a02140078d4512862b5c0aa80b90a22389a007c00f001a02da0b4c433131e374c0fd8e1a816f11c44c7864b08e2014c4a58a4d300d003e0068d311a6623d44949371126e003a042c00b0012003495b80b71bd6351405c8e270c96021471780530a221bd40aa8a391bf502e62fa81b2816f0024006817d016e11c422b800d1c3502de219864b15ae055402985110b3229348be400f88e2351a005c009001605a40db8009001605a432a80b70ce5002e0068e19001a002c00480b9001a267c007800d02fa19cc33b8a4d04fa16643f08ad6801f00344c1893308e20cb2005c0090016003c0b481b78c96368a0b4c00f0c96353c007864b044219dc02986d2801f160c00740b784064adc6bb861d0589003e32a8673130624cc4bc88ad08aa0b7c94181d5167e080c03192b713462b0c9ad97dd0072051c0b480b7001d02e63258d3c8017002405c800d001606ce0298e0e801700340058053149906ae06281798c361de207fcac1134e384205cc00d0016155470c400b801a4adc33b89831266002c3258d351a62089c4d68d468017002c04ac00d1b81002e33b8983126625e447988ad001a10c4bc784870812002c0be935b06de59f43a1847115c2296420d8884801700340bc81b6801300247a681ab0012025405c87bd0bf617bc00586550236075495b856b074e3b9421b97d5118222b44bc867526e24dd43ca81b308be08cc11a8e5f0aba018c15b83f712a23d5445b80fe83671d64751872d07ee3abcbcc87c2835700247a68009012a02e432a87bd035502e600692b71c061f3c456897912462d6c2fd8dff015e1cb4573833e812b02e40048095001a3d340d985ef1b1238047a992b70387195477297d511824dd49b88f4f1d4a117c49b823305123d520d9c7bd1c023d3432a81ab8ce625e445692b70ee502e600480b91e99058e9ba937102b3176cbdb40b983aa046c00487bd017200346c48e0102b219542f782f7256e3bac73384352faa23049ba817f1ed2118cb0181ab2f6d056632a82f702364adc0ac89c3119e25e433a8ee516ba397c21a97d51182) (ReplayFast.packedGroup 6 0x309c1688d328007000c56e8038816f10dc05b40c38ab63e0205ccd9d05a23e0201cc03900064adc05c40bb8882001c18188530ea21c9442a40b9817218941fd84412abe4fe423380b3278e1ccc9ab82bf055e333ca3340b98c4a0fec220804f277e5574a9a93f908ce151c09c40b78c92059403140af9ba238440458e0e807300e4ab080028153432c97a403980720712033c63114bd018e32a8a450ce500e694c80028063194c01c401987fa1c62006c28515a5000e001984b0032019c0318031001a05fc1a481150bc2447a031c0311cbe000cc258067001a00c4ac5800300c63d4ca97855b0cea19247a6406380623d4c4bb93750152019c01880190006003495b866b0ab602bc01a8f552c0603cc07a85e10c2a06c44bb93712ca2200c2f395570ece1bcc9ba97b712f22414a97804f00c63d347728b5d1e2e10d41a681a32c92201424d837906f647542c6858b0ae213fc94e40af80ce02a4018897726ea59b47aa897726ea580c018800d1e2e018c2f040a9801a00c4700406780620064637406388c60e12018c0312a5e000a018c0310006003403180671b8202a4c2580ae81534adc4c18933016e115405440b7930624cc95b8dbd085e2afc1808dba80cf000cc25800d0062018c0338dc1015f1954056d401155639ca033c0630062000c0068977130624cc0338031256e02b43028e4f2c92121a056d375143e115401892b72e5a10bc3e08e41070a09a2054ce3b1c89019e95b8dbd1b86372c21786490ca6115c250984b1b91018e0188019000600346128c3d0c921954031867530961e0a031c455256e27044ce4045900a126a018c0310032000c95b804f015a019c32a8455167e24a49ba823501e64d64031893112ba24ac9b884312a5e612c226820f0cd602bc01a8615008a3be41668f831f02513c4f789690ab61da43b380a9098a08da054c5710dea4754793825504ae174a022c6150caa115459f892926ea08d407980f126b2018c0c8893112ba4dc4218939d0c9219c425884a11ee2154c1c8870117663e3cbd3944f100656445a48045015204f415d8166815f1c747c18f8102b21b22056c003309611340188455003205fc1a482372f1e20544948931260a4dd44ae93590322146401a83250b7218943a3867680cf000ca97801918f6000c00c8067006a06c4c2580310c92185422a8655041e10c4bc79489096224a4499855328664dd49b89359046a03c404b8847289e27bc53a880311c61bcc640959105ee5e9c3cd87670f3e2d2412c804518c5025e54e8c8e80cf000ca97984b0062115432a843100322cfc494893126ea2574b36871d18ca321c64483eb03f6019c13b8c4c8073115c12740318062612c0014031801a000c0188038812b11d440c96ae80a710641154039aa5e384a018c00d003228dc95b8003086219245468de3006206c428c8e1a8063113432484310b3200d433a917d12f2260c20488f31266121c018884902aa0dbcaa940318fb60dc416986d6803355a4001400f90023d4a002ca871ba5000e029800d000a0064a1c976d256e0634a3b8003001e079c6378e5f1e9a033c18240198032273c0188003001a248c00c800f000a03c495b83a707ee00e411a88cf010b22b43b08f4c80a7273c00c403988c6117c757401980320014006803902fe045200cc0031ea600e4018800f0006001495b80530aa6200405780851e9a12cc30d85250a5a0064a1a40859dca5f54456817f0c4a25e4c2181c280a700e42388031001e192c00280f10e16000c00689230cea25e4456845f00724adc77297d502fe3a9a01cc00f0006001407880390c96203a01cc0031ea600c4007864b0006001407892b71dca00e44008e5f1eaa580c4678ac5115a05540b2981f03563d3201cc03100060034491800f0c96001407892b70e1619d4231845f12ee25e475788ad0206041c3ae8135012d00c60018030801f3624001c003001e195401c80048007000c002800d022a00346e080530006003c002800d2eda51dc0928c2e80a7000c007864b001a014c9b08c2e80a70034001800f0c96115c04288ad12f228dc33a8053131d0216001800f0c9600340298ad08007003c0028085000500e607884550071021622a865501e200e611a9375005b24a4516400380060fdc0068dc1001a263c0078003007207a42b5864b256e02144958931115a25749ad97dd2faa19cc0aa80c50bda00b47094085801a23d46e94039874e000a016cae729f5000e0078005000607f40168471048100b600681691c31000e0068dc1020605fc006898f256e378c3258003125624c4456895d26b65f74bea867502aa031470c8e1302f22932001d78f04962b0422b88ad01fe5f54056832b1c465734001802c801f05f432a800501e2115411a937512524adc71d89a28017555c3b283168013195421981fb08aa192c56b848502c2055c494892b016e6072002c00507ee0022002c009001a001400589231b12192c7008c6f1cbe3d54ace958d0aa6218c46093712aae1d9439687590f85002e00680050016003c6e0833b1875003e0058009000a4adc007833b18b20cec16089cf18f5003e005800d001e100c70d400f801a0014617400b9a9e1dfc004817d00162cfc498892912ba4dc46d295570eca1d644e78d9d0c9219c419e8d950aa61cb43e1400b800a306a004c0050012))) (q (ReplayFast.packedGroup 6 0x6f4c258d66837b009c0de82c510e65fcc092838b0c96563446288ad120e24ac1638cdd07a21f5c0ad87ab080e2202142c3cb05090b1e1628873004e5fcc09280210f56273c3ed8ec71c1a09641638ea0858b5fcc0928ea4848f051c4578112824b612cbf981bd06c6008416288730ca6091c1668d4d198a15fc3d589cf118a22b43ed8e610312256c4bc812513b2051c4758034859b0b1443997f31b120adc0de84352fe6091c162846110e6211c1b1864b2b1a033c39d88c9118e251c3a1834d11ee0b541b5836d133206248a1913307d220dc67889d91e31091e16288732fe6397cbf982cd048e0b12166c2b7037a10d4162846110e6211c325958d019e1cec46488c70e860d3447b82d506da5fcc01089991e9a3c5c12c82c6858b009c6d282c5004e5fcc3258f551046167c68e42c78e9200d2162c0271b4a1eac3ed89cf2fe6009c0108f5511123e0c3a4825909010b0eac697d51d050b0645685ca85730fac0a28842837b008401397f3112d009e0bf8021037a0fdc01341bd857206f451883f71f6621d42618021057f045415f42b980420fdc43c81bd94620fdc15c80210582009ea0b967f0e7e5c5cc2e84770cce2604a0b967f0e7e58dc40a94cd004e61743338213037a21344dc83a08583008408a85e11f660afe1a490ea857328c40108c6e8567287c07b845f13510aae03881ca851310bc144429b8e8a2642144c3d110c90a1621797a480434a64010427d932e3cb20d6cd9910de366a0bdc15b02f504c610989a10afa0b84b6e40218262182c449813110ea182c95b8eff00420c7420b92b1104a04c443a860b10a21f6c0d68f811c1a3cb2098c13103cd08ee7a580fd1eb908de1958a4e8263182c435836300422094c2e831d082e4ac411b88510fb655a43de823b048a5b944628907026232c44098dee8477326c69c8d7b132e362a11bc021063a105c40b8a290c2a08dc37f83fd10850086010860b0c6a08ea12dc92b049b22b42bf8da4849711e431441319a023c5c4cb8f4c81f7177c18e841f082e03ec09896c1110d08ee7a78021a532008411d887510d108ee305802113c23d4a010c17f004106b60d68875047509066768f13141237ac76f84611455089e44c8d7680434a6401041ad8c1655a46d14021844e21d44378f552ad206b411388751b124adc0108ea51a023b943258b071c010086ab481ad044e21d46c4860b0b6658dc40a941710ea4adc3358027299a00840c48245109a20ac41491730f4645c2113c1ad256e182cab4824110e6092c32582211da627741fa84530b3d088695b82212e2e3bfc4a1864b044e336cc1a8dda844f192c1138b071a35089e4a1859f1979088695b822104b609343258cdb1d3e089c134424d886609346768deb1dbe09ae1e78494849b16cc0e692b1082e10643c389990fea192c32883030ea2063c01488670e121bfc846883b0c3209ac583824c84d732f452e8a9a849b024467d42218442029cb1b9417102a093412c87db04cb5334426424d8c96348479a82278bee089a125d2b71aca36e46bb8ca508a610bc1e887d7092a24a46a2890f2e2e58dc7968803308109060d692b70c1655a43288d091dd6364475685f70afe08343258a9b086e2c1c7d988c1118e231446582270aa6381c73388f712b63c7c15b97171ed20c0c4238461123609047ad87f513321d4400781450c3207fc35d4241886e08340ad8573024a164431c87db06da129c297884d05ba152a0d6c2410c16224c0d64241835a21d430595690482504c1f58819256e5a8c12687db04963e0477f82598bde2892120c471035a21d430595690482092c110cfb3256e096479682211dfd096621989431bf638846f583cb23bd092e43a8da28483029cb1b94c3100606443e28f2c835b092c4378f552ad206b4a0983eb10324adcb51824d0fb636243b18240835b182c11d81ad08e2380495b8f171e9a38b477241ad8b66530c0d681bc84af0f041e1841904fe08da126c4d11099092e3058f52848f21cc6c44245948608ac47342419e9a15cc7ac8ee4847755a46c4422b82b6057c6c54227834218aa110d66d079638b49ba8eb7147639ca10fc64919bd080ebc9844d301656140c594732a6a1d44abe86db031e1faca098a9f216907f606b806f256e33920e2c2c3250a038ca6986c081bf035c64f406f80de199c109860b0b6605fc12d967f282e1acc29995c314461602037d56925320d8c06b81c51a16329c03785ed0bea02fc06f8d1280df182c32880d710fa260c499860519fa01bc1388cdc838b0d8c2d980d7038a17b42fa85ef03fa5ecc67f80df8fea037a0fec45701ae327c6868d150fea07a64f29662838b035c68084570ca2035c3a78c9e81bf1b14259966301be49e42d441c38aca144a0d8ca3f036217dc3288673130624cc51f89fb0de234e20dbc6f11b1106ce1e880308363364c2558d468357035c68041a381ae335a0c9c759278905f69588189228e05ee0b28d1482f310bc0fd417595ba32da0b7c0d719690216042897882db23847aa4169a932000a0b3c8e11d4905661ee816c828f1924338413d90de237209cc43711e104d643882aa812b0fa404a41258c9a5d52083c5ed0325040e3528a6881ff08541ad40fb902226da07cc64910fd037632488bc80bf21d4250403f807e017a06bcfb3000503561fd82088073) (q (ReplayFast.packedGroup 6 0x1961fb806482b3110c1ee89ab02b20d54476975904cd034e22a8021155101960bf80d3256e029c6f1818702fa063c01086f90caa035c95b80d31ade019476b88250405063e01080d7256e034c6724187946200840c3417d81a628c40f340d382fe034c0be80210c96063c13786f908a6202cb8b8dd2831f05f40698021147e063c518985d1e9d063e0be80d30afe23049ba8021147e05f45188e011e9e281c4128f1681a705f411381bb07a200841819223241e121c14c892d23c6045c12b87f5256226649378419082e1d441bb8787063a063c0148d9f0002219c38480d32481095e0ea8363004206248a3815f1b3905f60bf802102fa095c0fe822130ba345a12bc221135e05f2110c02101ad06ee51882271b1105f61fb817c82d300840b4417d844e008406b825706c605fc65a81bb193e345c18e841702f906ee328842f004206ec06b8227193e09f411082270042035c64f842f1a2a09fc2a985550fea343467a941304ca12cc384982a84ff192c01084b084fb00842f780b684b3194421780210376326419d8c0084af28c410f4227aad2089a120c64900421c742b985ef20a1089ec258a3100420c040c3421f804206aa0dec5e118dd06b601093650005061e7d9968082e322b441041478042367c325972a825b50043a384b30aa60e442298db5069610ac3228aad05c61522093c0c501d2036c3c88126824b00845644027957614d401341138c923e0204dc021000632a2033c02100063314acf8c9a804f5e7430384b30252026c2c3812c8043019c01388930042019c013886a80cf5c041fb802100ce3c044398ee480434adcbf981130042049403384412a72029a092c0671bd621bc6f6411382fe008403380a71bc500867d984412a722b74089806704d204940b88a31004221bc2ad8f0719de19242fe889a80430fe40898a1f26ea25dc32a822d2fe6019c0108a09028e265477a824101760e720b8c125009e0a02092c11300ce09a450f88cf115a5fcc5188067044e56a4726886f1c9d044e033802118b1037695b8bfe80cf0374437887500ce009c7aa40dd81ba21cc092802700ce21aa06ec125004e3e3a057c7050785019e0928027022602bc7d980bd037a019c56e80af1f660b4c2fe8649058a110409289972a7226547198e590ab6226a033c0af00ce3ecc18240af822655f43ed8add0882019c0928027004205c40d68007017a54e44ca8187043e156c4378dfd1c460f34324815f0bfa255c06e839d0a42206c76780ae843f10d4796871b1c4238bc6ed834d079a1164324815f108e18da0c3c027035a26540038727088254e41fc817115ba061c2ad886f043e19242fe899711363a8210fc86f041e009c1638f37143e117c159834d079a233c3ce8ff31b69061e0d68995024a09f4220953907f2044ca9a80270ea205c4abe86db15ba04947cc8187058d06b60b88067088254e41848113017a0fe4a9a957d0db604940138751035a21bc65f8a3d056506b66978cbd030f2244aa382dc82e30d8c08982cb009e55f43ed8add0882019c09280270042061c170815f000e0fe405e95390e4e26d44cb817110de31ac6298465103a09fc22f8257055e087c038844918fa02ec05a417180ce0b840108027024a044c05e89b515ba061c4cb80070e4e0fe40af957d0fb6323c634846308ca207413f821f1166095c1578c7d0c2201c44c34113824a009ca32811305be0bd456e946502260b4c2fe8441004e21443ed82e907f2049421b857f04b23d64456854f0c6225e405d8883028e156c73741138882009c17a88510fb6214c3a1800715ba0bf417483f92a72049416a85fd02e2044c16b8469059a156c437895701ba28cc40d80bb035a148404483cd03d636140c88256859b04946d1411395ba0ba4220953905ea214c3a182d510a21f6c1fc80cf2b521cec12c88c7059a22ac089417195ba0bd417e83f906c6019c0c48125004e265489983cd02e23cb44378d8482e32b7417a82fd05d2110442887db07f2123c227953910a61d0c16a821f0caa17f439d817105990b5616a873b058d0bd6220953900ce519417482f5060a0c24c00873a861304940138cdb10de3372182c125004e275a17ec15b02be0b5217ac125004e32944378ca685d32b742208067024a009c1b18021030e28d4c14870d05c217f42bf8007118a21444ad87db04b2164c63e863110362a6c767874685c304940138021181621bc606406786c6019ca9a82e9277d0b7e6aa886f1aad0b5e09280271335019ebdf8066837b372c4378dc880cf0494033963107f606f42208fb310a60c0c3a882d710de35946a28a1f11a623fc6aa82dd81ee118421a82b706120d2c1a68f2d05fa11940a2972485af04940138add05aa1924b1883fb037a36e46b38d470ab6226c46b85ef017628ca16ac125004e36ac4378dac80cf2b742208125004e3ecc003885306061d4442887db00ce0b4c12c854f0c2a1f1c45942d3824a009c740886f1d05019e22088510fb6214c3a18add07f606f439d95a9118a22b44ad8979058e096416681470bf6019a166c125004e0b344378eb301763b2a166ceb501763b32163c125004e3b144378ec6858b04940138021136106f60108027024a320c4378c80830f04940138021190e21bc6444125824a1d643d583030fd6061c4e941259f66009c09282c510e6) (ReplayFast.packedGroup 6 0x35c042809904d237746558653007234cc2bf88ad125625e450687931b9e2b746ea4039810a019404c8ddd0ca6008401c80d7195609a4a9d8dcf085e28341e889312b4225743c98dd504ca01940024099827a02640898653010a4adc0b78d3515ba378421981fb139e37aa0b7c13d02de021403280210356380450681a3125506aebf9813d02de044c230808500ca008400289ef1386068e5098d3c827b021495b8de3013205bc0898653010a008401c8065027a54ec700413d885e0f44ad08265000902660b781130ca602140108039256e068c53e81ab044e37942fe8793027a37acbf9809904cd089e2308653004215fc13788c1115a4dc44bc89370f263884bf98e02835729f423086531a6a34fc2fe8257027a34e4bf98d44834705bc089808500724adc0d18de50c9217f409e984b1bd5068ea9d84610ca600840328e130c9217f412b984b14f505be042802102dd044e1138085810a09a401081a30226192c21b86f902b6018c2fe82351d6d044e08980851abd044e01c80850226068c0d582690caa0084032953b04fa0a24013828d085e28341e889312b422574132806500421e0430086770aaa3af2146d53b1d490a26a9d8269004201947548265085e0f4444e95a084fb09a401084ab1d4906ae4ba8d5f08c63adc32a953b04d2095c75241a3810a048601081a2822702140c740df80ca3c02042c0df022604844e780df0226048495b81ab2fe6008437c86551e9a02143c941ab8042035c68a8ce52fe65f5421b8a651a01048695b81210356008437c827d15ba3b9213ec0210df215fc46093712ab22b747a941ab8356008432580d7256e345c68d851519ca0d842aa89c31a1a22b43f741ab8c9600844f6865501ae4adc14c8add1a01048601080d7256e192c09081ab1df20a3477f41ab8c96008421b857f02b6018c46085fd26e22a42090c51519ca3454bb597d48227037c089802101ae019413e86f915ba3d52089d2b704fe01940108f831e0217f405b40df82264adc06f89cf0042035c64f845f0caa5fcc3c58d9d1ade095c6c440df8242044c0d580df00424adc03281831ade272c4998a0d15ba36220d5c0df02e71e2c6d1828d1b39037e01080de824306ec089c0390512099414481130caa00e495b81ab05660adc16280270242008477f8eef126e18042aa982c824300e401080e3044a05cc8a9865500ca10bc50681fb13ce24a479683e902410b167c381791df50ade01092b70956066c47796e083570084a9d81ab056e0b1401388e1001e3d0caab860130590b16a9d8f4e856f06ac010953b03362384b70428982260a2401c4257885e095a144d84b0caa4adc14482b3056e3bfc01092b7126e27244ae856e856f008432a842f07a207ecbf3873c8567008432a80d70533346c0bc8ce4851354ec14481aa851b17f409e42899e9a23847a986490bfa2ae20d5c0212a7606aa132c56b01c61d642a882252d8e12942a64113b09600e4a9d92b700ca0994089805f04fe3c0401c802100ca2834498895d05023e3c01386df1ee5009e0718565004d0a060328f88822700e495b8065022609fc78080210caa0194506893112ba1e4c7c1427f8042035c13ec0651a39099603281131e02008406b806509563472089d53b00bf01947aa40398226374c01c97f304ca00e4089805f04424adc230827d1f6634f432580211c024d846e0427d804260a46078bf918525fcc1378c2c84cf260c499802115023802132c2270227044c4e7803884af00842d3411380720084bf9805f02263ecc95b800303125bac8a3842d04ae09a41328d6106763a9a132c16511b1095e01092b7000606248a38655273a079e1228d8882fb019432586491b59044e02f80211f664adc001873680bf612c01cc05f1c32095c3298fb30226017c010817d03ce00e46dd41e78ca6019404588090c961d0c698955b051905f60be8fb303ce044a12bc05f044d05f6089855b00be00847d9800304ca194c0be82691baa36ec65586490f2600e419e815f12f2373c4828dbb086a32ac4ca957d04ae3732132c0211f66000c95b81130ab6017c0328e231bda372c65f86490bfa10d424f815f0cee351c4bc8983120a24cc5068e09132a55f46fe82578fb622d2113c0651c3505f604586491c25044e032981300be30d46138021186e549c4e58933139225742308fb3000630945fc978f0f2630b456e8c3080bf4adc0898ebd0226017c3258d5f044e3ecc0be81e78ab62b7422683492d06221202fc1e702fa1954231811304d2017c113823595ba3a92113c17d03ce044c4ba80210ab6118c13486550e16017c0108fb3000609a432a85e1113e3adc2fe9859132a3a5a101c02115e9079e089818f80ca3afa089c17d143e23544e481e700425cc41018113031e555c77f8d1b05122b74470420382fa287c46a89c90042079ca35848904060884113823501fa1d1a11acadd0069089e03285f7151d080e0108a1f11aa2724b98937512ee1954110873d00ca2a3a0f3c1e700ca3e3a0f3c17d0042299c2ad864b14c603149df81bb80ca36920c7c021276e000a0becc4b18b205f464080211f66000c423845f0caa083ca93876b1386271c4e489cb2dc223fc46a8933032208d444f8c3b2e1a1bc415b8db518c631bc17f834b08ca09b41f083bc830f1f6c428417d80ca320a02fc42f00bd))))) (q (q (q (ReplayFast.packedGroup 6 0xe7202fc11b00be005c01080e9073a27ac7968def0ab6080a022c0a702e63ecc00b85d7002e017c72f8f5306ea10d4329812512f6045c4be888f12f223cc42780210f5e031c3d886eb1e9a1d9c3248f1716ba11741e6834d0d1258f407c819d032a01120bbc05f002e00844f58f16814f05cc08d8177014e04b61ce80e9889a15d435b40a782ee04b40b9405388da09dc053847d01d20604029412d807211348a99825025a060a0c3d6150785060e2268065002e17dc2d982110cd64efcab388850a8a14fc42786690b3904367d3810d038e19ac226881f2ade5854ae494d90afa56442bd86ef044a5034b6f854b0ebe1d44319857082f31d7c3a8814514f105de00b81d500724adcbb889fd123d05ceab48c6e82df09dc5694131889a454cc12812d910a1d440a280a680bf017c056c93d00710216236823680b310fc1ff4017b096113495881ad00b2046c9f581ad015a00e40978085256e005c6608a9319cd005e0d680ad010a005c3248d14815b612c05640b98fd200e2056c44d035a00e405695391a1102b6010817700b1029e1f4805b0d1a55ba04bccb12e6633c2047c97d111e25dc9ba803908ce1954010832907c209dc15683b50e2a20a41724059aad20162045c4630042035c2f685f502c61b1466389292f1d01660d68c068073019402c80ad2fe61e3c220808f007211a4053836300422b74003955b10a2022c356899527aa123c098926a811f02b402c953b0072029c1b181d515ba089a02cc059015a00e4053808f012e1bc449588ad0afe02e40108653126225743c98d6112524dc44e78ae48173612c05c4121885e06ca05cd569011e02e402c8039006a312c12d8059072200e40538eb70c92005c75240b9aad2023c05685f700b200e4053802118960e4433b898312661bc475240ad80b2048204bc0591d49023e02c818e8117016401c80a7004228fc0c38d6080b3023cbf9808f012e008402c808b0ca600e4053812d02de1e4c7d98add004202e40564171804219cc33b864b06b105be4bb897926e222b42bf8182825b025c01c80a70042022c02c811b011e019437b839d13d61e3cade926b07c21dac796408f812e022c01c80a7011e04b44e78170825b612c047c0970116194c01c80a7043a023c6c481791b45023e01c80a7012e194c01080590116023c3c98173023604b42fb816e825b00e405380970ca6008402c808b011e1e4c0b9811b108e084c33986770c5e156c42786f1089a4edc4958e79025a0c542378f2c82e73e040bc8f4c811f25dc4c19371126624dc3788f5280b30164bf980590c16023a0b8c0210ca605c43c9846102e63d341378d9c82e7008432981710f2626ca0b8c979130622b4499857f036d023e047808b012e00e4053802130521184637826f1835023ec25805982e2016456e80650f1e022c0ea80970ca600e40538363004206240b9857f02b622b48a089790ed61cf202cc03902e201943c7808b03aa025c23080a706c6008437b953b087e465c9e68c7d044e238c9d8946901b617dc2c189ef0dde17a492a89c900b240fc508895d245e19dca0a808e82e3022c04b8039014e05c410e81831396099e49981b6849b03f46c3421d88c20084325857f04de230447089f082e355a4032808b012e118401c80a70042238c4f789cb12661bc4637416f84b60e72045c09702de05c410e824d193e192c04597f31a3508760b88add0072029c04b816f02e2093410e834702e200e4053809702de093410e802100ca01bc23483630f1e110400393d5132a214c428848f24d61ab4098c82d2c2a04c444e424d8042000c0b8843d007108765fb843730520d8c386821d11824dc449b97f3181505c601c80a7012e087c11081710ca610bc0fd89cf1a3505c601c80a7012e087c11081711a2a1184010836482e305bc64f41138042044a0b7c039017a025c3298039014e0d8c0d68d0130960a6204bc16f15ba05bcbf98097023600e4053817102de0d8c0ea8065044e0084550824d04cb16f433b424d80ca09344bc41878882061c11a422788d210fc9e69197276221b20b7c227139e05ba113c16f012e046c03281710072029c3358227048200d47d98349154248043fa979b0ae1089e0b78097023600e4113803504b711341244227812e05c42fb8039014e019402f83d112da3e3a0b7c22702e2075401c80a706c60624032816f04af057c0ad8dac848301940108a3f0bee364c5078db8844f612c113423582be0902113c09702e200e405380651f0617f47c780650042156c33b898312661af47aa4097812e2b74010803902e2089c0ea80a706c6062411a815b228d08d60dd8227812e02f401c409780ca05c401c80a70042025c02f825b0d79025eab4822700ca00e463a844d012e092463e4097804200e405381710d7a24c44ae80652c7e273c04b422780ca05c401c80a70042089c11a857f115a24ac4bc86bd1eba26ec3c9423582fa01940b88039014e36b46c984530efe095a113d56900ca05c401c80a70fa6019463a8c8908a6068e324825682e3021401c80a700ca00841108ca70c9605c40d18d0b08a64edc6699361181a2b5c03781550357144469441a395ba05c603280850442329c01c80a706c6348c0c4816502df00848a3413d80ca00846448c23022705c4bea409995ba342a042c065035a347201cc0650042) (q (ReplayFast.packedGroup 6 0x846068cd32fe6127c2ad8d2e811f192c03280211f66011404780352b5e030c19d80aa818701940108c0d0df230da047c0650042194451f8c0d2b3e334a018c00d037500960068021004a194c04782211f66031c062842f01a6030c01840d387a22952062c00d004a08840c48653018e03140298021001a08ac8a340c5801a00e41a98c9a811f0094329800d00423ecc062808e818f3ecc110800d0042192c3398979115a15fcb7297d50e1a567c665408f801a023c4ca87bc811f023c01289950ca600843398979115a003401c80352b5e06bc231816e811f00940478fb3001a008432980c5815a030e32487c9305102b622b842f0ca600849f7408f804a194c0108221011e28fc0898c091a06567c02c8cca811f265402b405988820c8c01c4057801a3622012c00d00ca00840be8059085e015c11086c7011e0094456892b0c0a03a467e408f801a01940108d8508a21dfc127405780b210bc23d800d02fa0194010805704423ecc01a95af011e009445689790ce61954c0980ab997e372c1e88bb0811f019401094891a8d015e02c847b001a05f401c8065004204f4110801f194e06c402b8240803f01940108a3f003d01667d9804500a70d4c01c4045801a01940108d9318ea39a4acf8065137500967d98221001a05f4032857f0586303200fc1131a45005e1938038801b55a4c25801f001a11340638017008a009495b80210b823b5c00f800d026200e2022c01f0072019400b800d008a009495b80530bda17dc300839d1dee1994bce8129096e06042604053804a005c95b806518c23c4c029801f0072003402286c912da260c34f893322a61fd40df812480a7007c0068025002e4adc02985f70c020e7437b80fd1dc5014e00f805300b200340128017256e00e401080d30e0219dc4bd8117065202b202cc00d004a005c95b80390042315c37b8059073a170462a4053804a4adc06f401f804a005c95b80c3003e194c06284570042014c047898312665e3c01292b726ca391200fc053018a00e40328017001a011401292b7004219ac7898f070d9225b4324897713060f2434f893304c626fc727839d2f1e19442b9840b081a013c4a6852f003e3bdc2e285712ae2091a00fc2770e660abc13c80ab037e247c00f40c5801a009400b92b7018a17dc2fe839d0dee3b9a062c017256e0094006803908e6014c0ea802101a610fc8cb8701279a4ec4062946f047203c4acb40d3a56e0094772400db0960032013c021004d00360298017001a042c01292b7089a4efc3808de301a61fd41ce88850c1215d4267410b801a042c0968add0305042e0068025256e2b7462b400d801a4d940128017256e008477c8de30c9217f42808e44804f1924567400d804e008400b8653256e009477c8793002e4adc012897726ea3b940038de3001a030e2fe8ef8801b009400b92b7007200842318a071df23b5c324800c811f009400b92b700421e4c33b855b1e09014e0128ae8804f009400b92b700ca00e40108c611bda3bb47898f070ab61954097804f05f21e4c0478ee0804b612c01c8027038a0092022c10b2f4d00960298027089a09242268045002e030c378893112ba009c02985750042009451b93bf0cee1fd42f686b08187014c013844d0492009c032801700a6009402283d103aa030c07e898c80a70084022839d021a194400b86f112524dc494a880313d617dc0138039024e05cc0298f2c82e70f444b6805318c5049e0108045073a005c08686f112622574b1f8025146d0436022801707a2008407c97e72c7d030e0328e2f12da30da013d5690042005c0138653008a1bc4498895d0f26030c01292b703aa00e4709810d18f63e0401c801708e60084022865307a210bcad086f112524dc494a86f3126225743c9892f115624ac48287670ab63c9c5cf8127069a2014112815505e60de4367849d0fbd030e0108017004e194c02286f1126225743c9839d2c7e030c63d4027804e005c02283d1004a05cc01c8065256e0754010810d01f203a4498895d04c905ce0328e231c5e27a461b4027808a005c1e881d500ca00841ce853d0ca2009c0af8793046a25ec4c187db022e24cc0f68191024b005c01c86d702f203a695b80650042285a013c0651f3225b464440258042005c02283d1085e5744494803901d204940b98177004e18244b493e3065600920bbc021008a005c217865507a612ac794801702e6038c010804507a210bcae8892926e219540929295100656843b2845501d200e4a7180f12f4e25ac0c882830d8105ce0108045002e0f4421795d112524dc432a8125252a200cad0876501d224c44ae845529c603c44b5819107a612ac01c839d2ffa318c38787f52f363c82092c0e90042005c02283d1085e19544b5819107a612ac032812505023cbc304802701c6207ca6c93e303be08a2092c021002e01141e8842f0caa25ac0c883d3095601941ce8f2f0d4e00e207cc065154103a60108045002e0f4421795d112524dc432a80e9252a200cad0876508aa24c44ae879329c603c41e98039060e3c9a074c021002e195402283d1085e5744498895d0f2625ac0c883d30956019401c8f370d4e3e4a056c43f232e12349d8946902aa0f24bb0831e814f241402f4045815a011202fd79d081e5e6a022d84b02e6029c022811b089a017c0bb80c78492) (ReplayFast.packedGroup 6 0x1fd410f8a3f0afe180445689790cea026cbcd800e8137269c7a2409991820332047c02101ae216a02bc003004a007c2f6822100ae02343fa89f708ae192c329802115ae601c0aa8584811b192c010845704de00340c48fb3011a05948a3408d9812100c66540578442000c01c846d004a194c00f85ed001a02143fa8fb3011a00d440f857500ae1442046c5f70bea017c1528cfe810b00340108189048a451a02fc021180633141688d088007009400f800d0072008400180d700be01bc3fa8027193e18043788929010a0234a21979b1a750236010800d01ae051c64f4027804e3632037c00d1282023202fc01f0bee0232001c03908da007c2f6800d0006088401a881f006215d428887f500af5e6c2d48fff00aa53640c293e30c0500c600689410185009e64d85fd0c0209346c54003803e00342fb8c9f003e17bc2f6800d0042000c1f58d9d08961fd40478884804b007c010802701ae009402f803100de15fc2fe8601115a015c49583d1090d01be02f864b00ca00846858cfd1a52181449588ad2dca5f540aa85111a45017e0068065004236146c997b5194e0d3430283cb085e17dc300892b1b66029c6cd4025804200e4012803104fe17f4300805703c2017ca21828080bf008406b803900ca269c4c6405780ca3d747a580fd1ec500c601080d700ca17dc0fe85f5017e342c65f8d130fea11540f44027803e0194013803100ae15fc456892b01d23d5202bc01f004e00c43258065004208846858c0d0d8e3ecc5d88cd28063003403280211b0a364c1a6842f0c0a0f2c495890504425ed465385f70c0236cc02f8d9a804f007c0328021004a009c0ea8a3f0bfa180401a95af0062263407e8e228063019401086f90475009e03280270062088469495af197d00c6013801f00ca19442f785f51a3a007c012864b0bda00e4032802100060fac1938031036a03e433a8979115a5b940aa8207276e02cc7bb403180ca4edc7114027803e009411080650042342c19d8c0c804b003403282212f6a329c2fb86011b6603f46cd401f80ae192c0188653004219cc4bc88ad2faa15fc4bb8437041a211c013801f004a035c01c806f065e026422e834d29e6246c3b282b50d5e05d204ccadd19ed01be02b864b0062194c010867312f222b4b7281552faa15fc4c1893312ee4dc400f802501ae01bc95486051a061444682406f807200840e986530c9619cc4c1893301ae33c44d68cc280af00c4013801f004a00e49fb80ad0ca6211c010800d0072015c31780ab08ba0d342e083cd00c603142398109026e1dbc0c8806f085e1bc4ad083ad12521d9413697a3123501be3de857509761fd430485a880c700346cf4057815a0084329800d013219ca018c021004a00e403280310c96015c2bf88ad12f219cc3278b5115a9015e01280270042035c01c8065197e01bc2518d28804f009408d802700ae1954107803905ee0084325843700c619cc0b0815712ee25e405082c080af009401c93f7003e009c04680570de224a40069375140e35f2013c01f0caa008406b80650062192c21b80b700c619cc0aa815b12ee33f469193752cda06aa00fc02100720bdc012811b003e194c013820d0c9610dc339897712f222b42e596e502c2055c050857f130624cc0e98bb90042035c01c809b00de510c68289ad1999026e0108cb1135a026a050d375014102b601080d7001a00e4648806f09463282013c02715ba009401c800d015a031ca218d9e818f0094046801f001a015c37889291a7a02169b8944f100600e43299375010902b6012803900ca182c13880ad018b003469e40ad8042023400684ab1b11009e01c802517720314046801f0ca600940068039004e510c6c68457018d009e006808d015a015c21780271b3902b600f800d14fa02b469c40c7801a369c0d18d8c818b009401c8bb90042023400f800d154e02661338982811b008406b80c2803f00c421b864b0042009401c8065003e15fc0ad88ad00c625e433980c72886386a00fc099004a00c400f8039004210dc32580d700ca34a4a21808d197d02660128031003e008401c81d301ae019451f887d19a607f44c18cbf12662cfc04c401f804200e432580d700ca007c062857f115a25e433980c728862b52063c06513e9031601080d700ca348c69480b7288632fa061c00d193d02ae0068d7c80cf003406984fc808b048c1584025804a2b7405580450ca6003401082210186192c3398979130622b4499857f018a567c7d980670c0a330a062cc030c0a3002061c025139e011401280ab0442030c7d980c7018a00d43fa86092f36253a062c02113d60312063c00d1af6034c51040c58ca600340108c99020a019a061c00d004260a45fb8121183102ae0128add015601143298025001a008406280c30c9619cc4bc88ad0afe031c033813b139e1f72063c64b0ca600843398979115a15fc4c1893317f626b460140c3804a273c02280ab0186031400686530042015c22b8171130624cc378978f192503169db802481870034c1480ad183102ae0108003089600943fa888507d61874047d6610ea605140ff884100b31c9c2e84045804a2b7401880590442192c03280211f660114363808f1762334c3ea8e5a811f192c0328021181a1f546354059806201940108221011e01640558bef2fe62a82055c64b00ca))) (q (ReplayFast.packedGroup 6 0x1df20a3c0032d3904f60018c668277000c6274137800631ca09ac00310ed04c60018d82825f000c76e412d80063c72094c0031909049e0018d1e824b000c761412180063e5a089c0031bf104360018e048217000c61941098006341a083c0031c9504160018c5c8203000c67540ff80063c0a07ec0031dd103e60018cf881db000c65140e9800630fa072c0031cad037e0018e6481bb000c74440db8006363a06cc0031b6d035e0018d7481a7000c60f40d18006358a066c0031d55031e0018d18818b000c7b340c38006323205fc0031da102e60018c78816f10e449f40ad8b22136c0f540ab88665404bae40a5814a029e23a919a814b1a74ab540a1800631cc63383cb18b9027635480928137000c7c540998be2289204bc0031b41024e00180e4811f42340768000811b1d643d594b10d265482045c0190006003c1ce861525c231fa00cc00f073a1854970800f073a00640184085814a041c0428a4909da4caa042c4f9264501be0018fc280cf000c7b7400fa72a003a012c6210125003e012800e809f201c000401f88ae4da494a400f80063bf400785a1001a007c007806700de07d4027808502661c8411740858006088c0018c3318ce069c403957d126a1f6c4889567120a0fba037c00300ce003400f800f01b20c9c11180031866319c645834d0796069c4c44067801e019c02793bf07d6589c06d86ef013a06e44b1938080cf003c1938026803f003c180801e80cb000c77e406380063dfa02fc0031ced015e0018f2a801f003c1738057309600c202bc00f05ce005a01cc4532d1e59e2007d84b001e00e4029930f1d7e1134114847b2a6a464cc028ebc80a7000c75d4039889a003c23d8027045200e402988570cae015ca9a87432326017ca998bf5022a2a1c261911c80bf58e409a855317ea1a0a02bc039089a08a423d8c352a6654d45fa91930269014e007802700721134114847b2a6a4c3c8c9953317ea04544668005223900e6226822908f6014c01c9535232654cc5fa81351901014e226822908f603dca9a91932da500e6ab3844d045211ec10880392afa54d4987824a8073113412e8c828063000c111400f801e558401280278006088c00bc00318fd003e007984b26ca0d2442b81150f1e059c0de911c801f005c9b597f3001e0096ab2953080433e3c64185591ee5005e00b9365309631d47048eaf01ee0d2408a878f02da447200bd84b0d1e005a00fc0031f19005e001822318e5003e0018223191900367a88003a56e000a004c0ff02b1000e006860b001a4a640048653002e003c00680030072074c00f8439004a009c0108ee51df2115c0334027802e000c01385f71df5009e00780090ca600e4010800d03a6007c32580030ce6260c49989ad1dc9009601087f6803f000c7224017802e008400680d7000600e40fe84a319d1005e0018de300063bfc01280170006007c2fe8add1df1007e004801f0042003c006811b00060344722401f801a074c01c4017800600946f1800f0042000c37c8ee4801b003405c8026801b00340048003002e014c1ed801e801b00243298003001a35ac22b8003001a00c464b80270042005c6a4978f126225743c98562802f005c013403182d2009e0138add001e009c00180310442017c02980570ca6008420182d11dd5017e0328cef0c0217dc77b80fd1e1900c6007802700060084018865300a6567c02bd3b71c8604ec726405380063162018c64b00ca00846308f130ab6127c9db8e4e804f002432980030042003c013803118b63c141688fb31c8d00c600180210bfa08847d98ced01ba0b446604027801e00947d9864b00420024329867312f222b400189011872292c62d40258442000c672401f80063b92007c00d000635ba004c0651e02000e029801f0bda00e40108025000600c408d80d7001e115c1d3802700ae192c13780ab01421fd4288857502aa16a44618055079604dc0048cfa80af007c01280030062003c013802101ae00340378c9f0fea1804031979b1b29009e01c802103a6035c00685f70bde041464c8cf70fea022a007c039004200c406b8003004a194c00f800d004e192c21b83a700ae023c3fa805f0a225e6c0aa800f0201017e01080d71242070c7a240578042035c2fb81fd012d00c60018025003e008402b84570442017c01a8031011a019e4f285108063009400180570442003421786530072008406995a10eca00c43ac89d28063015c0128003003e0884217806712524dc4a278803126225740108653001a017c01a8fb30cd617b401887f50aea1444bcd85a91ffe0154a5485e7030a21ec2e180230ae21d1c0778675201a60a202fc221001a00e401085f7020a096464c8c01195e100c09d8cc3022233ea02bc003004a194c00f802100ae192c11080850fea02647d980350fce5e6c02f86011cba3d241688c6c813300842fb8cf11806117440389cf109e58ea02bc00d0442009e64d85f7004d000e012801f00720084001864b00ae046c06b81d30136115c13780a7074e1fd404580ab2886002468d408b8c96008422b826f01ae16cc0fe808b03d2155a045c64b0042115c13781630132022a004c64b0042115c1378009196902ae325802108ae09bc06b8d16814f026c00180250143008422b80d702f62b5a04dc0390042015c001864b004a194c00f808f074e) (q (ReplayFast.packedGroup 6 0x25c89f913d225e44dc365806c812f0604076810102ca049a00dc79500ba000c049802f0e1204cc7d9875906061eac3f580290e7e0fa42a688430036207c020406f8f2a017400183e910890176017868500ba1ecc032c8351099017602e87aa80c705ec8df91b309b246e202ec6170c3e00bc02e87b700c64e24028919c80c71edca59405d805e1fac3f9883729324adc02e87cb14a2222a017c795005e015e2b38002805f159c0174039877e0f04528873f137100be34587bb25221eac3f587f30fb61ed4a9a89992c661ee404981932dd6106420b841d07d200bc41583bf07822944a22873f0c8e172433481b50c4d00be421881f006a019c03280970132018a006c7f50c2e05c2001c09b00060034b80802f309603b2017d7f3021203e408083cb085e114423f892b115a5f544e78126801b026cbf9984b0f5600bc3ed92b7001a018c02b80971c1a0192017c3fd0e5e4b52001c09b005e0284049800302164adc04981d530962874061884701a604dc09e8451079e04141a6803900de1f9c0948175017d01be0498137027a0f3c0ea803514a60684403806f230100e6049810503aa28740618137079e031401a81a1100e01bc01c9180818b0d3410680930b461f9c09d8129062a02fe0ce8f3280df000441687aa800702fc050802f01364adc06280cd0006035c09783cf08a202ac4e780fe8007026c0668003022604c407280cf02f2055c42e81468007026c066806f139e000a037c34d08a24adc03780dd1511033695b812d01be036c07e8435019e056c10d88c5120e037440940c5818a0ce406640c5a56e031406b812f079e1144055874101fd031695b833903aa4edc0c480c4819b1d6c22592b7025a043406d80fd069a0444066845901a2094c17682b5120661ac40940d1869a0f3421b966705e204aa062c003226102fec25809a81435fcc04d405f8126005a017c09b2fe6024c01780568073075410c815b01cd00be04d80fb309600bc19392b70072017c05080c501fa036cb86815b086a033c47e40a1a56e0f3c03797e3125224ac24a9375115a00d4b8687e701b2054c090405f80be041a01cc13701d2041405081f301a500be95b984b01f6116c01c87e7005e03f406b80ff079e02aa017c1d503120664116800322461fb439790db017e196cb86828b005e233c40185ed115a20ec06887db01ee0f1c09b40398332116c0ea822d006a0734b2088d11226060c87096bf2ed206148918039075e056c06c403981fa035c1348105079e10cc01c4183817e0ebc13480f7020902fe06180f7017d03ee0cc81d5045a0a7495b984b01f606240e691230303000c03241198232060c0c0818f20d505ee0bd84eb09be46c20d9c19b034237ca0d8c1cd059e37c489141af8f421e9c3d49209240e4e4c90241ada5f61e6c97e41ab848a08ac6b541779dfe056c0bb4125a6124c4426d905681a309a406897d50249068e3af83aa833b61ac0744195a392422c0eb9178831f060c26f907c830704640c084f509ba41b20c0c4f909ee2aca08cc119214613ec272933482fb143ca92416d82da1ba44f9901e82f746fc8dd84d5236904fe09f817b03ae07948c3417ba072076c810416d8dd205b427684d520d905b683084e12639059e0b3816d1d5d05e6219823080ef09dc23697b700ee580a0bbceff02be36aa0bac3cb069a04e43268971050902be1f582732cc21aac40e80af057105ce9d1806682c31e3c3c0920882b315a4a6340ad8c46211203bc0f1032222e41de841904ea0c3202fcd4f00ee017c0568dc902b205843fa817193321a142a0983882c3353c02f8077015a37240ac815b06c607540c48e8122765f542f985ff11823a14737937502c23964b8694ff1d1905860e88e8d2f6e0644a6c813f0a1619fa0acc4370bda183430b8e851d02066c71684cd1cb20f444ca8e66815b353c05686870bda183430b8dc51b86289406ec7db0f5502b605686170d0d02b66a7836303aa0624739815b0ada1934bea88c1118a4dd44b0811712b603740b081d102e244ec306817302b219640cd8573015a16fa0acc3632fe60fa473183d102b105ce73889251cd905c62b685ff1cd50376bea88c126ea19340cc93d30c56193c06e416183aa39442ff913b0c1a07349628e5480ef017c330807701bb17b434040779a9e05840b880dd14b6056c0ea807707a205cc899407780ee399a0b9c6610d06183441b83e92c2a213420b8539130103760b881611a9e056c06e97f301be0f4489988370f5505c60b0836303aa062430b805e82c3353c0ad836303aa44ec0c481f91a9e056c89d80dd06c607544e781888257056c1cd8160818304ac454821a80a70ca402980bb86520d040608dd3296e0d0c19483410176238ca5b8c5308824fe462387fb256a31f205dc329068252dc1a1878f2ab62454220817302e202ec6af8211279a465c171854527f21a140a58683085619742458a95001e4adc4158ebf1d2e335c74883cd074902eea5b8ebf019e556c3a889150db60fe495b87f51d223adcbea88c1118e4dd445597b7032205d475880bb0c3e25240a293c682eb1564235812b19ae020c311820882e70cd41948e3681831984060965482e30ca41a18ebc82df098481081e3224505a69f88aa482c7066c0d08dfa82c30d340ad950882b3075410c8d248007000c6d441578006) (ReplayFast.packedGroup 6 0x231c44788f70be615cc2ca8433007a05b43a18149066e046c1e8859f080a5cac0f78409080e114c22b8197033e00dc09c8243012a0b6c06489390a1a22544e6960f026a042c3d6876528fe0cac4a540959b9636ec04a8dbe82db193408f884d10a61f6c216958112be232cbad416ba6fe024a087c75f0972043c3ff86d50dcd047e049815d0c46047a0b0c3691b69047e0b080930ad205bc195816d066e55a40a3816b2e5a24a49b895570036047a0b7c0930ad205b4438801b1a3505b6a638d1c82d7052465a4161868234020afc149068238020aec3670125056e081810b20ed0566006809282af055c0ac80ef01f641fa0acd06f01ba4cea0abd08526a203e499f4153a08a48cc072924082934e8c049414788660bea0a2ce1302ba057c69a413da07203bc81a4109a076042481c40bd817a04f491580df247104f608180e9244904ee909921101c64862075d3152612038c98840c7a84a20f205ed235244e038c922405380a6031a02dc857008b347402280c700b305fc32f8b45006202f40e8805914e632d202cc89f006207440e6974a808b347406384770cce5cf411e88e90062074424b94c729fe505c0e789811de64e8c8cd89d5062605440a78533008900ee19083e90706034c13b805b01d6016401d40459066011209bc1cd0111014e00d844114b652dc94c953928c61e3c0298d1b022a227c51e90fa82671d4442640038f2a000a098c08d00ce185c25e4109821240ca097d03501c240ca007c00f073904b6922810b244d04ae07e92588253004425e4127aa4a2e340a04111a49e48cc08180df02224982092d21d207e07748c541218c2e187ca8f411f8b8e346a08cc00f0c1e0e72089c04f20410446c179240821f1d7c371884c821b043491c925101c248aa086c10d01de0424912410da46e038c914401989e20062085c4f3003104262778018820f156400c410589da0062081c4eb0031040627b801881ff17e400c40fd8be2006207dc4e7003103e6272801881df138c00c40ed89c20062074c4df0031039e26e801881cb136c00c40e389b20062070c4d70031037e26a801881bb13ec00c40db89f2006206cc8711359035e1fe837281a71acc08140d18bb219b2066c011023d03161e781f2817b52dc01a4031a56a005e0498017003600c2047c2a721d5017e02f8bf50d0102260479328810f185c33d911280ff0524399807f03e20fe403197d10ffa5dea03fc61f00fe1584046407f8292021c03f884307f60f941f88063039207e40c44063817a4ad4bab81cc809f022400c404da79a01342a2955a809b1a1433f80c514d60e649e680e3232e013405e82eb073a0734a418617196a00641cc81a7009e2a642e7882f097a018a062d75719e9030e97781ad25de1e7c3d292fe817f4adc0c440bb80e25c8ca2381ca81734ad4049409981320062002c00503362272042c0850a5a0062050c2571af1027e00c85e52465017e018805e813707540d54099824a561c82984e1260d025e1ef81f7072502362958119003101be391801880db4a8404940678a4e05b400c40579406006600c8f4300ce296c033806d00ae4adc037844115ba06249fc92b5036101be686806dafe601b4a4f80bb06520d0498782e70f021e3c08a90fb132631da036c09301725fcc018405daaca1a0a02bc05d00ae54ec05c80312fe6015a02ec05705d65d5c79092b5152a3dcc40380012aca1a14415957c80af3d0c00cc0670032056402b401980323dcc03394ff00ce01b40e88f2100de4adc3118395011a0f3c30b805d0f2a11ec7d9868f069206241679154811b114c036805d0f2a11ec6718fb3050a0f2c1a68349198e24ac7f68fef1b6901be02e8eb080db01bc6ca843300ce015c0e88f2100da11ec04694ff0c2e18343118f75006a00f4688408daa86019a037c0570d1e019a036c0191ee6019c9bf806700ae006c03680570036019c0e88f2100de038498793a31cde3444707843104d501be02b801b1eea019c0e88f211b2a10cc01e809d1a2101b67bc860d29fd017600c817f1ee5015e7b9801980ae00646ca806d125622b47d9805d00ce31dc735964b001a3daa036c43310e25de200cd36500da0064735406d9c1601743ca806726ca215c23d83a300d9006622b8871011a5e3c494937126ea017400c865b2e623434b86967704665944aab8eb100de3c82046c05d18ed01be0788a8480db0d240b0405d80da0174219805702e639ac705865b03f6074c758406d80ae05cc22b8871013a5e3c494937500ce15a40338d0d1c16590433f8f6c80bb55a46ca405780363dc201ec1a1079e2a2a00dc01b00471e54011805680730984128816e8037006c3ac96d4805f077c0c340238eb2008c00d83032dd6106420b841b21820fa401481452e31008e3f5884c80371cbc3ca805d0006008c1f5801b0c4a1efc01787590f962664049833906061eacb75816b2c0e02343f58419082e00e2011c05d0f2a000c2c78759133254d404b818900360c0c3d596eb02d61fac41b8419082e000489e913f077e1bb43618a510e2e1cd414d401b80ba00bc00d879500060fa4421881f27ba419c033401b80ba024c017801b10961e5400189f70a461d64a9a852b0f960a44269858f00de3eccb75957b0832105c1f4809f016611f41de8189103e1c1c087873f0a9a2744077803d0046)))) (q (q (ReplayFast.packedGroup 6 0x5f43898006822f04c40b0943729461a9435094d5107a056441340f787ae4fe2009c141217200cc009802b08ca5a42035c11701ee06d44aa803100d6006c53b406b836203dc0c988cd08c6058443897331d2e06f444f800f07d6357c51684331252007c9ba806b100659aca7e8191011106f6438892509564dd4748892926ba28b46af41b595ba045a0d8c44518f9045e37e8e1281d303a408b41ab805607341dd9389107903a6074915703ae078c07691ac81d3045c0da915703b240a40749024822f045c0d5916301da45aa068c6471372034441e41ab822e06fc06d9160830f061c0d5409b8362026c08580db2365009e013902281f703ec0de81c701da422a07dd34d266e03ec83d41c781d206f20dad05720aa03a482c40eb838e03aa093c08d006e049c0da80df02064b9a0e3c1c701be040c98941c9a422037c90941c7a61603a49834095812a1c320e2c0231a3601140e1c8710383014c6804129a7ea1324350812883734fd4264801d2b81061e0c380e9020645620c3d16301be457208bc1172031029e05387888243023401b81212401049e0468037035e4bb2090c08d006e05740988127038247f402ec08d02ba06e402e8121030e12f20e0c03701be47fa0c3c08d030e1524370884c837f03ec0749018837b4d0406d907082134a0404440dda27a44dc07191348033042400c810b01ba48a2053c185014e25120ddd03b24a203e491c41b982c201ea0dbd15d01b640520dad2d925ba03a496b41ab835645aa0d8d0272046040c814415ba10e056c83141afa5c6038c96c41ad805650a200cc10924a20064915413d827a037407d923683574584071915a834f4fe4232936e833f438c105419d92de097a0a3c1472ef102b610b93aa802f02b400b41218242005a0cbd2e1002d01fe03f801680c7018c00b404d809a005a05dc0bb002d021e0438016801b003400b4193a6fe005a0c7c51d002d061e8488016804b009400b40a5814a005a053c0a7002d0616500801683070e5400b418183a2005a0bfc8a7002d05ee11f801682f34e5c00b4175a18a005a034c069002d05ce48b801682e354c400b416facaa005a0b6d4ff002d05aea05801682d353b400b41599232005a0a1c65d002d050633d80168263183400b40c38cbe005a058c661002d02362b48016810b158400b407b8d0a005a036c683002d016e340801680b319f400b40418c46005a005cd1b00b6002cab48c9e801704c49fb813100da32d400b80370ad201640208d1d026229c47d982191a02005c231865b028e332406c8159125206449ba93712aae27e4005885f0eca4f8c13d807b1006030c0d1865d0bd5010600b861f00b202c4020407b924e29b202cc0170ad21a1400b80590ad200dc90492010f42483a02cc0170f2a01ec0368569002e1bfc30f861700b205243c493f12f8a1cfcbe3407b80b604c2020c0170ad200dc0a18141011a54a4042807b0cba151c02080c282c3185c00b414b8dfe532c33c878c82931bfc0b44131802e291c3ca878f0ad200dc92481af24d5046e08d813120f2040c8444131821604149a5411ba65e419406d93268233187c00b40e1a36646e407191be80af14a402b40a381c240e491b80e52451017601b80a30291009e06f902480074adc08d80030686009c08c93bf2a6a151434289952ace10fc428814b0b4a017432e863b0ea256ec36d818b0c3e048c9fa94dd0261000e21f811b092211940b08003004d058621f849310a220dc2c4415fa3461ea48d3415988aa2b1c119414980a2050a0a2d7bd29b904e68c2918901c6460a097d73913b5007e32b801e823f48b492d80e324750386097801901f24892062d2e925be038497b40b9805642e2055d2c925960384967409390b2233201bc1592ad202e401b83370272051c1a28145256e031422a8f7d017200dc08f833701265d6c32680ab115a167c1e7892b1dfe392476d80d903a23c32062d2b7028a04e405c8037023e052419b80931c2637146f3864d018a167c6fb81d10a3d051605c80371b3d04e601b834101723d3a09ad033020640ea08bd01b01d2405a087d139227a036c80740c9821e0324082810320b1043e984905702164c52064d05301b64c2a04dd1bf020a46d201bc345256e00da04ac839038100de0ac80c9012a55a4049811f006e0d0419b809b026a17b430f832b021e15cc23188470336196410789251f7e233c4688959022e22340f585bf01ca1644281864d1a9e35ac0b08d5c826b55a404a80c910ae0cac1a0811f013607540c4810f0be6059c3c79174821f0d047a640c9812a16ccab48093023e00dc0cd81d502920d04064810f03a205ac0e68189013644941ca94fe821f02541a08f54819300dc32c9569012a03241a08f55023e0f341a0809303a205ac6bd8f19065619345838e948193047c1a08337012635ac7218eed087207440b58ed51dce4f4ca20975a812b55a401b811f066e024cc088147119e4dd424a88ad12520f3c1e8972d1dfe21c404a811f012607440b58d692eb63b6204ac3d1079207546bc86c72eb63c1c30b810f0fea26643a8851a806f00dcab481491a7900de95b8036807b03948dc403782be05240ac8e130432047c0a28337012610ccbae803d115a24ac01b8eff1b7a377c06c81d11bd900de049864d023e5d74462895b2b021f6c4288419022e) (q (ReplayFast.packedGroup 6 0x36c9198075208900060208045001604c40298035000a20cc000880707d233d2003c005106e21340b0813102320504003800527ea004426486a1097a06e441c8539009e191a003c005106600040468131000e004c15183f9006a2e048bf4013800a20dc41c811900de15044264007811a001441c8119026201040b0800700de004c0a08a53039a12f4109805c80270fa40024007800a046409883e90065001608c8131008205840028007004e023401180130052013c00e85390a6600e4037809f023e051406e803f00e200cc85c80150056012405d88a5007609dc04b88df03ce5f9401e81770f461e6492e403f82c2010408c8029004e02340098007007201bc0a2803e8073009c0988119000e004c027801d0a7600a4002808d006a008c0208161137a05f47d193f5171a4f74bde83c3000200e402880451a3629c4030404f9fb23f34071810b1fa605f47d0401d8026009c0a08119026205843238095003a06e401fd2b70052004c0138023000e001408c804102c204ec04f80dd03ce034401e4029aaca009a00ec0270282191c009813102c2031a009c01d005204c408c982f000e004c91e922f01ca40fa009c027105e007403680130052061408c8005011a008c02081c511c6013c033902e803b00740098027011a046402088a502d200740098027011a04640988041007d01b600e801302620464013982f105e00140468035000e0104000815300f200fe452803f0175007641781310232009cc178005011a00d40038041000200740a980b900f10076013882f000a00a40c2801300020234011801d00cf3ecc1a4401d822a43ac0499208802720bc01481310232009cc178835028202340038041003a0d7c0698067255a01b40a980410232009c0468029004600740a08131106a20bc1af80d300ce4ab4036982f000a001c0b092b700ca55f40098039007a079a036c2a7052e259418c4067839a05ec0e7401d905e00a40988119004e60bc41a8005008200740338539109900760988119004e60bc011808d000e001402081610c82190ca228581010e005400e80b50072011468d8a7102a5019e0a0808d0c8e02b41098423042a10a403e93a72f52072a014c6ff105e20d40138023109a04cc05381a2804f001402080271a0204c40208027000e0464088801b0079009e0988027008200a40c781cc807f02c41098151029e5b0c091402980ce20bc41a872b0e4e00a420a863b00d900a60338835026600a2013c1310232019cc17882f000e001404c8035004e03ec0e48ad8804f001c03380270232010404c872f105e1cac052814902c24adc04d829707860a840028131006a60bc41a80c9007e07640d080e101be45842dd916c81bf037c797916522d221648b340c981d2019a052c0a50296061204dc18b29b9026608c8120804f04c408c8067305e001c04d8099004e07740ec9157202e037c80a409b80ce20d40324067800e046408b80671f46026c06481190262001c08b8041008a215c03389bd27ba046c1e18a6e822f001c08c813102fa02f2064c0c903ba04d481b411382c63cec0cc8e26818f021c0a6954f018d03ee8d791ad01be46aa074c8352af9038607085bb260e07648ac40e1a61a07648af40d183b204e204ac1410262058406840658082058495b957d031100f602288711a35001e003854100ca00f203cc2c9231d00f60038141007a04c40b085370c8e038400a85812a9e1f4441e405d8d4a14dc03c4007831e001a028c045100e3002003c1610232171400d8041000a0174003811902c21b9409880e100a2012c02a802b2eda40346408c6f01d2025489b900f01da44e2074c119008203ec07488710089038608c816101c1017608c805c81c3547c9c4884c807b00f402094bb0232058437281310426073420e8427071a3ed47d78fbb13c63f1a03ec08d006a3ed44858fd2807b0854109811902c21b940988041007a00ac15581cb2f8a01f201ec41d0846109cc2983c0800f04c40b081190251001608c813102c200f409481172536001c08980050232038404d4117807a04c408c982e81c300f494d800702260014020813100a604640b08915256e20d406481d903ba03848ab80f7a02a040c80d40e183164fd201ed29b000e001407080f700cd009e01391b3007a409a013c02701da04148d840e181c203de41a891481c304640b086e52536001c0898005008204c402980e900aa438c25e883d01c25d5cba68a9881c30624a25843b06ad00fe07080f7238244ac8d991d523861f342c6803e81ef03ac06f912681c346e40759128800f124c07b81190082044c002813100a605841a18329054e4adc003811702fa038207bc11301ed03ae0bb81070e1903860c4818701d605dc38681d9020e038207bc493052203da089c041000a04c403680b1014326540e6406984ae289c0504013a26a44dc072900e800b124c1948041000a0584098811900263e8c249808d00d20a1c149883d022606ac9c4976f02dd044e08c806e80d301040028161026204640098fa30282023403481cd034e20bc157817300dd01a6109816f08d2371cb7689810c8e553c0d34013892602341948012800b5f64002882b1229001e8cb843f031604ba002c0692a7e0234020813100a604640bf80070f1e0494002811311c5001ea9f817f0f1e124c09882a70522) (ReplayFast.packedGroup 6 0x5606183831e5d002e0118143000a003c0618da50013008c0a18005001e006c01a800918de32044389733001624a406c80151a9e4dcc60b401580460024637801b190221c4016800b800a118c32780308013118c002864f0016005400480331459002601180150016050c01a973308c60014007864f1afa0024019c92900634dd411980178322005a004c0230286003cb968147085e00246b740198ae6118c423820f145a10cc326892912564de4959938f26ea253445680f501e6555c11996e90ece069406586a2802b008c0058143006a5ccc78b80191e9a008c0a18005001e36241f592b71dca0054bea40198016008c0a180352e66006478b402b810a1d2a00cc28f0009002e0118143000a003c00d80350016368c7a992b71dfe298479680192faa0a3c7c0401980460014005801b028600d47a992b71dfe298479683eb002b23049ba8076801721c4005899900563d32005c0230286001400788711b12006472f80cf000218ec0158f4d0fea16b42d48015006600c42a080430a8e002a019c7f52db60012015c0230286001400788711b12006472f92b71dca00d4b258e2d11823c5c9ba83eb00ed006601192b71dca050c002800f1b12000401a8273276e4ea4b3098630ea63d343ed8a251c5a03f478b8725057100460b390fa800b00040a180b1000e006c0428011003200140514019800e050c05880850036004401e8541003220a442640198046001c2a081430162021400d8011007a1b640008035011200ac00c4011802200040a187e5305e210a018c8450023000403d8049002200cc01882a3006d00ce0008011009200cc0008049002200fc1fe83f90076065c00d803c807705e40119851009600ea01fc023007e00c41fe88a4807f00c401f800105460a54027911a807f006c000804d007e0ff415180451a36215c3c78a4725ed00fe011804d00360044024800100ae0ff40228d1b17fa215c2a08543209a5044523815721aa00fc08e9120809b0fe400d8049000200c414f82a300a2014c2a08543009a02a471e92f30f464bd2029c011009200ea028c0010092004401883e907e60a8c0b6804f0076008c0ea801b0096150405a971f00e23ab477f8e9f1da605a421789e71bb5013e00d800100bd01362a082ee806300440248001006500664cc84bc802300640188049000213249fa93dd0d42004441d87f50979006601880490002549400c404987fa00c401183e907f220c40008035305e04dc05880478002016a021d82f02860162020c01300a50016002803b05520a9c249400582ba06b401a80890082011442b803b02ba1c9c01a8043052e0a9c4018827134a259400280c48087057401d8297055206b4021404182ba06b401d829705520104021c3c307ae57b2020c15d006a03fc01d829705420aa415381cd234a057401a80ff145e473405592e525b64af436883d10086067201fd0810f2e41f201ec00102ba00d401d803f0a82010401e804b00aa00ac09f404182ba00d468d805b018634740e1812b1a2900fe000815d006a00ec02d84bb0a82150c061803d1a363ecc68e95350382327c6038cc910e2020201ec0ff02ba494492c9253027a1e8c70c80b5033601c48c3403b8002043201cc915006900560f88014802f00541fe80010411005600a801701624ab200bc0b3000200e40189525013a022c00a801b00b6030c1fe92b7001a08140238017031a0a9c14b962728721c7c18c4039813a004c00080312a4a022401a4015813a00c4000803907ce08140098035016600ec1e28017007206040b58297002900e60008013006a0ff401c803b8212210a01cc0b300020ff4102816d078a01cc0ba8015002f04348718016802b006c3c7811500260a9c04791e5119a29dcc028954802700040b88015293e00c4aad8541054e02cc009401587f600e401d8031002900e61fd8038807700ec01e83fb107e082c104807f21c6028a01ec829122900ee01d850902e100ee3818031301a035201cc20b00fe082201bd1ff01de4812019c13d037500be0178add1f0500be01789951e5d00be01798031c3500be0178da51c5a06a2017c00100f602342d9800f02ea013403197572d0a00a60d988ba804f55a41ce40238002057200ec63f07720edc2154015908621149ee819f00ad004ea92810c8017002c00990cf01f24022009c10101ce401a005d0d321a203b48054007800201ea002cd1b008a171c18c8d01064200f400f84311991000600d8007000a20dc41c8119026201040b08001122a4adc0c1884d00ca55f4005951f0dba50dc00a81e702ee004c1f48a5311b621c403440158dba50dc0874013800a20dcabe8065256e001c41c8119008205840bb80eb003a00dc0c780db03ae004c0af81948017001441b957d00ca4adc000800710720464098804102c2002c00a817d030e049c0754015802a03dc00ec17701d600dc82540158106041406d81b701d600dc96e400b800a001c41c8119025a00140008007107204640988161002a002c05e4015800a20dcabe806503064adc48a8007107204640208161002a0a8c0c78023003a4bb2011c013000a20dcabe8065256e001c4198839023204c40b08177030e44ac4de802f022500763ce81af2a1a4bc200ac15b20ba40640f381770b1a21c412b8f068027001409880410abd002e92792610206))) (q (ReplayFast.packedGroup 4 0x8c0a180350012001400d80b1001629dc08a800121ea009407e800d1f01002e01180150016006c06180090f1e02c408a801710e2178400840178046005400580090286001400780350162193cb988ea51abe0064219806b26f10056011800b01860024002801b18de32044718871002e5b82005cfb3004602c40618009119a006c15f40098046030c0048c830046050c00280c30012000401a8f55256e3c040488f2f07d6002c15e844b04e602bc00e8b288017008c00480c31eaa001400d8143006a4adc78080911e5e09dc005802101660052005c0230012030c7aa80050286003c73d84551b4a033c3278a57004603cc07a80090016030c7aa8005028600d495b8f0101223cbc015800f1b4a39ec06784551776083c327828f1f0615cc326964b157a230446388cb08260aec9ba88f70c7208cc16c8531034a095428b402b8046030c0a18005001e369473d80cf00363e3c7aa92b71e0210cc01a87430f4e26644268f830fb605945128277018203f404180158002050c31e8085019a177406b400b8186002400d8f8f0186002400584551ea9002e06180091eaa008c00480c31906008c0058433028600140618009000200d43278a2d26f224a4495892f01e24dd445688ab2cda08cc0c880151cf6033cb2580b71f06055401581070b99) (q (ReplayFast.packedGroup 3 0x193c70a80291b3e3ca42318233119e241495b88131df500060a18005002602c40508001132a0012000c0230006001402080b1143600048c385f315ba31ea001c00515ba00140058143002602c40508005000e000c0a08041002602fca43400b87f20012004c143000a030c0178f88800b008c0048143000a003c0588d3d001202c47008023001600240028143006a02c4219800d07d60044bbc801f1256200c45692b72d4608046f14011818602c40048e1a801b10cc00580090162030c570892926e2386c0118009028600d405892a91be5002e004801b0162386405880090186002c4388e1a801700240588e008013) (ReplayFast.packedGroup 0 0x47000a11049fc80230286000401c87db004e002400280410162)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38622 : (runProg 6 (evenMask 217) (s38622,get4 s38622 0) p38622).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6511 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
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
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h39 h80 h84 h102 h103 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s38622 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u126 Z2991 126),(R Z6651 u128 128),(R u1 Z3 1)⟩,⟨(R Z612 u80 80),Z4028,(R (R (R Z7426 u16 16) u24 24) u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1470 29),Z4739,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2260,(R (R Z5260 u39 39) u103 103),Z2260,Z2260⟩⟩,⟨⟨(R u65 Z130 65),Z3321,Z6865,(R u65 Z130 65)⟩,⟨(R u84 Z972 84),Z4176,(R Z7502 u24 24),(R u84 Z972 84)⟩,⟨(R Z1628 u24 24),(R (R Z4879 u39 39) u103 103),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R (R Z2484 u80 80) u110 110) u128 128),Z5490,(R (R (R Z2484 u80 80) u110 110) u128 128),(R (R (R Z2484 u80 80) u110 110) u128 128)⟩⟩,⟨⟨Z328,Z3542,(R (R (R Z7081 u16 16) u80 80) u128 128),Z328⟩,⟨(R Z1171 u24 24),Z4408,(R (R Z7684 u24 24) u128 128),(R Z1171 u24 24)⟩,⟨Z1846,(R (R Z5004 u39 39) u103 103),Z1846,Z1846⟩,⟨(R u113 Z2603 113),(R (R Z5631 u39 39) u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z503,Z3763,(R (R Z7296 u16 16) u80 80),Z503⟩,⟨Z1343,Z4552,Z1343,Z1343⟩,⟨Z2133,Z5132,Z2133,Z2133⟩,⟨Z2820,(R (R Z5819 u39 39) u103 103),Z2820,Z2820⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3037,(R (R Z6764 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z696,Z4064,(R (R Z7442 u16 16) u80 80),Z696⟩,⟨(R u93 Z1490 93),Z4764,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2286,Z5294,Z2286,Z2286⟩⟩,⟨⟨Z178,Z3382,(R (R Z6937 u16 16) u80 80),Z178⟩,⟨(R u84 Z1031 84),(R (R Z4222 u39 39) u103 103),Z7528,(R u84 Z1031 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4915,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2506 113),Z5531,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z360,Z3594,Z7154,Z360⟩,⟨(R u84 Z1228 84),Z4443,(R Z7740 u128 128),(R u84 Z1228 84)⟩,⟨Z1863,Z5038,Z1863,Z1863⟩,⟨(R u124 Z2659 124),(R (R Z5664 u39 39) u103 103),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z522,Z3825,(R Z7332 u24 24),Z522⟩,⟨Z1369,(R (R Z4622 u39 39) u103 103),Z1369,Z1369⟩,⟨Z2176,(R (R Z5167 u39 39) u103 103),Z2176,Z2176⟩,⟨Z2848,(R (R Z5970 u16 16) u80 80),Z2848,Z2848⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z3102 124),(R (R Z6790 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z776,Z4095,(R (R (R Z7460 u16 16) u80 80) u128 128),Z776⟩,⟨(R u126 (R u93 Z1530 93) 126),Z4809,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2322 109),Z5431,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3451,Z6956,(R u65 Z233 65)⟩,⟨(R u93 Z1077 93),Z4314,(R Z7596 u128 128),(R u93 Z1077 93)⟩,⟨(R Z1788 u39 39),Z4953,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2522,Z5566,Z2522,Z2522⟩⟩,⟨⟨(R Z404 u80 80),Z3644,(R (R Z7198 u16 16) u80 80),(R Z404 u80 80)⟩,⟨(R u84 Z1244 84),Z4486,(R Z7786 u128 128),(R u84 Z1244 84)⟩,⟨(R u102 Z1962 102),Z5067,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2731 u125 125),Z5701,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z551,Z3881,Z7374,Z551⟩,⟨Z1409,(R (R Z4648 u39 39) u103 103),Z1409,Z1409⟩,⟨Z2212,(R (R Z5214 u39 39) u103 103),Z2212,Z2212⟩,⟨Z2885,(R (R (R Z6302 u16 16) u24 24) u80 80),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3235,Z6842,(R u1 Z92 1)⟩,⟨(R u84 Z920 84),Z4140,(R (R (R Z7478 u16 16) u80 80) u128 128),(R u84 Z920 84)⟩,⟨(R u29 Z1568 29),Z4837,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2412 109),Z5457,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z287,Z3495,(R (R Z7053 u16 16) u80 80),Z287⟩,⟨Z1125,Z4354,(R (R Z7651 u24 24) u128 128),Z1125⟩,⟨Z1825,Z4980,Z1825,Z1825⟩,⟨(R u113 Z2556 113),Z5597,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z476,Z3716,Z7257,Z476⟩,⟨Z1304,(R (R Z4523 u39 39) u103 103),Z1304,Z1304⟩,⟨(R u102 Z2067 102),Z5108,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u126 Z2778 126),Z5739,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z575,Z3992,(R (R Z7409 u16 16) u80 80),Z575⟩,⟨(R u84 Z1444 84),Z4679,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2236,Z5236,Z2236,Z2236⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z6342 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3020 u60 60),Z6723,(R u1 Z11 1)⟩,⟨(R Z616 u80 80),Z4035,(R (R (R Z7430 u16 16) u24 24) u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1474 29),Z4744,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 Z2271 124),Z5267,(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨Z159,Z3327,Z6872,Z159⟩,⟨(R u84 Z1016 84),Z4198,(R Z7509 u24 24),(R u84 Z1016 84)⟩,⟨(R (R Z1632 u16 16) u24 24),Z4888,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u49 Z2491 49),Z5499,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z334,Z3568,Z7085,Z334⟩,⟨Z1177,Z4422,Z7689,Z1177⟩,⟨Z1850,Z5008,Z1850,Z1850⟩,⟨(R u113 Z2613 113),Z5638,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z508,Z3773,(R (R Z7301 u16 16) u80 80),Z508⟩,⟨Z1352,(R (R Z4560 u39 39) u103 103),Z1352,Z1352⟩,⟨Z2151,(R (R Z5140 u39 39) u103 103),Z2151,Z2151⟩,⟨(R Z2834 u103 103),(R (R Z5827 u39 39) u103 103),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3080 124),Z6773,(R u65 Z31 65)⟩,⟨(R (R Z721 u80 80) u110 110),Z4072,(R (R Z7446 u16 16) u80 80),(R (R Z721 u80 80) u110 110)⟩,⟨(R u93 Z1496 93),Z4771,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2297 45),Z5302,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z182,Z3393,(R (R Z6943 u16 16) u80 80),Z182⟩,⟨(R u84 Z1035 84),Z4228,Z7533,(R u84 Z1035 84)⟩,⟨Z1732,Z4922,Z1732,Z1732⟩,⟨(R u113 Z2510 113),Z5536,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3614,Z7179,(R (R Z378 u16 16) u24 24)⟩,⟨(R u84 Z1232 84),Z4452,(R Z7747 u128 128),(R u84 Z1232 84)⟩,⟨Z1868,Z5046,Z1868,Z1868⟩,⟨(R u124 Z2668 124),(R (R Z5681 u39 39) u103 103),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z533,Z3842,(R (R Z7342 u24 24) u128 128),Z533⟩,⟨Z1376,(R (R Z4627 u39 39) u103 103),Z1376,Z1376⟩,⟨(R Z2183 u110 110),Z5173,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z2857,(R Z6098 u128 128),Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u45 (R u29 Z3125 29) 45),(R Z6817 u128 128),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4107,(R (R Z7464 u16 16) u80 80),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1534 93),Z4815,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2330 45),Z5437,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z255,Z3456,(R Z6971 u24 24),Z255⟩,⟨Z1091,Z4322,(R Z7633 u24 24),Z1091⟩,⟨(R Z1812 u103 103),(R (R Z4958 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2526 49),Z5572,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3651,Z7202,(R u65 Z434 65)⟩,⟨Z1251,Z4492,(R Z7802 u128 128),Z1251⟩,⟨(R (R u102 Z1971 102) u110 110),Z5089,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R (R Z2758 u38 38) u62 62),Z5713,(R (R Z2758 u38 38) u62 62),(R (R Z2758 u38 38) u62 62)⟩⟩,⟨⟨Z559,Z3885,(R Z7387 u128 128),Z559⟩,⟨Z1413,Z4656,Z1413,Z1413⟩,⟨Z2219,Z5218,Z2219,Z2219⟩,⟨(R Z2891 u128 128),(R (R Z6307 u16 16) u80 80),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z3260 u125 125) u128 128),Z6848,(R u1 Z102 1)⟩,⟨Z927,Z4150,(R (R Z7484 u16 16) u80 80),Z927⟩,⟨(R u93 Z1582 93),Z4845,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2433 u103 103),Z5463,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨(R u102 Z291 102),Z3501,(R (R Z7069 u16 16) u80 80),(R u102 Z291 102)⟩,⟨Z1140,Z4370,(R Z7656 u24 24),Z1140⟩,⟨Z1829,Z4985,Z1829,Z1829⟩,⟨Z2575,Z5603,Z2575,Z2575⟩⟩,⟨⟨Z483,Z3724,(R Z7264 u128 128),Z483⟩,⟨Z1311,Z4527,Z1311,Z1311⟩,⟨(R u102 Z2071 102),Z5115,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2792,Z5749,Z2792,Z2792⟩⟩,⟨⟨Z585,Z4004,(R (R Z7413 u16 16) u80 80),Z585⟩,⟨(R u124 (R u84 Z1448 84) 124),Z4696,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2240,Z5242,Z2240,Z2240⟩,⟨(R (R Z2972 u60 60) u62 62),(R Z6398 u128 128),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3028 124),Z6750,(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4048,(R (R Z7434 u16 16) u80 80),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1478 29),Z4753,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u124 Z2276 124),Z5276,(R u124 Z2276 124),(R u124 Z2276 124)⟩⟩,⟨⟨(R Z165 u20 20),Z3337,Z6887,(R Z165 u20 20)⟩,⟨(R u84 Z1021 84),Z4204,Z7513,(R u84 Z1021 84)⟩,⟨(R (R Z1656 u80 80) u128 128),Z4904,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2495 49),(R (R Z5513 u39 39) u103 103),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z348 u103 103),Z3574,Z7092,(R Z348 u103 103)⟩,⟨Z1184,Z4427,Z7697,Z1184⟩,⟨Z1854,Z5017,Z1854,Z1854⟩,⟨(R u113 Z2617 113),Z5646,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z512,Z3794,Z7307,Z512⟩,⟨Z1356,Z4567,Z1356,Z1356⟩,⟨Z2158,Z5144,Z2158,Z2158⟩,⟨(R Z2838 u103 103),Z5839,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 Z3087 124),(R (R Z6782 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z746 u16 16),Z4080,(R (R Z7451 u16 16) u80 80),(R Z746 u16 16)⟩,⟨(R u29 Z1502 29),Z4777,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2302 45),Z5418,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u84 Z186 84),Z3412,(R Z6947 u24 24),(R u84 Z186 84)⟩,⟨(R u84 Z1040 84),Z4234,Z7550,(R u84 Z1040 84)⟩,⟨(R Z1737 u38 38),Z4926,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2514 113),(R (R Z5543 u39 39) u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z385,Z3618,(R (R (R Z7190 u16 16) u24 24) u80 80),Z385⟩,⟨Z1236,Z4467,(R Z7767 u128 128),Z1236⟩,⟨(R (R Z1894 u38 38) u39 39),Z5058,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u84 Z2673 84),Z5687,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z542,Z3852,Z7353,Z542⟩,⟨Z1389,(R (R Z4632 u39 39) u103 103),Z1389,Z1389⟩,⟨(R Z2188 u110 110),Z5179,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z2866 u24 24),(R (R Z6175 u16 16) u80 80),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128),(R (R Z6828 u24 24) u128 128),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4120,(R (R Z7468 u16 16) u80 80),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1554 29),Z4822,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2383 45),Z5444,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z264,Z3463,Z7002,Z264⟩,⟨Z1113,(R (R Z4338 u39 39) u103 103),(R Z7640 u24 24),Z1113⟩,⟨(R Z1817 u103 103),Z4962,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2532 49),Z5580,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3689,Z7209,(R u65 Z447 65)⟩,⟨(R u29 Z1261 29),Z4500,Z7818,(R u29 Z1261 29)⟩,⟨(R (R u102 Z1976 102) u110 110),Z5096,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u126 (R u102 Z2768 102) 126),(R (R Z5727 u39 39) u103 103),(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨Z563,Z3973,(R (R Z7401 u16 16) u80 80),Z563⟩,⟨Z1425,Z4669,Z1425,Z1425⟩,⟨Z2224,Z5225,Z2224,Z2224⟩,⟨(R u113 Z2927 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3273,(R Z6855 u128 128),(R u65 Z116 65)⟩,⟨(R Z958 u20 20),(R (R Z4160 u39 39) u103 103),(R (R (R Z7488 u16 16) u80 80) u128 128),(R Z958 u20 20)⟩,⟨(R u93 Z1592 93),Z4852,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2457 u16 16),Z5472,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z300,Z3527,(R (R Z7073 u16 16) u80 80),Z300⟩,⟨Z1145,(R (R Z4390 u39 39) u103 103),(R Z7663 u24 24),Z1145⟩,⟨Z1833,Z4991,Z1833,Z1833⟩,⟨(R u49 Z2579 49),Z5610,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z491,Z3737,Z7272,Z491⟩,⟨Z1322,Z4534,Z1322,Z1322⟩,⟨(R Z2081 u103 103),Z5120,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R Z2808 u39 39),(R (R Z5764 u39 39) u103 103),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z593,Z4012,(R (R Z7417 u16 16) u80 80),Z593⟩,⟨(R u124 Z1452 124),Z4718,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2244,Z5248,Z2244,Z2244⟩,⟨(R u126 Z2978 126),(R (R Z6490 u24 24) u128 128),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z3032 124),Z6756,(R u65 Z23 65)⟩,⟨Z671,Z4054,(R (R Z7438 u16 16) u80 80),Z671⟩,⟨(R u93 Z1485 93),Z4757,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 Z2282 124),(R (R Z5288 u39 39) u103 103),(R u124 Z2282 124),(R u124 Z2282 124)⟩⟩,⟨⟨(R u84 Z173 84),Z3355,(R (R Z6932 u16 16) u80 80),(R u84 Z173 84)⟩,⟨(R u84 Z1026 84),Z4210,(R Z7521 u128 128),(R u84 Z1026 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4909,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2499 49),Z5525,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3585,(R Z7107 u24 24),(R Z352 u103 103)⟩,⟨Z1197,(R (R Z4438 u39 39) u103 103),Z7733,Z1197⟩,⟨Z1858,(R (R Z5031 u39 39) u103 103),Z1858,Z1858⟩,⟨(R Z2651 u20 20),Z5656,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z518,Z3811,Z7311,Z518⟩,⟨Z1360,Z4576,Z1360,Z1360⟩,⟨Z2162,Z5153,Z2162,Z2162⟩,⟨Z2842,Z5849,Z2842,Z2842⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 Z3098 124),(R (R Z6786 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z771 u80 80),(R (R Z4090 u39 39) u103 103),(R (R Z7455 u16 16) u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1508 29),Z4800,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2312 45),Z5425,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3427,Z6952,(R u1 Z206 1)⟩,⟨(R u29 Z1050 29),Z4240,(R Z7560 u128 128),(R u29 Z1050 29)⟩,⟨(R u102 Z1755 102),Z4931,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2518 113),(R (R Z5560 u39 39) u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3633,(R (R Z7194 u16 16) u80 80),(R Z400 u80 80)⟩,⟨(R u84 Z1240 84),Z4475,Z7776,(R u84 Z1240 84)⟩,⟨(R u102 Z1953 102),Z5062,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u113 Z2708 113),Z5693,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z546,Z3866,Z7362,Z546⟩,⟨Z1405,(R (R Z4636 u39 39) u103 103),Z1405,Z1405⟩,⟨Z2199,Z5189,Z2199,Z2199⟩,⟨Z2872,(R Z6290 u128 128),Z2872,Z2872⟩⟩⟩,⟨⟨⟨Z88,Z3216,Z6833,Z88⟩,⟨Z902,Z4130,(R (R (R Z7473 u16 16) u80 80) u128 128),Z902⟩,⟨(R u29 Z1564 29),(R (R Z4830 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2395 45),Z5450,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z281,Z3488,(R Z7035 u128 128),Z281⟩,⟨(R Z1118 u24 24),Z4343,(R Z7644 u24 24),(R Z1118 u24 24)⟩,⟨Z1821,Z4974,Z1821,Z1821⟩,⟨(R u113 Z2551 113),Z5591,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z466,Z3708,Z7248,Z466⟩,⟨(R u93 Z1287 93),Z4515,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2049,Z5102,Z2049,Z2049⟩,⟨(R u126 (R u102 Z2774 102) 126),Z5733,(R u126 (R u102 Z2774 102) 126),(R u126 (R u102 Z2774 102) 126)⟩⟩,⟨⟨Z568,Z3978,(R (R Z7405 u16 16) u80 80),Z568⟩,⟨Z1440,Z4673,Z1440,Z1440⟩,⟨Z2231,Z5230,Z2231,Z2231⟩,⟨(R Z2942 u125 125),(R (R Z6326 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3317,Z6861,(R u65 Z126 65)⟩,⟨(R u84 Z968 84),Z4168,Z7492,(R u84 Z968 84)⟩,⟨Z1604,Z4863,Z1604,Z1604⟩,⟨(R Z2461 u16 16),(R (R Z5484 u39 39) u103 103),(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨Z314,Z3533,(R (R Z7077 u16 16) u80 80),Z314⟩,⟨Z1160,Z4395,(R (R Z7672 u24 24) u128 128),Z1160⟩,⟨Z1837,Z4997,Z1837,Z1837⟩,⟨(R u49 Z2589 49),(R (R Z5625 u39 39) u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z498,Z3759,(R Z7282 u128 128),Z498⟩,⟨Z1328,Z4539,Z1328,Z1328⟩,⟨(R u109 Z2116 109),Z5126,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2812 u39 39),Z5775,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z601,Z4022,(R (R (R Z7422 u16 16) u80 80) u128 128),Z601⟩,⟨(R u124 (R u84 Z1457 84) 124),Z4734,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨Z2251,Z5253,Z2251,Z2251⟩,⟨(R u124 Z2986 124),(R Z6599 u128 128),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2999,(R Z6706 u128 128),(R u1 Z5 1)⟩,⟨(R Z613 u80 80),Z4030,(R (R (R Z7427 u16 16) u24 24) u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1471 29),Z4740,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2263 u60 60),Z5261,(R Z2263 u60 60),(R Z2263 u60 60)⟩⟩,⟨⟨Z141,Z3323,(R Z6868 u128 128),Z141⟩,⟨Z979,Z4186,(R Z7503 u24 24),Z979⟩,⟨(R Z1629 u16 16),(R (R Z4882 u39 39) u103 103),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R (R (R Z2485 u80 80) u110 110) u128 128),Z5493,(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R (R Z2485 u80 80) u110 110) u128 128)⟩⟩,⟨⟨Z329,Z3563,Z7082,Z329⟩,⟨(R Z1172 u24 24),Z4418,(R (R Z7686 u24 24) u128 128),(R Z1172 u24 24)⟩,⟨Z1847,Z5005,Z1847,Z1847⟩,⟨(R u113 Z2604 113),Z5633,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z504,Z3764,(R (R Z7297 u16 16) u80 80),Z504⟩,⟨Z1345,(R (R Z4557 u39 39) u103 103),Z1345,Z1345⟩,⟨Z2136,Z5133,Z2136,Z2136⟩,⟨Z2822,(R (R Z5822 u39 39) u103 103),Z2822,Z2822⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3042,Z6769,(R u65 Z28 65)⟩,⟨Z714,Z4066,(R (R (R Z7443 u16 16) u80 80) u128 128),Z714⟩,⟨(R u93 Z1491 93),Z4767,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u124 Z2287 124),Z5297,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨(R u84 Z179 84),Z3384,(R (R Z6938 u16 16) u80 80),(R u84 Z179 84)⟩,⟨(R u84 Z1032 84),(R (R Z4223 u39 39) u103 103),Z7529,(R u84 Z1032 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4916,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2507 113),Z5532,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z366,Z3595,(R (R Z7173 u16 16) u80 80),Z366⟩,⟨Z1229,Z4444,Z7741,Z1229⟩,⟨Z1865,Z5041,Z1865,Z1865⟩,⟨Z2660,Z5666,Z2660,Z2660⟩⟩,⟨⟨Z524,Z3826,(R Z7335 u24 24),Z524⟩,⟨Z1370,(R (R Z4623 u39 39) u103 103),Z1370,Z1370⟩,⟨Z2177,(R (R Z5168 u39 39) u103 103),Z2177,Z2177⟩,⟨Z2851,(R Z6026 u128 128),Z2851,Z2851⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R u124 Z3103 124) u128 128),(R (R Z6791 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4096,(R (R Z7461 u16 16) u80 80),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1531 93),Z4812,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2324 109),Z5432,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z244,Z3452,Z6957,Z244⟩,⟨(R u93 Z1082 93),Z4317,(R Z7604 u128 128),(R u93 Z1082 93)⟩,⟨Z1789,Z4954,Z1789,Z1789⟩,⟨(R u49 Z2523 49),Z5567,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3645,(R (R Z7199 u16 16) u80 80),(R Z405 u80 80)⟩,⟨(R u84 Z1245 84),Z4487,(R Z7795 u128 128),(R u84 Z1245 84)⟩,⟨(R u102 Z1963 102),Z5068,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2734,(R (R Z5709 u39 39) u103 103),Z2734,Z2734⟩⟩,⟨⟨Z555,Z3882,Z7375,Z555⟩,⟨Z1410,Z4651,Z1410,Z1410⟩,⟨Z2215,Z5215,Z2215,Z2215⟩,⟨(R Z2887 u128 128),(R (R (R Z6303 u16 16) u24 24) u80 80),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3237,Z6845,(R u1 Z99 1)⟩,⟨(R u84 Z921 84),Z4142,(R (R Z7479 u16 16) u80 80),(R u84 Z921 84)⟩,⟨(R u29 Z1569 29),(R (R Z4841 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2420 109),Z5458,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u102 Z288 102),Z3496,Z7054,(R u102 Z288 102)⟩,⟨Z1131,Z4356,(R Z7652 u24 24),Z1131⟩,⟨Z1826,Z4981,Z1826,Z1826⟩,⟨(R u113 Z2557 113),Z5598,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z477,Z3718,Z7259,Z477⟩,⟨Z1307,(R (R Z4524 u39 39) u103 103),Z1307,Z1307⟩,⟨(R u102 Z2068 102),Z5110,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u126 (R u102 Z2780 102) 126),Z5742,(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩⟩,⟨⟨Z579,Z3996,(R (R (R Z7410 u16 16) u80 80) u128 128),Z579⟩,⟨Z1445,Z4680,Z1445,Z1445⟩,⟨Z2237,(R (R Z5239 u39 39) u103 103),Z2237,Z2237⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z6343 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3021 u60 60),Z6724,(R u1 Z12 1)⟩,⟨(R Z617 u80 80),Z4036,(R (R (R Z7431 u16 16) u24 24) u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1475 29),Z4747,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2272,(R (R Z5269 u39 39) u103 103),Z2272,Z2272⟩⟩,⟨⟨(R Z162 u20 20),Z3328,(R Z6873 u128 128),(R Z162 u20 20)⟩,⟨(R u84 Z1017 84),Z4199,(R Z7510 u24 24),(R u84 Z1017 84)⟩,⟨Z1637,Z4894,Z1637,Z1637⟩,⟨(R u49 Z2492 49),Z5502,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z340,Z3569,Z7086,Z340⟩,⟨Z1178,Z4424,Z7691,Z1178⟩,⟨Z1851,Z5011,Z1851,Z1851⟩,⟨(R u113 Z2614 113),Z5639,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z509,Z3774,(R (R Z7303 u16 16) u80 80),Z509⟩,⟨Z1353,Z4563,Z1353,Z1353⟩,⟨Z2152,Z5141,Z2152,Z2152⟩,⟨Z2835,(R (R Z5828 u39 39) u103 103),Z2835,Z2835⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z3081 124),(R Z6778 u128 128),(R u65 Z32 65)⟩,⟨(R Z722 u110 110),Z4075,(R (R Z7447 u16 16) u80 80),(R Z722 u110 110)⟩,⟨(R (R u93 Z1499 93) u125 125),Z4772,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2298 45),Z5303,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3395,(R (R Z6944 u16 16) u80 80),(R u84 Z183 84)⟩,⟨(R u84 Z1036 84),Z4230,Z7536,(R u84 Z1036 84)⟩,⟨(R Z1734 u38 38),Z4923,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2511 113),Z5537,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3615,Z7180,(R (R Z379 u16 16) u24 24)⟩,⟨(R u84 Z1233 84),Z4455,Z7748,(R u84 Z1233 84)⟩,⟨Z1869,Z5047,Z1869,Z1869⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z5682 u39 39) u103 103),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z536,Z3843,Z7343,Z536⟩,⟨Z1380,(R (R Z4628 u39 39) u103 103),Z1380,Z1380⟩,⟨(R Z2184 u110 110),Z5174,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R Z2862 u24 24),(R (R Z6110 u16 16) u80 80),(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u126 Z3202 126),(R Z6821 u24 24),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4108,(R (R Z7465 u16 16) u80 80),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z4818 u39 39) u103 103),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2333 45),Z5438,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z258,Z3458,(R Z6975 u24 24),Z258⟩,⟨Z1095,Z4325,(R Z7634 u24 24),Z1095⟩,⟨(R Z1813 u103 103),Z4959,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2529 49),Z5573,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3652,(R Z7203 u24 24),(R u65 Z440 65)⟩,⟨Z1254,Z4494,Z7806,Z1254⟩,⟨(R (R u102 Z1972 102) u110 110),Z5090,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R (R Z2760 u38 38) u62 62),Z5716,(R (R Z2760 u38 38) u62 62),(R (R Z2760 u38 38) u62 62)⟩⟩,⟨⟨Z560,Z3886,(R (R Z7398 u16 16) u80 80),Z560⟩,⟨Z1414,Z4658,Z1414,Z1414⟩,⟨Z2220,Z5221,Z2220,Z2220⟩,⟨(R Z2892 u128 128),(R (R Z6309 u16 16) u80 80),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3261 u125 125) u128 128),Z6849,(R u1 Z103 1)⟩,⟨Z934,Z4152,(R (R (R Z7485 u16 16) u80 80) u128 128),Z934⟩,⟨(R u93 Z1583 93),Z4848,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2435,(R (R Z5465 u39 39) u103 103),Z2435,Z2435⟩⟩,⟨⟨(R u102 Z292 102),Z3503,(R (R (R Z7070 u16 16) u24 24) u80 80),(R u102 Z292 102)⟩,⟨Z1142,Z4374,(R Z7660 u24 24),Z1142⟩,⟨Z1830,Z4986,Z1830,Z1830⟩,⟨(R u49 Z2576 49),Z5604,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z486,Z3729,Z7266,Z486⟩,⟨Z1315,Z4528,Z1315,Z1315⟩,⟨(R u102 Z2072 102),Z5116,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2796,(R (R Z5761 u39 39) u103 103),Z2796,Z2796⟩⟩,⟨⟨(R Z587 u16 16),Z4006,(R (R Z7414 u16 16) u80 80),(R Z587 u16 16)⟩,⟨(R u124 Z1449 124),Z4706,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2241,Z5243,Z2241,Z2241⟩,⟨(R u126 (R u124 Z2973 124) 126),(R Z6446 u128 128),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3029 124),Z6753,(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4050,(R (R Z7435 u16 16) u80 80),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1481 29),Z4754,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2277,(R (R Z5285 u39 39) u103 103),Z2277,Z2277⟩⟩,⟨⟨(R Z166 u20 20),Z3339,(R (R Z6902 u16 16) u80 80),(R Z166 u20 20)⟩,⟨(R u84 Z1022 84),Z4206,Z7515,(R u84 Z1022 84)⟩,⟨(R (R Z1657 u80 80) u128 128),Z4906,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u49 Z2496 49),Z5516,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3575,Z7093,(R Z349 u103 103)⟩,⟨Z1193,Z4430,Z7699,Z1193⟩,⟨Z1855,Z5020,Z1855,Z1855⟩,⟨Z2626,Z5649,Z2626,Z2626⟩⟩,⟨⟨Z513,Z3797,(R Z7308 u24 24),Z513⟩,⟨Z1357,Z4568,Z1357,Z1357⟩,⟨Z2159,Z5147,Z2159,Z2159⟩,⟨(R Z2839 u103 103),Z5842,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z3088 124),(R (R Z6783 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z747 u16 16),Z4082,(R (R (R Z7452 u16 16) u80 80) u128 128),(R Z747 u16 16)⟩,⟨(R u29 Z1503 29),Z4779,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2304 45),Z5419,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u84 Z187 84),Z3413,Z6948,(R u84 Z187 84)⟩,⟨(R u84 Z1041 84),Z4236,(R Z7551 u128 128),(R u84 Z1041 84)⟩,⟨(R u102 Z1749 102),Z4927,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2515 113),Z5547,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z389,Z3619,(R (R Z7191 u16 16) u80 80),Z389⟩,⟨Z1237,Z4468,Z7769,Z1237⟩,⟨(R u109 (R u102 Z1905 102) 109),Z5059,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z5688,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z543,Z3854,Z7354,Z543⟩,⟨Z1394,(R (R Z4633 u39 39) u103 103),Z1394,Z1394⟩,⟨Z2189,Z5182,Z2189,Z2189⟩,⟨Z2867,(R Z6187 u24 24),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R u126 (R (R Z3208 u110 110) u125 125) 126) u128 128),Z6829,(R u65 Z69 65)⟩,⟨Z883,Z4122,(R (R Z7469 u16 16) u80 80),Z883⟩,⟨(R u29 Z1555 29),Z4825,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2385 45),(R (R Z5446 u39 39) u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z270 u38 38),Z3464,Z7009,(R Z270 u38 38)⟩,⟨Z1114,(R (R Z4339 u39 39) u103 103),(R Z7641 u24 24),Z1114⟩,⟨Z1818,Z4965,Z1818,Z1818⟩,⟨Z2548,Z5583,Z2548,Z2548⟩⟩,⟨⟨Z455,Z3690,Z7213,Z455⟩,⟨(R u29 Z1267 29),Z4510,(R Z7831 u128 128),(R u29 Z1267 29)⟩,⟨Z2030,Z5097,Z2030,Z2030⟩,⟨(R u126 Z2769 126),(R (R Z5728 u39 39) u103 103),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z564,Z3974,(R (R Z7402 u16 16) u80 80),Z564⟩,⟨(R (R Z1437 u20 20) u60 60),Z4670,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2225,(R (R Z5227 u39 39) u103 103),Z2225,Z2225⟩,⟨(R u113 Z2928 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3274,Z6856,(R u65 Z117 65)⟩,⟨(R Z959 u20 20),Z4162,(R Z7489 u24 24),(R Z959 u20 20)⟩,⟨(R u93 Z1593 93),Z4854,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2458 u16 16),(R (R Z5481 u39 39) u103 103),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨Z302,Z3528,(R (R Z7074 u16 16) u80 80),Z302⟩,⟨Z1146,(R (R Z4391 u39 39) u103 103),(R Z7667 u24 24),Z1146⟩,⟨Z1834,Z4992,Z1834,Z1834⟩,⟨(R u49 Z2586 49),Z5612,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z492,Z3741,Z7273,Z492⟩,⟨Z1323,Z4535,Z1323,Z1323⟩,⟨(R u45 Z2084 45),Z5121,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2809,(R (R Z5767 u39 39) u103 103),Z2809,Z2809⟩⟩,⟨⟨Z594,(R (R Z4018 u39 39) u103 103),(R (R Z7418 u16 16) u80 80),Z594⟩,⟨(R u124 (R u84 Z1454 84) 124),Z4719,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2246,(R (R Z5250 u39 39) u103 103),Z2246,Z2246⟩,⟨(R u126 (R u124 Z2983 124) 126),Z6511,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3033 124),Z6758,(R u65 Z24 65)⟩,⟨(R Z692 u16 16),Z4055,(R (R Z7439 u16 16) u80 80),(R Z692 u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z4760 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2283,(R (R Z5291 u39 39) u103 103),Z2283,Z2283⟩⟩,⟨⟨Z174,Z3357,(R (R Z6933 u16 16) u80 80),Z174⟩,⟨(R u84 Z1027 84),Z4212,Z7522,(R u84 Z1027 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4910,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2501 49),Z5526,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z353,Z3589,(R Z7111 u24 24),Z353⟩,⟨Z1198,(R (R Z4439 u39 39) u103 103),Z7734,Z1198⟩,⟨Z1859,(R (R Z5032 u39 39) u103 103),Z1859,Z1859⟩,⟨(R (R Z2652 u20 20) u60 60),Z5657,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z519,Z3813,Z7314,Z519⟩,⟨Z1362,Z4587,Z1362,Z1362⟩,⟨Z2164,Z5156,Z2164,Z2164⟩,⟨Z2843,Z5856,Z2843,Z2843⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R u124 Z3099 124) u128 128),(R (R Z6787 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z772 u80 80),(R (R Z4091 u39 39) u103 103),(R (R Z7456 u16 16) u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z4805 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2318 109),Z5426,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3430,Z6953,(R u65 Z221 65)⟩,⟨(R u29 Z1051 29),Z4250,(R Z7567 u24 24),(R u29 Z1051 29)⟩,⟨(R u102 Z1756 102),Z4932,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2519 113),(R (R Z5561 u39 39) u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3639,(R (R Z7195 u16 16) u80 80),(R Z401 u80 80)⟩,⟨Z1241,(R (R Z4482 u39 39) u103 103),Z7777,Z1241⟩,⟨(R u102 Z1954 102),Z5063,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u113 Z2713 113),Z5694,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z547,Z3868,Z7364,Z547⟩,⟨Z1406,(R (R Z4645 u39 39) u103 103),Z1406,Z1406⟩,⟨Z2209,Z5208,Z2209,Z2209⟩,⟨Z2876,(R (R Z6294 u16 16) u80 80),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3232,Z6839,(R u1 Z89 1)⟩,⟨(R Z904 u20 20),Z4134,(R (R Z7474 u16 16) u80 80),(R Z904 u20 20)⟩,⟨(R u29 Z1565 29),Z4831,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2398 45),Z5453,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u102 Z282 102),Z3489,(R (R Z7038 u16 16) u80 80),(R u102 Z282 102)⟩,⟨(R Z1119 u24 24),Z4347,(R Z7645 u24 24),(R Z1119 u24 24)⟩,⟨Z1822,Z4975,Z1822,Z1822⟩,⟨(R u113 Z2553 113),Z5592,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z471,Z3710,Z7249,Z471⟩,⟨(R u93 Z1292 93),Z4516,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2050,Z5103,Z2050,Z2050⟩,⟨(R u126 Z2775 126),Z5734,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z569,Z3980,(R (R Z7406 u16 16) u80 80),Z569⟩,⟨(R u84 Z1441 84),Z4674,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2232,Z5231,Z2232,Z2232⟩,⟨Z2946,(R (R Z6338 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3318,(R Z6862 u128 128),(R u65 Z127 65)⟩,⟨(R u84 Z969 84),Z4170,Z7494,(R u84 Z969 84)⟩,⟨Z1606,(R (R Z4876 u39 39) u103 103),Z1606,Z1606⟩,⟨Z2466,(R (R Z5487 u39 39) u103 103),Z2466,Z2466⟩⟩,⟨⟨Z317,Z3536,(R (R Z7078 u16 16) u80 80),Z317⟩,⟨Z1167,Z4398,(R Z7673 u24 24),Z1167⟩,⟨Z1838,Z4998,Z1838,Z1838⟩,⟨(R u49 Z2590 49),(R (R Z5626 u39 39) u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z499,Z3760,(R (R Z7293 u16 16) u80 80),Z499⟩,⟨Z1329,Z4540,Z1329,Z1329⟩,⟨(R u109 Z2121 109),Z5127,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2815,Z5778,Z2815,Z2815⟩⟩,⟨⟨Z606,Z4023,(R (R (R Z7423 u16 16) u24 24) u80 80),Z606⟩,⟨(R u124 Z1458 124),Z4736,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2253,Z5254,Z2253,Z2253⟩,⟨(R u124 Z2987 124),(R Z6626 u128 128),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3012,(R (R Z6716 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R Z614 u80 80),Z4031,(R (R (R Z7428 u16 16) u24 24) u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1472 29),Z4741,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2268 u60 60),Z5263,(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z146,Z3324,Z6869,Z146⟩,⟨Z980,Z4188,(R Z7505 u24 24),Z980⟩,⟨(R (R Z1630 u16 16) u24 24),Z4884,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R (R (R Z2487 u80 80) u110 110) u128 128),Z5495,(R (R (R Z2487 u80 80) u110 110) u128 128),(R (R (R Z2487 u80 80) u110 110) u128 128)⟩⟩,⟨⟨Z331,Z3564,(R Z7083 u24 24),Z331⟩,⟨(R Z1173 u24 24),Z4419,(R (R Z7687 u24 24) u128 128),(R Z1173 u24 24)⟩,⟨Z1848,Z5006,Z1848,Z1848⟩,⟨(R u113 Z2605 113),Z5634,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z506,Z3765,(R (R Z7298 u16 16) u80 80),Z506⟩,⟨Z1347,(R (R Z4558 u39 39) u103 103),Z1347,Z1347⟩,⟨Z2139,Z5137,Z2139,Z2139⟩,⟨Z2828,(R (R Z5823 u39 39) u103 103),Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3044,Z6770,(R u65 Z29 65)⟩,⟨(R (R Z719 u80 80) u110 110),Z4070,(R (R Z7444 u16 16) u80 80),(R (R Z719 u80 80) u110 110)⟩,⟨(R u93 Z1493 93),Z4769,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 Z2288 124),Z5298,(R u124 Z2288 124),(R u124 Z2288 124)⟩⟩,⟨⟨Z180,Z3385,(R (R Z6939 u16 16) u80 80),Z180⟩,⟨(R u84 Z1033 84),(R (R Z4224 u39 39) u103 103),(R Z7530 u128 128),(R u84 Z1033 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4917,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2508 113),(R (R Z5534 u39 39) u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3596,Z7177,(R (R Z374 u16 16) u24 24)⟩,⟨Z1230,Z4447,Z7742,Z1230⟩,⟨Z1866,Z5042,Z1866,Z1866⟩,⟨(R u124 Z2662 124),Z5667,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z525,Z3829,(R Z7336 u24 24),Z525⟩,⟨Z1374,(R (R Z4624 u39 39) u103 103),Z1374,Z1374⟩,⟨Z2178,(R (R Z5171 u39 39) u103 103),Z2178,Z2178⟩,⟨Z2852,(R (R Z6042 u16 16) u80 80),Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R u124 Z3104 124) u128 128),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4099,(R (R Z7462 u16 16) u80 80),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1532 93),Z4813,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2326 109),(R (R Z5435 u39 39) u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z247,Z3454,(R Z6958 u128 128),Z247⟩,⟨(R u93 Z1083 93),Z4318,(R Z7611 u128 128),(R u93 Z1083 93)⟩,⟨Z1799,Z4955,Z1799,Z1799⟩,⟨(R u49 Z2524 49),Z5568,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z406,Z3647,(R (R Z7200 u16 16) u80 80),Z406⟩,⟨(R u84 Z1246 84),Z4488,Z7797,(R u84 Z1246 84)⟩,⟨(R u102 Z1966 102),Z5069,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R Z2755 u38 38) u62 62),Z5711,(R (R Z2755 u38 38) u62 62),(R (R Z2755 u38 38) u62 62)⟩⟩,⟨⟨Z556,Z3883,(R Z7376 u128 128),Z556⟩,⟨Z1411,Z4652,Z1411,Z1411⟩,⟨Z2217,Z5216,Z2217,Z2217⟩,⟨(R Z2888 u128 128),(R (R Z6305 u16 16) u80 80),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3258 u125 125) u128 128),Z6846,(R u1 Z100 1)⟩,⟨(R u84 Z925 84),Z4144,(R (R Z7481 u16 16) u80 80),(R u84 Z925 84)⟩,⟨(R u93 Z1580 93),Z4842,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2421 109),Z5459,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u102 Z289 102),Z3498,(R Z7056 u24 24),(R u102 Z289 102)⟩,⟨Z1133,Z4366,(R Z7653 u24 24),Z1133⟩,⟨Z1827,(R (R Z4983 u39 39) u103 103),Z1827,Z1827⟩,⟨(R u113 Z2558 113),(R (R Z5600 u39 39) u103 103),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z478,Z3719,Z7261,Z478⟩,⟨Z1309,Z4525,Z1309,Z1309⟩,⟨(R u102 Z2069 102),Z5111,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z2787,Z5743,Z2787,Z2787⟩⟩,⟨⟨Z580,Z3998,(R (R (R Z7411 u16 16) u24 24) u80 80),Z580⟩,⟨(R u124 Z1446 124),Z4691,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2238,Z5240,Z2238,Z2238⟩,⟨(R Z2970 u60 60),(R (R (R Z6346 u16 16) u80 80) u128 128),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3023 u60 60),(R (R Z6733 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4046,(R (R (R Z7432 u16 16) u24 24) u80 80),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1476 29),Z4750,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u124 Z2274 124),Z5271,(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨Z163,Z3333,(R Z6882 u128 128),Z163⟩,⟨(R u84 Z1018 84),Z4202,(R (R Z7511 u24 24) u128 128),(R u84 Z1018 84)⟩,⟨(R Z1653 u80 80),Z4897,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2493 49),Z5505,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z343,Z3570,Z7088,Z343⟩,⟨Z1180,Z4425,Z7695,Z1180⟩,⟨Z1852,(R (R Z5013 u39 39) u103 103),Z1852,Z1852⟩,⟨(R u113 Z2615 113),Z5642,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z510,Z3783,(R (R Z7305 u16 16) u80 80),Z510⟩,⟨Z1354,Z4564,Z1354,Z1354⟩,⟨Z2156,Z5142,Z2156,Z2156⟩,⟨(R Z2836 u103 103),(R (R Z5831 u39 39) u103 103),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 Z3082 124),(R (R Z6779 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z724,Z4076,(R (R Z7448 u16 16) u80 80),Z724⟩,⟨Z1500,Z4773,Z1500,Z1500⟩,⟨(R u45 Z2300 45),Z5306,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u84 Z184 84),Z3397,(R (R (R Z6945 u16 16) u80 80) u128 128),(R u84 Z184 84)⟩,⟨(R u84 Z1037 84),Z4231,(R Z7538 u128 128),(R u84 Z1037 84)⟩,⟨(R Z1735 u38 38),Z4924,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2512 113),Z5538,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z380,Z3616,(R (R Z7188 u16 16) u80 80),Z380⟩,⟨(R u84 Z1234 84),Z4456,(R Z7753 u128 128),(R u84 Z1234 84)⟩,⟨Z1870,Z5050,Z1870,Z1870⟩,⟨(R u124 Z2671 124),(R (R Z5683 u39 39) u103 103),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z539,Z3847,Z7344,Z539⟩,⟨Z1381,(R (R Z4630 u39 39) u103 103),Z1381,Z1381⟩,⟨(R Z2185 u110 110),Z5177,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R Z2863 u24 24),(R (R Z6111 u16 16) u80 80),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R u126 (R (R Z3205 u110 110) u125 125) 126) u128 128),(R Z6822 u24 24),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4118,(R (R Z7466 u16 16) u80 80),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z4819,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u45 Z2336 45),Z5439,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z259,Z3460,(R (R Z6981 u24 24) u128 128),Z259⟩,⟨Z1101,Z4326,(R Z7635 u24 24),Z1101⟩,⟨(R Z1814 u103 103),Z4960,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2530 49),Z5576,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3663,Z7204,(R u65 Z441 65)⟩,⟨(R u29 Z1255 29),Z4496,(R Z7807 u128 128),(R u29 Z1255 29)⟩,⟨(R (R u102 Z1974 102) u110 110),Z5091,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u126 Z2762 126),(R (R Z5725 u39 39) u103 103),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z561,Z3887,(R (R (R Z7399 u16 16) u24 24) u80 80),Z561⟩,⟨Z1416,Z4659,Z1416,Z1416⟩,⟨Z2222,Z5223,Z2222,Z2222⟩,⟨(R u49 Z2895 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3263 u125 125),Z6850,(R u1 Z104 1)⟩,⟨Z936,(R (R Z4158 u39 39) u103 103),(R (R Z7486 u16 16) u80 80),Z936⟩,⟨(R u93 Z1590 93),Z4849,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2452,Z5467,Z2452,Z2452⟩⟩,⟨⟨(R u102 Z293 102),Z3505,(R (R Z7071 u16 16) u80 80),(R u102 Z293 102)⟩,⟨Z1143,Z4375,(R Z7661 u24 24),Z1143⟩,⟨Z1831,Z4987,Z1831,Z1831⟩,⟨(R u49 Z2577 49),Z5607,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z488,Z3733,Z7270,Z488⟩,⟨Z1316,Z4530,Z1316,Z1316⟩,⟨Z2073,Z5117,Z2073,Z2073⟩,⟨Z2802,(R (R Z5762 u39 39) u103 103),Z2802,Z2802⟩⟩,⟨⟨(R Z588 u16 16),Z4007,(R (R Z7415 u16 16) u80 80),(R Z588 u16 16)⟩,⟨(R u84 Z1450 84),Z4707,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2242,Z5246,Z2242,Z2242⟩,⟨(R u124 Z2975 124),(R Z6449 u24 24),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3030 124),Z6754,(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4051,(R (R Z7436 u16 16) u80 80),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1483 29),Z4755,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u124 Z2278 124),(R (R Z5286 u39 39) u103 103),(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨(R Z167 u20 20),Z3351,Z6903,(R Z167 u20 20)⟩,⟨(R u84 Z1023 84),Z4207,Z7516,(R u84 Z1023 84)⟩,⟨(R (R Z1658 u80 80) u128 128),Z4907,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u49 Z2497 49),Z5521,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z350 u103 103),Z3581,(R Z7094 u128 128),(R Z350 u103 103)⟩,⟨Z1195,Z4431,Z7706,Z1195⟩,⟨Z1856,(R (R Z5029 u39 39) u103 103),Z1856,Z1856⟩,⟨Z2628,Z5653,Z2628,Z2628⟩⟩,⟨⟨Z515,Z3799,Z7309,Z515⟩,⟨Z1358,Z4570,Z1358,Z1358⟩,⟨Z2160,(R (R Z5149 u39 39) u103 103),Z2160,Z2160⟩,⟨Z2840,Z5843,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3092 124),(R (R Z6784 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z748 u16 16),Z4083,(R (R Z7453 u16 16) u80 80),(R Z748 u16 16)⟩,⟨(R u29 Z1505 29),Z4780,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2305 45),Z5420,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z189,Z3417,Z6949,Z189⟩,⟨Z1042,Z4238,Z7554,Z1042⟩,⟨(R u102 Z1751 102),(R (R Z4929 u39 39) u103 103),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2516 113),Z5550,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z391,Z3620,(R (R Z7192 u16 16) u80 80),Z391⟩,⟨(R u84 Z1238 84),Z4470,Z7770,(R u84 Z1238 84)⟩,⟨(R u109 (R u102 Z1906 102) 109),Z5060,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨Z2681,Z5689,Z2681,Z2681⟩⟩,⟨⟨Z544,Z3857,Z7356,Z544⟩,⟨Z1400,(R (R Z4634 u39 39) u103 103),Z1400,Z1400⟩,⟨Z2197,Z5183,Z2197,Z2197⟩,⟨Z2869,(R (R Z6234 u16 16) u80 80),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u126 (R (R Z3209 u110 110) u125 125) 126),Z6830,(R u65 Z70 65)⟩,⟨Z900,Z4123,(R (R Z7470 u16 16) u80 80),Z900⟩,⟨(R u29 Z1556 29),Z4826,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2386 45),Z5448,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z275,Z3465,Z7018,Z275⟩,⟨(R Z1116 u24 24),(R (R Z4340 u39 39) u103 103),(R (R Z7642 u24 24) u128 128),(R Z1116 u24 24)⟩,⟨Z1819,Z4966,Z1819,Z1819⟩,⟨(R u113 Z2549 113),Z5587,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z459,Z3694,(R Z7227 u24 24),Z459⟩,⟨(R u93 Z1281 93),Z4511,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2047,Z5098,Z2047,Z2047⟩,⟨(R u102 Z2770 102),(R (R Z5731 u39 39) u103 103),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z565,Z3975,(R (R Z7403 u16 16) u80 80),Z565⟩,⟨(R (R Z1438 u20 20) u60 60),Z4671,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2229,Z5228,Z2229,Z2229⟩,⟨(R u113 Z2933 113),(R (R Z6315 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3284,Z6857,(R u65 Z118 65)⟩,⟨(R Z960 u20 20),Z4164,Z7490,(R Z960 u20 20)⟩,⟨(R u93 Z1594 93),Z4858,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2459 u16 16),(R (R Z5482 u39 39) u103 103),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z305,Z3530,(R (R Z7075 u16 16) u80 80),Z305⟩,⟨Z1147,(R (R Z4392 u39 39) u103 103),(R Z7668 u24 24),Z1147⟩,⟨Z1835,(R (R Z4994 u39 39) u103 103),Z1835,Z1835⟩,⟨(R u49 Z2587 49),Z5613,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z496,Z3756,Z7274,Z496⟩,⟨Z1325,Z4536,Z1325,Z1325⟩,⟨(R u109 Z2110 109),Z5122,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2810 u39 39),Z5770,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z595,(R (R Z4019 u39 39) u103 103),(R (R Z7419 u16 16) u80 80),Z595⟩,⟨(R u124 Z1455 124),Z4720,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2247,Z5251,Z2247,Z2247⟩,⟨(R u126 (R u124 Z2984 124) 126),(R Z6565 u128 128),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3034 124),Z6761,(R u65 Z25 65)⟩,⟨(R Z694 u16 16),Z4056,(R (R Z7440 u16 16) u80 80),(R Z694 u16 16)⟩,⟨(R u93 Z1487 93),Z4761,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 Z2284 124),Z5292,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨(R u84 Z175 84),Z3359,(R (R (R Z6934 u16 16) u24 24) u80 80),(R u84 Z175 84)⟩,⟨(R u84 Z1028 84),Z4215,Z7524,(R u84 Z1028 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4911,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2502 49),Z5527,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z354,Z3591,(R Z7114 u24 24),Z354⟩,⟨Z1199,(R (R Z4440 u39 39) u103 103),Z7735,Z1199⟩,⟨Z1860,(R (R Z5035 u39 39) u103 103),Z1860,Z1860⟩,⟨(R (R Z2653 u20 20) u60 60),Z5658,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z520,Z3818,Z7318,Z520⟩,⟨Z1365,Z4588,Z1365,Z1365⟩,⟨Z2166,(R (R Z5165 u39 39) u103 103),Z2166,Z2166⟩,⟨Z2845,Z5859,Z2845,Z2845⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R u124 Z3100 124) u128 128),(R (R Z6788 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z773 u80 80),(R (R Z4092 u39 39) u103 103),(R (R Z7457 u16 16) u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1528 93),Z4806,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2319 109),Z5427,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3433,Z6954,(R u65 Z226 65)⟩,⟨(R u93 Z1070 93),Z4251,(R Z7571 u24 24),(R u93 Z1070 93)⟩,⟨Z1762,Z4933,Z1762,Z1762⟩,⟨(R u113 Z2520 113),(R (R Z5562 u39 39) u103 103),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z402,Z3641,(R (R Z7196 u16 16) u80 80),Z402⟩,⟨Z1242,(R (R Z4483 u39 39) u103 103),(R Z7781 u128 128),Z1242⟩,⟨(R u102 Z1956 102),(R (R Z5065 u39 39) u103 103),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2714 113),Z5697,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z548,Z3875,(R Z7369 u128 128),Z548⟩,⟨Z1407,(R (R Z4646 u39 39) u103 103),Z1407,Z1407⟩,⟨Z2210,Z5209,Z2210,Z2210⟩,⟨Z2879,(R (R Z6298 u16 16) u80 80),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3233,Z6840,(R u1 Z90 1)⟩,⟨(R Z906 u20 20),Z4136,(R (R Z7475 u16 16) u80 80),(R Z906 u20 20)⟩,⟨(R u29 Z1566 29),Z4833,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2409 109),Z5454,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z284,Z3491,Z7039,Z284⟩,⟨Z1120,Z4350,(R Z7646 u24 24),Z1120⟩,⟨Z1823,Z4978,Z1823,Z1823⟩,⟨(R u113 Z2554 113),Z5593,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z472,Z3713,Z7251,Z472⟩,⟨(R u93 Z1293 93),(R (R Z4521 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2053 u38 38) u39 39),Z5104,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u102 Z2776 102),Z5737,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z573,Z3982,(R (R Z7407 u16 16) u80 80),Z573⟩,⟨Z1442,Z4675,Z1442,Z1442⟩,⟨Z2233,Z5234,Z2233,Z2233⟩,⟨Z2966,(R (R Z6339 u16 16) u80 80),Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3319,Z6863,(R u65 Z128 65)⟩,⟨(R u84 Z970 84),Z4171,Z7495,(R u84 Z970 84)⟩,⟨Z1613,(R (R Z4877 u39 39) u103 103),Z1613,Z1613⟩,⟨(R (R Z2482 u110 110) u128 128),Z5488,(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩⟩,⟨⟨(R Z322 u39 39),Z3538,(R (R Z7079 u16 16) u80 80),(R Z322 u39 39)⟩,⟨(R Z1169 u24 24),Z4402,(R Z7674 u24 24),(R Z1169 u24 24)⟩,⟨Z1840,Z5001,Z1840,Z1840⟩,⟨(R u49 Z2591 49),(R (R Z5627 u39 39) u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z500,Z3761,(R (R Z7294 u16 16) u80 80),Z500⟩,⟨Z1330,Z4550,Z1330,Z1330⟩,⟨(R u109 Z2122 109),(R (R Z5130 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2817,(R (R Z5817 u39 39) u103 103),Z2817,Z2817⟩⟩,⟨⟨Z607,Z4024,(R (R (R Z7424 u16 16) u24 24) u80 80),Z607⟩,⟨(R u124 (R u84 Z1459 84) 124),Z4737,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨Z2255,Z5257,Z2255,Z2255⟩,⟨(R u124 Z2988 124),Z6637,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3018,Z6722,(R u1 Z10 1)⟩,⟨Z615,Z4034,(R (R (R Z7429 u16 16) u24 24) u80 80),Z615⟩,⟨(R u29 Z1473 29),(R (R Z4743 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2270,Z5264,Z2270,Z2270⟩⟩,⟨⟨Z148,Z3325,Z6871,Z148⟩,⟨Z988,Z4194,(R Z7506 u24 24),Z988⟩,⟨(R (R Z1631 u16 16) u24 24),Z4885,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u49 Z2490 49),Z5498,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z332,Z3566,Z7084,Z332⟩,⟨Z1175,Z4420,Z7688,Z1175⟩,⟨Z1849,Z5007,Z1849,Z1849⟩,⟨(R u113 Z2612 113),Z5637,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z507,Z3767,(R (R Z7300 u16 16) u80 80),Z507⟩,⟨Z1349,(R (R Z4559 u39 39) u103 103),Z1349,Z1349⟩,⟨Z2150,Z5138,Z2150,Z2150⟩,⟨Z2831,(R (R Z5824 u39 39) u103 103),Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3051,Z6771,(R u65 Z30 65)⟩,⟨(R (R Z720 u80 80) u110 110),Z4071,(R (R Z7445 u16 16) u80 80),(R (R Z720 u80 80) u110 110)⟩,⟨(R u93 Z1494 93),Z4770,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2290,Z5299,Z2290,Z2290⟩⟩,⟨⟨(R u84 Z181 84),Z3390,(R (R Z6940 u16 16) u80 80),(R u84 Z181 84)⟩,⟨(R u84 Z1034 84),Z4227,Z7532,(R u84 Z1034 84)⟩,⟨Z1712,Z4920,Z1712,Z1712⟩,⟨(R u113 Z2509 113),Z5535,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3613,Z7178,(R (R Z377 u16 16) u24 24)⟩,⟨Z1231,Z4450,Z7746,Z1231⟩,⟨Z1867,Z5043,Z1867,Z1867⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z5680 u39 39) u103 103),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z531,Z3830,(R Z7337 u24 24),Z531⟩,⟨Z1375,(R (R Z4626 u39 39) u103 103),Z1375,Z1375⟩,⟨Z2182,Z5172,Z2182,Z2182⟩,⟨Z2854,(R Z6055 u24 24),Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u45 (R u29 Z3121 29) 45),(R Z6805 u128 128),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4100,(R (R Z7463 u16 16) u80 80),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z4814,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u125 125),Z5436,(R (R (R u109 Z2328 109) u110 110) u125 125),(R (R (R u109 Z2328 109) u110 110) u125 125)⟩⟩,⟨⟨Z250,Z3455,(R Z6970 u128 128),Z250⟩,⟨(R u93 Z1088 93),Z4319,(R Z7617 u128 128),(R u93 Z1088 93)⟩,⟨Z1800,Z4956,Z1800,Z1800⟩,⟨(R u49 Z2525 49),Z5571,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3649,(R (R (R Z7201 u16 16) u80 80) u128 128),(R u1 Z408 1)⟩,⟨Z1247,Z4491,Z7800,Z1247⟩,⟨(R u102 Z1969 102),Z5072,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2757 u38 38),Z5712,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z557,Z3884,(R Z7382 u128 128),Z557⟩,⟨Z1412,Z4654,Z1412,Z1412⟩,⟨Z2218,Z5217,Z2218,Z2218⟩,⟨(R Z2890 u128 128),(R (R Z6306 u16 16) u80 80),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3259 u125 125) u128 128),(R Z6847 u128 128),(R u1 Z101 1)⟩,⟨Z926,Z4146,(R (R (R Z7482 u16 16) u80 80) u128 128),Z926⟩,⟨(R u93 Z1581 93),Z4844,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2424 109),Z5460,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z290,Z3500,(R (R Z7068 u16 16) u80 80),Z290⟩,⟨Z1137,Z4368,(R Z7654 u24 24),Z1137⟩,⟨Z1828,Z4984,Z1828,Z1828⟩,⟨Z2574,Z5601,Z2574,Z2574⟩⟩,⟨⟨Z479,Z3722,Z7263,Z479⟩,⟨Z1310,Z4526,Z1310,Z1310⟩,⟨(R u102 Z2070 102),Z5114,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2789,Z5746,Z2789,Z2789⟩⟩,⟨⟨Z581,Z4000,(R (R Z7412 u16 16) u80 80),Z581⟩,⟨(R u84 Z1447 84),Z4694,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2239,Z5241,Z2239,Z2239⟩,⟨(R Z2971 u62 62),(R (R (R Z6347 u16 16) u80 80) u128 128),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3026 124),(R (R Z6749 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4047,(R (R (R (R Z7433 u16 16) u24 24) u80 80) u128 128),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1477 29),Z4751,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2275,Z5273,Z2275,Z2275⟩⟩,⟨⟨(R Z164 u20 20),Z3335,(R (R Z6886 u16 16) u80 80),(R Z164 u20 20)⟩,⟨(R u84 Z1020 84),Z4203,Z7512,(R u84 Z1020 84)⟩,⟨(R (R Z1655 u80 80) u128 128),Z4900,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2494 49),Z5509,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z347,Z3572,Z7089,Z347⟩,⟨Z1181,Z4426,(R Z7696 u128 128),Z1181⟩,⟨Z1853,Z5014,Z1853,Z1853⟩,⟨(R u113 Z2616 113),Z5643,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z511,Z3793,(R (R (R Z7306 u16 16) u80 80) u128 128),Z511⟩,⟨Z1355,Z4566,Z1355,Z1355⟩,⟨Z2157,Z5143,Z2157,Z2157⟩,⟨(R Z2837 u103 103),(R (R Z5834 u39 39) u103 103),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z3086 124),(R (R (R Z6781 u16 16) u24 24) u80 80),Z35⟩,⟨(R Z745 u16 16),Z4079,(R (R Z7449 u16 16) u80 80),(R Z745 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z4776 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2301 45),Z5309,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z185,Z3399,Z6946,Z185⟩,⟨(R u84 Z1039 84),Z4232,Z7546,(R u84 Z1039 84)⟩,⟨Z1736,Z4925,Z1736,Z1736⟩,⟨(R u113 Z2513 113),Z5541,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z382,Z3617,(R (R Z7189 u16 16) u80 80),Z382⟩,⟨Z1235,Z4466,Z7757,Z1235⟩,⟨Z1871,Z5053,Z1871,Z1871⟩,⟨(R u124 (R u84 Z2672 84) 124),(R (R Z5686 u39 39) u103 103),(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z541,Z3850,Z7345,Z541⟩,⟨Z1383,(R (R Z4631 u39 39) u103 103),Z1383,Z1383⟩,⟨(R Z2187 u110 110),Z5178,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z2864 u24 24),(R (R Z6174 u16 16) u80 80),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R Z6823 u24 24),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4119,(R (R (R Z7467 u16 16) u80 80) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1553,Z4821,Z1553,Z1553⟩,⟨Z2382,Z5442,Z2382,Z2382⟩⟩,⟨⟨Z261,Z3462,Z7001,Z261⟩,⟨Z1102,Z4331,(R Z7636 u24 24),Z1102⟩,⟨Z1815,Z4961,Z1815,Z1815⟩,⟨(R u49 Z2531 49),Z5577,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3665,Z7206,(R u65 Z446 65)⟩,⟨(R u29 Z1260 29),Z4499,(R Z7816 u128 128),(R u29 Z1260 29)⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z5094 u39 39) u103 103),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u102 Z2763 102),(R (R Z5726 u39 39) u103 103),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z562,Z3888,(R (R Z7400 u16 16) u80 80),Z562⟩,⟨Z1419,Z4660,Z1419,Z1419⟩,⟨Z2223,Z5224,Z2223,Z2223⟩,⟨(R u113 Z2921 113),(R (R Z6311 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3272,Z6851,(R u65 Z115 65)⟩,⟨(R Z957 u20 20),(R (R Z4159 u39 39) u103 103),(R (R (R Z7487 u16 16) u80 80) u128 128),(R Z957 u20 20)⟩,⟨(R u93 Z1591 93),(R (R Z4851 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2456,Z5469,Z2456,Z2456⟩⟩,⟨⟨Z294,Z3506,(R (R Z7072 u16 16) u80 80),Z294⟩,⟨Z1144,Z4378,(R Z7662 u24 24),Z1144⟩,⟨Z1832,Z4990,Z1832,Z1832⟩,⟨(R u49 Z2578 49),(R (R Z5609 u39 39) u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z489,Z3735,(R Z7271 u128 128),Z489⟩,⟨Z1321,Z4531,Z1321,Z1321⟩,⟨Z2075,(R (R Z5119 u39 39) u103 103),Z2075,Z2075⟩,⟨Z2805,(R (R Z5763 u39 39) u103 103),Z2805,Z2805⟩⟩,⟨⟨(R Z591 u16 16),Z4010,(R (R Z7416 u16 16) u80 80),(R Z591 u16 16)⟩,⟨Z1451,Z4708,Z1451,Z1451⟩,⟨Z2243,Z5247,Z2243,Z2243⟩,⟨(R u124 Z2976 124),(R Z6451 u24 24),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3031 124),Z6755,(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4052,(R (R Z7437 u16 16) u80 80),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1484 93),Z4756,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2280 124),(R (R Z5287 u39 39) u103 103),(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨Z172,Z3352,(R Z6931 u128 128),Z172⟩,⟨(R u84 Z1025 84),Z4208,Z7520,(R u84 Z1025 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4908,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2498 49),(R (R Z5524 u39 39) u103 103),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R Z351 u103 103),Z3582,(R Z7095 u24 24),(R Z351 u103 103)⟩,⟨Z1196,(R (R Z4437 u39 39) u103 103),Z7710,Z1196⟩,⟨Z1857,(R (R Z5030 u39 39) u103 103),Z1857,Z1857⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z5655 u39 39) u103 103),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z516,Z3800,Z7310,Z516⟩,⟨Z1359,Z4572,Z1359,Z1359⟩,⟨Z2161,Z5150,Z2161,Z2161⟩,⟨Z2841,Z5846,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z3094 124),(R (R Z6785 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z768,Z4084,(R (R Z7454 u16 16) u80 80),Z768⟩,⟨(R u29 Z1506 29),Z4783,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2308 45),(R (R Z5423 u39 39) u103 103),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3422,Z6950,(R u1 Z195 1)⟩,⟨(R u29 Z1044 29),Z4239,Z7555,(R u29 Z1044 29)⟩,⟨Z1753,Z4930,Z1753,Z1753⟩,⟨(R u113 Z2517 113),(R (R Z5559 u39 39) u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z398,Z3632,(R (R Z7193 u16 16) u80 80),Z398⟩,⟨(R u84 Z1239 84),Z4471,(R Z7775 u128 128),(R u84 Z1239 84)⟩,⟨(R u102 Z1951 102),Z5061,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u49 Z2682 49),Z5692,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z545,Z3861,(R Z7361 u128 128),Z545⟩,⟨Z1402,(R (R Z4635 u39 39) u103 103),Z1402,Z1402⟩,⟨Z2198,Z5186,Z2198,Z2198⟩,⟨Z2870,(R (R Z6235 u16 16) u80 80),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3211,Z6831,(R u65 Z71 65)⟩,⟨Z901,Z4124,(R (R Z7472 u16 16) u80 80),Z901⟩,⟨(R u29 Z1557 29),Z4827,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2394 45),Z5449,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u102 Z277 102),Z3467,(R Z7021 u128 128),(R u102 Z277 102)⟩,⟨(R Z1117 u24 24),Z4342,(R Z7643 u24 24),(R Z1117 u24 24)⟩,⟨Z1820,(R (R Z4971 u39 39) u103 103),Z1820,Z1820⟩,⟨(R u113 Z2550 113),(R (R Z5590 u39 39) u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z465,Z3707,Z7240,Z465⟩,⟨(R u93 Z1286 93),Z4512,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2048,Z5101,Z2048,Z2048⟩,⟨(R u126 Z2771 126),Z5732,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z567,Z3976,(R (R Z7404 u16 16) u80 80),Z567⟩,⟨(R (R Z1439 u20 20) u60 60),Z4672,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2230,Z5229,Z2230,Z2230⟩,⟨(R u113 Z2934 113),(R (R Z6321 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3285 u60 60) u62 62),Z6860,(R u65 Z125 65)⟩,⟨(R u84 Z967 84),Z4166,Z7491,(R u84 Z967 84)⟩,⟨(R u93 Z1595 93),(R (R Z4860 u39 39) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2460 u16 16),(R (R Z5483 u39 39) u103 103),(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨Z308,Z3531,(R (R Z7076 u16 16) u80 80),Z308⟩,⟨Z1148,Z4394,(R Z7669 u24 24),Z1148⟩,⟨Z1836,Z4995,Z1836,Z1836⟩,⟨(R u49 Z2588 49),Z5616,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z497,Z3758,(R Z7277 u128 128),Z497⟩,⟨Z1327,Z4538,Z1327,Z1327⟩,⟨(R u109 Z2115 109),Z5123,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2811 u39 39),Z5773,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z600,(R (R Z4020 u39 39) u103 103),(R (R Z7421 u16 16) u80 80),Z600⟩,⟨(R u84 Z1456 84),Z4733,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2249,Z5252,Z2249,Z2249⟩,⟨(R u126 (R u124 Z2985 124) 126),(R Z6567 u128 128),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 Z3035 124),(R Z6763 u128 128),(R u65 Z26 65)⟩,⟨(R Z695 u16 16),Z4062,(R (R Z7441 u16 16) u80 80),(R Z695 u16 16)⟩,⟨(R u93 Z1489 93),Z4763,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 Z2285 124),Z5293,(R u124 Z2285 124),(R u124 Z2285 124)⟩⟩,⟨⟨(R u84 Z177 84),Z3372,(R (R Z6935 u16 16) u80 80),(R u84 Z177 84)⟩,⟨(R u84 Z1029 84),Z4216,Z7525,(R u84 Z1029 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4913 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2505 49),Z5528,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z357,Z3593,(R (R Z7117 u24 24) u128 128),Z357⟩,⟨Z1200,Z4442,Z7739,Z1200⟩,⟨Z1862,Z5037,Z1862,Z1862⟩,⟨(R (R Z2654 u20 20) u60 60),Z5659,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z521,Z3823,(R Z7319 u128 128),Z521⟩,⟨Z1368,(R (R Z4621 u39 39) u103 103),Z1368,Z1368⟩,⟨Z2171,(R (R Z5166 u39 39) u103 103),Z2171,Z2171⟩,⟨Z2846,Z5865,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u124 Z3101 124) u128 128),(R (R Z6789 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z774 u80 80),Z4094,(R (R Z7459 u16 16) u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1529 93),Z4808,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2321 109),Z5430,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3434,Z6955,(R u65 Z232 65)⟩,⟨(R u93 Z1076 93),Z4252,Z7588,(R u93 Z1076 93)⟩,⟨Z1765,Z4936,Z1765,Z1765⟩,⟨(R u113 Z2521 113),(R (R Z5565 u39 39) u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3642,(R (R Z7197 u16 16) u80 80),(R Z403 u80 80)⟩,⟨Z1243,(R (R Z4484 u39 39) u103 103),Z7782,Z1243⟩,⟨(R u102 Z1960 102),Z5066,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2719 113),Z5698,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z550,Z3880,Z7371,Z550⟩,⟨Z1408,(R (R Z4647 u39 39) u103 103),Z1408,Z1408⟩,⟨Z2211,Z5210,Z2211,Z2211⟩,⟨Z2882,(R (R (R Z6301 u16 16) u24 24) u80 80),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3234,Z6841,(R u1 Z91 1)⟩,⟨(R Z907 u20 20),Z4138,(R (R Z7477 u16 16) u80 80),(R Z907 u20 20)⟩,⟨(R u29 Z1567 29),Z4834,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2411 109),(R (R Z5456 u39 39) u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u102 Z286 102),Z3493,(R Z7041 u24 24),(R u102 Z286 102)⟩,⟨(R Z1121 u24 24),Z4352,(R Z7648 u24 24),(R Z1121 u24 24)⟩,⟨Z1824,Z4979,Z1824,Z1824⟩,⟨(R u113 Z2555 113),Z5594,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z475,Z3715,Z7255,Z475⟩,⟨(R u93 Z1299 93),(R (R Z4522 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2055 u39 39),(R (R Z5107 u39 39) u103 103),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u126 (R u102 Z2777 102) 126),Z5738,(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨Z574,Z3984,(R (R Z7408 u16 16) u80 80),Z574⟩,⟨(R u124 Z1443 124),Z4676,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2235,Z5235,Z2235,Z2235⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R Z6341 u16 16) u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3320,Z6864,(R u65 Z129 65)⟩,⟨(R u84 Z971 84),Z4174,(R Z7500 u128 128),(R u84 Z971 84)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z4878 u39 39) u103 103),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R Z2483 u80 80) u110 110),Z5489,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨(R Z323 u39 39),Z3540,(R (R Z7080 u16 16) u80 80),(R Z323 u39 39)⟩,⟨(R Z1170 u24 24),Z4406,(R Z7678 u24 24),(R Z1170 u24 24)⟩,⟨Z1845,Z5002,Z1845,Z1845⟩,⟨(R u113 Z2602 113),(R (R Z5628 u39 39) u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z502,Z3762,(R (R (R Z7295 u16 16) u24 24) u80 80),Z502⟩,⟨Z1332,Z4551,Z1332,Z1332⟩,⟨(R u109 Z2128 109),Z5131,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2818,(R (R Z5818 u39 39) u103 103),Z2818,Z2818⟩⟩,⟨⟨Z611,Z4027,(R (R (R Z7425 u16 16) u24 24) u80 80),Z611⟩,⟨(R u29 Z1468 29),Z4738,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2257,Z5258,Z2257,Z2257⟩,⟨(R u126 Z2989 126),(R Z6650 u128 128),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38622 ok38622)
