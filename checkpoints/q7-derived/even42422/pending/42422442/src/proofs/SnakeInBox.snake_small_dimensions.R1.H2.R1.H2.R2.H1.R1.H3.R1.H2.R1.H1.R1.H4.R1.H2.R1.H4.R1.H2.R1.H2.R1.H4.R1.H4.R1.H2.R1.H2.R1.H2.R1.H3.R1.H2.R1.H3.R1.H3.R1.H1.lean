import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s29975 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195139) (lf 57349) (lf 57349)) (node (lf 6510092319) (lf 1080987066810892384) (lf 6510092319) (lf 6510092319)) (node (lf 12953559197) (lf 8855446057362144362542) (lf 12953559197) (lf 12953559197)) (node (lf 1013431976714764496) (lf 7969669054559328321544) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 11476770955) (lf 3473723) (lf 11476770955) (lf 11476770955)) (node (lf 1044936280432230536) (lf 12080021520) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 127557309112456) (lf 117661971955796) (lf 127557309112456) (lf 127557309112456)) (node (lf 16175145191) (lf 8560262104693537964044) (lf 16175145191) (lf 16175145191))) (node (node (lf 14161436819) (lf 98966985670672) (lf 14161436819) (lf 14161436819)) (node (lf 62125695688749) (lf 116558433779736) (lf 62125695688749) (lf 62125695688749)) (node (lf 14295916691) (lf 16845488142) (lf 14295916691) (lf 14295916691)) (node (lf 62129454063665) (lf 101165136543766) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3825410071) (lf 878307491996762156) (lf 3825410071) (lf 3825410071)) (node (lf 135801968418967) (lf 7084360459103108497438) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709622395033) (lf 1153018272033013808) (lf 123709622395033) (lf 123709622395033)) (node (lf 16577781943) (lf 9445831940813982957616) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597579) (lf 3162383) (lf 1597579) (lf 1597579)) (node (lf 1466531) (lf 1008889885857349648) (lf 1466531) (lf 1466531)) (node (lf 12953575583) (lf 7822320306140008218676) (lf 12953575583) (lf 12953575583)) (node (lf 1990887) (lf 9445525674049088651272) (lf 1990887) (lf 1990887))) (node (node (lf 95118293049477) (lf 3424599) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926403915789) (lf 1008916274136809488) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301325) (lf 698139315229851656) (lf 121510062301325) (lf 121510062301325)) (node (lf 110016382146554406048989228) (lf 7969822180245194080270) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117108257235091) (lf 139651063988240) (lf 117108257235091) (lf 117108257235091)) (node (lf 16174686383) (lf 6715389547731715719196) (lf 16174686383) (lf 16174686383)) (node (lf 1098999269854716052) (lf 1130494776001740822) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 141303419363505) (lf 96768029491236) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 119307280507029) (lf 819754099167117364) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416639157) (lf 112160789856286) (lf 12416639157) (lf 12416639157)) (node (lf 1826971) (lf 16846225512) (lf 1826971) (lf 1826971)) (node (lf 17248985273) (lf 9445804923614265196600) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 10000375941) (lf 3227941) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 1144000075715018768) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 141300197744817) (lf 8855401025763917086774) (lf 141300197744817) (lf 141300197744817)) (node (lf 7315693605) (lf 8707800026287440527368) (lf 7315693605) (lf 7315693605))) (node (node (lf 9961448974183116652550) (lf 3244397) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 6936768500368374268044) (lf 6641530511643681980440) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130855844003982) (lf 972862740790706184) (lf 130855844003982) (lf 130855844003982)) (node (lf 69826438324271) (lf 7969669061156398088212) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7822230220957683957892) (lf 734173611149213724) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 9371765730346996776988) (lf 1482805) (lf 1482805)) (node (lf 1108004270019068054) (lf 1130533259848810532) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1990771) (lf 118758396592166) (lf 1990771) (lf 1990771))) (node (node (lf 1302683) (lf 900827140743299136) (lf 1302683) (lf 1302683)) (node (lf 1581241) (lf 8264952087519248678956) (lf 1581241) (lf 1581241)) (node (lf 14832804045) (lf 1130538760359821392) (lf 14832804045) (lf 14832804045)) (node (lf 2056435) (lf 140753058660456) (lf 2056435) (lf 2056435)))) (node (node (node (lf 40133852274697) (lf 3440943) (lf 40133852274697) (lf 40133852274697)) (node (lf 15637880999) (lf 954857684640038928) (lf 15637880999) (lf 15637880999)) (node (lf 1459221260487196676) (lf 8855446067257749012544) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 7449927719) (lf 8707529812508821061644) (lf 7449927719) (lf 7449927719))) (node (node (lf 5435957263) (lf 3359103) (lf 5435957263) (lf 5435957263)) (node (lf 91277957943850287122137102) (lf 95667712540696) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12396716465226405969936) (lf 1130500272888872972) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 17114718383) (lf 135249863294996) (lf 17114718383) (lf 17114718383))) (node (node (lf 118209782161559) (lf 878296495940796446) (lf 118209782161559) (lf 118209782161559)) (node (lf 6936804533563976614036) (lf 116558702215196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691792317210304249880) (lf 1130538757541249062) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16443547829) (lf 127555160834096) (lf 16443547829) (lf 16443547829))) (node (node (lf 86441664369572064459407374) (lf 1080973872671359048) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1466539) (lf 131952938975276) (lf 1466539) (lf 1466539)) (node (lf 2089183) (lf 8707493781512778776584) (lf 2089183) (lf 2089183)) (node (lf 9408965512754617893054) (lf 9445804941206451241048) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 9518673074317735018500) (lf 3318163) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 4362313745) (lf 16107462768) (lf 4362313745) (lf 4362313745)) (node (lf 1564735) (lf 7084369478396991160372) (lf 1564735) (lf 1564735)) (node (lf 1153045214430691536) (lf 9076473698983914684424) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 7453250302387237781643) (lf 3375425) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7181033515) (lf 954863182198259728) (lf 7181033515) (lf 7181033515)) (node (lf 1679563) (lf 123159664394326) (lf 1679563) (lf 1679563)) (node (lf 1908965) (lf 82472901722126) (lf 1908965) (lf 1908965))) (node (node (lf 46731190509587) (lf 107215269134352) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737416605713) (lf 9371954879332323426328) (lf 35737416605713) (lf 35737416605713)) (node (lf 8929188018558074372242) (lf 698140415546802196) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 111225344864161882050265136) (lf 8781478923887937257494) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 48932092846103) (lf 1080958479508570156) (lf 48932092846103) (lf 48932092846103)) (node (lf 9076653869361651925142) (lf 8264961087021922041886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007709) (lf 1130522266074546232) (lf 1007709) (lf 1007709)) (node (lf 9372058511608756486326) (lf 127555697705016) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1089541) (lf 3277077) (lf 1089541) (lf 1089541)) (node (lf 12148121765) (lf 711654505045000208) (lf 12148121765) (lf 12148121765)) (node (lf 17114325175) (lf 123157382692916) (lf 17114325175) (lf 17114325175)) (node (lf 1925315) (lf 8707691939896383438856) (lf 1925315) (lf 1925315))) (node (node (lf 774704907278172292) (lf 3318163) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 97318390292645) (lf 1008918473160097808) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062963875027697804) (lf 738675560167014408) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 132507057823949) (lf 127552879132686) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 99516339658901) (lf 878296495538143256) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607917) (lf 94568469331996) (lf 132504104607917) (lf 132504104607917)) (node (lf 103367511432038939215151126) (lf 16845553686) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419347153) (lf 114360215797796) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 101715094446217) (lf 12080930868) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719513) (lf 117658348077086) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056395) (lf 16846274670) (lf 2056395) (lf 2056395)) (node (lf 17248887001) (lf 134154378182736) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 1006706695) (lf 3162407) (lf 1006706695) (lf 1006706695)) (node (lf 12282290311) (lf 864777994168942608) (lf 12282290311) (lf 12282290311)) (node (lf 1153027620231151800) (lf 139650191573046) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906709733) (lf 8781623031379431981064) (lf 15906709733) (lf 15906709733))) (node (node (lf 96217938911367) (lf 3408241) (lf 96217938911367) (lf 96217938911367)) (node (lf 8707709974640019669132) (lf 85772107743256) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 1071941932593037320) (lf 1712209) (lf 1712209)) (node (lf 132507192090799) (lf 8707655917696434176020) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 30238650343447) (lf 878300893853155356) (lf 30238650343447) (lf 30238650343447)) (node (lf 64325255864357) (lf 8265006121918684200988) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287348821) (lf 792724804284579878) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443662515) (lf 140748629475366) (lf 16443662515) (lf 16443662515))) (node (node (lf 1946329101) (lf 1008911880586788928) (lf 1946329101) (lf 1946329101)) (node (lf 516139) (lf 8265006130714777223212) (lf 516139) (lf 516139)) (node (lf 8523620447) (lf 1130537661385048152) (lf 8523620447) (lf 8523620447)) (node (lf 115457138711704186634747998) (lf 135255903092846) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 9740205143287027277830) (lf 3211569) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15637815461) (lf 819750793317302288) (lf 15637815461) (lf 15637815461)) (node (lf 5436416009) (lf 8855355999663247949896) (lf 5436416009) (lf 5436416009)) (node (lf 15638257831) (lf 7969786150348663422988) (lf 15638257831) (lf 15638257831))) (node (node (lf 3288473613) (lf 3473791) (lf 3288473613) (lf 3288473613)) (node (lf 96218744414351) (lf 98966247473176) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101206729) (lf 972862741059141644) (lf 15101206729) (lf 15101206729)) (node (lf 70926084202605) (lf 9002947938064399990804) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 118208171532423) (lf 918841536971112478) (lf 118208171532423) (lf 118208171532423)) (node (lf 9002857884217955877012) (lf 8855446047466539712540) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509769) (lf 11812429872) (lf 123709622509769) (lf 123709622509769)) (node (lf 69826975260727) (lf 135251742343216) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 999903581552459926) (lf 1080976073842098252) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 2056363) (lf 8264961095818015064110) (lf 2056363) (lf 2056363)) (node (lf 6510288977) (lf 8707502788712033533960) (lf 6510288977) (lf 6510288977)) (lf 70927023611969)))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 6509764625) (lf 17047249022) (lf 6509764625) (lf 6509764625)) (node (lf 4228309039) (lf 7379562419573154644020) (lf 4228309039) (lf 4228309039)) (node (lf 942187) (lf 8707601867903835865096) (lf 942187) (lf 942187))) (node (node (lf 42334217707533) (lf 3547567) (lf 42334217707533) (lf 42334217707533)) (node (lf 11745452171) (lf 918839882200645648) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 139653010145376) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 96766553096206) (lf 1925227) (lf 1925227))) (node (node (lf 29139004465157) (lf 116561319460880) (lf 29139004465157) (lf 29139004465157)) (node (lf 11216124835161333678124) (lf 7084261378811794538524) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7852433429) (lf 1130504671472320532) (lf 7852433429) (lf 7852433429)) (node (lf 132507192107241) (lf 127553416003606) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 31337759285257) (lf 878301994572759086) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558581) (lf 7822284265248361283614) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827037) (lf 1107986673805738040) (lf 1827037) (lf 1827037)) (node (lf 17249001705) (lf 140749837434936) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 2483134469) (lf 3490077) (lf 2483134469) (lf 2483134469)) (node (lf 15369412773) (lf 819740897712504848) (lf 15369412773) (lf 15369412773)) (node (lf 9371810785588483047582) (lf 7527136373262611120182) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1597603) (lf 118756383326216) (lf 1597603) (lf 1597603))) (node (node (lf 7527046286980775231620) (lf 3195235) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390243469) (lf 14227767312) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730827) (lf 792718755695558664) (lf 16040730827) (lf 16040730827)) (node (lf 1080994218402152652) (lf 8560226076996030562318) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 117110136316053) (lf 900827138058944536) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691421747) (lf 8855220867485170778140) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415315) (lf 1130494776941264932) (lf 135804250415315) (lf 135804250415315)) (node (lf 132506789224625) (lf 140748495257636) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 828746454143238280) (lf 900827140072210486) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639129) (lf 131951999451166) (lf 12416639129) (lf 12416639129)) (node (lf 6510321749) (lf 16846340214) (lf 6510321749) (lf 6510321749)) (node (lf 1153056760913526968) (lf 129756868477016) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 2617434119) (lf 3309863) (lf 2617434119) (lf 2617434119)) (node (lf 11879637157) (lf 1008893184392282128) (lf 11879637157) (lf 11879637157)) (node (lf 1663171) (lf 8265060184905422045248) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 8781713103371979554824) (lf 15906676901) (lf 15906676901))) (node (node (lf 783713206178758790) (lf 3309941) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61026184060967) (lf 8855148807692109463576) (lf 61026184060967) (lf 61026184060967)) (node (lf 62128917192781) (lf 1130538755527983112) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735727) (lf 7674674278363839266836) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 87421443301523) (lf 900827138327379996) (lf 87421443301523) (lf 87421443301523)) (node (lf 99517816152213) (lf 7527172387765978988572) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287348761) (lf 16845684774) (lf 53332287348761) (lf 53332287348761)) (node (lf 9224480056519836713138) (lf 101166881374256) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 846763051944411276) (lf 12886237248) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548467) (lf 8855337969871575646252) (lf 1548467) (lf 1548467)) (node (lf 8523603999) (lf 1130534363923857512) (lf 8523603999) (lf 8523603999)) (node (lf 115457101795695841518534718) (lf 140753998184566) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13490004103) (lf 3408183) (lf 13490004103) (lf 13490004103)) (node (lf 12416589961) (lf 963865983540641808) (lf 12416589961) (lf 12416589961)) (node (lf 57730333810761) (lf 131954818023496) (lf 57730333810761) (lf 57730333810761)) (node (lf 1108016365787996326) (lf 7674674273965792755724) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 44533509398537) (lf 107212584452112) (lf 44533509398537) (lf 44533509398537)) (node (lf 7010555477762724118670) (lf 8265006119719660945432) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132505178579145) (lf 1130534357749841932) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856913457) (lf 9076536757075279380502) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7896026205551489900690) (lf 1008913529518686238) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 65424767508519) (lf 9372026939125384740892) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441666201) (lf 1044931880975925296) (lf 119311441666201) (lf 119311441666201)) (node (lf 13798700558169410289718) (lf 8707800048277673082928) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 2080612369) (lf 1008922877850550356) (lf 2080612369) (lf 2080612369)) (node (lf 4362575925) (lf 8265006131814288850990) (lf 4362575925) (lf 4362575925)) (node (lf 123710025179345) (lf 81372987424776) (lf 123710025179345) (lf 123710025179345)) (lf 17249067201)))) (node (node (node (node (lf 1335431) (lf 3326217) (lf 1335431) (lf 1335431)) (node (lf 319523) (lf 783709901133381648) (lf 319523) (lf 319523)) (node (lf 8523341871) (lf 8855301945472603127860) (lf 8523341871) (lf 8523341871)) (node (lf 1990885) (lf 7674638242969750470664) (lf 1990885) (lf 1990885))) (node (node (lf 81000834017453136196747268) (lf 3342661) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59926403964965) (lf 12885426192) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114947084) (lf 698134917183275016) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 8781442890692871716878) (lf 16040943787) (lf 16040943787))) (node (node (lf 83418980840614172431630340) (lf 131952334995472) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11879702701) (lf 8855148809891132719132) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269854716114) (lf 1130533258775068692) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 141303419363561) (lf 8707800033984021921814) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5973155865) (lf 918841538044854318) (lf 5973155865) (lf 5973155865)) (node (lf 1405154423445291032) (lf 105563719991326) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1810587) (lf 16846028880) (lf 1810587) (lf 1810587)) (node (lf 16577798329) (lf 9002947957855609290808) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 303109) (lf 3473695) (lf 303109) (lf 303109)) (node (lf 8412526040113556504708) (lf 954848888546885648) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8657575993) (lf 109963377180726) (lf 8657575993) (lf 8657575993)) (node (lf 860261) (lf 134149546344456) (lf 860261) (lf 860261))) (node (node (lf 25840603766799) (lf 3228009) (lf 25840603766799) (lf 25840603766799)) (node (lf 130304007577741) (lf 16107044880) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730767) (lf 1130504670667014152) (lf 16040730767) (lf 16040730767)) (node (lf 1067481769849749676) (lf 9445669792535699652622) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 6641530511650192507012) (lf 1080971123154092056) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282388627) (lf 7527082315773431414812) (lf 12282388627) (lf 12282388627)) (node (lf 135804116164759) (lf 16845668388) (lf 135804116164759) (lf 135804116164759)) (node (lf 8892402629997261095088) (lf 8707655927592038826022) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 972878684850651272) (lf 1080971125167358006) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12416622745) (lf 8855220876281263800364) (lf 12416622745) (lf 12416622745)) (node (lf 6241820701) (lf 1130531063778312272) (lf 6241820701) (lf 6241820701)) (node (lf 1153055660596461752) (lf 140751984918616) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 10134610055) (lf 3457325) (lf 10134610055) (lf 10134610055)) (node (lf 12416589991) (lf 783720896249823248) (lf 12416589991) (lf 12416589991)) (node (lf 5704851461) (lf 8855392024062220468288) (lf 5704851461) (lf 5704851461)) (node (lf 7449944167) (lf 8707502790911056789516) (lf 7449944167) (lf 7449944167))) (node (node (lf 1140973577) (lf 3449251) (lf 1140973577) (lf 1140973577)) (node (lf 91276186993368266130636814) (lf 8855211858086892765208) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 53331750363153) (lf 738675560435449868) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040943791) (lf 114359142055956) (lf 16040943791) (lf 16040943791))) (node (node (lf 100615985504407) (lf 1008913529384468508) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702591025317) (lf 8855355975473992138780) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972287513) (lf 1130533259983028262) (lf 48933972287513) (lf 48933972287513)) (node (lf 1675403389523623988) (lf 9076626843361478115376) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 8117414155484147122316) (lf 918844288233209928) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564851) (lf 8855392013067104190508) (lf 1564851) (lf 1564851)) (node (lf 15101321375) (lf 6789032397843495747592) (lf 15101321375) (lf 15101321375)) (node (lf 9445881521099734106334) (lf 8707908152260916215888) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 900803497552822404) (lf 3211577) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 828759099600830600) (lf 864790088797028368) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 128107668971721) (lf 8855446073854818779212) (lf 128107668971721) (lf 128107668971721)) (node (lf 13282160193960349040712) (lf 135249326424076) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 12013707411) (lf 107212987154448) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959233624260750) (lf 7896107267041817853976) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 1130494775464869902) (lf 1728595) (lf 1728595)) (node (lf 62129722695729) (lf 96767089967126) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1253401) (lf 1144021518340046878) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 7084333437505344225310) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622493337) (lf 1130533260654116912) (lf 123709622493337) (lf 123709622493337)) (node (lf 17114783975) (lf 9445705840024416354352) (lf 17114783975) (lf 17114783975))) (node (node (lf 4362330137) (lf 1008923977362178134) (lf 4362330137) (lf 4362330137)) (node (lf 4094074909) (lf 112161863598126) (lf 4094074909) (lf 4094074909)) (node (lf 141302345474265) (lf 6124994647185017716744) (lf 141302345474265) (lf 141302345474265)) (lf 17248952513))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 1946361873) (lf 1080987068958376032) (lf 1946361873) (lf 1946361873)) (node (lf 12685058221) (lf 123156980039726) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942040) (lf 8559964864919107715080) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 13624254603) (lf 3506491) (lf 13624254603) (lf 13624254603)) (node (lf 1044936280432214152) (lf 864791188308672528) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 127557845983368) (lf 123159530176596) (lf 127557845983368) (lf 127557845983368)) (node (lf 1908967) (lf 8707836057283482812428) (lf 1908967) (lf 1908967))) (node (node (lf 7748434236364146507923) (lf 100066497314832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416622097) (lf 117657945423896) (lf 35737416622097) (lf 35737416622097)) (node (lf 16309215443) (lf 1130533258372415502) (lf 16309215443) (lf 16309215443)) (node (lf 70926083956785) (lf 7674674279463350894614) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 5972893719) (lf 900827139401121836) (lf 5972893719) (lf 5972893719)) (node (lf 135801968320663) (lf 8264952079822667284510) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272217) (lf 12349300792) (lf 15101272217) (lf 15101272217)) (node (lf 16577650871) (lf 9445840948013237714992) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1335443) (lf 3244303) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 1080947480969019408) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 112162266251316) (lf 17114341567) (lf 17114341567)) (node (lf 1892547) (lf 101164197019656) (lf 1892547) (lf 1892547))) (node (node (lf 112710479093893) (lf 3490135) (lf 112710479093893) (lf 112710479093893)) (node (lf 90671650296583557193433100) (lf 1080973869248479248) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306155323533) (lf 1130484879457419272) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057873101) (lf 8707691943194918322190) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 99516339626131) (lf 878287699444989976) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607919) (lf 7084324429206577840156) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761367) (lf 1130500273559961622) (lf 1761367) (lf 1761367)) (node (lf 132507191877809) (lf 8707655926492527198244) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 101715094462601) (lf 878307492533633076) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107974297) (lf 8855392005370522796062) (lf 101717107974297) (lf 101717107974297)) (node (lf 1728715) (lf 15838961772) (lf 1728715) (lf 1728715)) (node (lf 16443580633) (lf 118761215164496) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 11074117765) (lf 3260709) (lf 11074117765) (lf 11074117765)) (node (lf 12282355879) (lf 774706000279355408) (lf 12282355879) (lf 12282355879)) (node (lf 141300197695665) (lf 117659958689846) (lf 141300197695665) (lf 141300197695665)) (node (lf 958565) (lf 9445669789237164769288) (lf 958565) (lf 958565))) (node (node (lf 96217938911371) (lf 3162479) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709976289488486564) (lf 7084252369413516525592) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071978771065159822) (lf 1130522262853320712) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 13503521126143666995246) (lf 6789194534027151147028) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7822230220957885309060) (lf 878288799225069596) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339638579237) (lf 7379562406379015110684) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108007568621101206) (lf 1130534359360454692) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 7986913395) (lf 127554489745446) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269907) (lf 918841539252813888) (lf 1269907) (lf 1269907)) (node (lf 12953526425) (lf 98967589650476) (lf 12953526425) (lf 12953526425)) (node (lf 14832803997) (lf 1130531064315183192) (lf 14832803997) (lf 14832803997)) (node (lf 2056427) (lf 130857722298476) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9739988966106397196292) (lf 3457327) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637733513) (lf 1080958476085461008) (lf 15637733513) (lf 15637733513)) (node (lf 1646665) (lf 123158187999296) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 8707538819708075819020) (lf 7986798631) (lf 7986798631))) (node (node (lf 44533509398543) (lf 3383707) (lf 44533509398543) (lf 44533509398543)) (node (lf 97318524477583) (lf 6715425574329711493144) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432137) (lf 828739301008433164) (lf 14027432137) (lf 14027432137)) (node (lf 9372026984762366017710) (lf 140747421515796) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 100615985488019) (lf 878297595452440606) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857885867424759972) (lf 9371900838335818137628) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509781) (lf 828759092217905179) (lf 123709622509781) (lf 123709622509781)) (node (lf 16443416757) (lf 129754184122416) (lf 16443416757) (lf 16443416757))) (node (node (lf 105014031999119) (lf 1080973874818842696) (lf 105014031999119) (lf 105014031999119)) (node (lf 1466523) (lf 139649520484396) (lf 1466523) (lf 1466523)) (node (lf 1826975) (lf 78074452492296) (lf 1826975) (lf 1826975)) (lf 2105473)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 6509797393) (lf 16107724912) (lf 6509797393) (lf 6509797393)) (node (lf 4362592311) (lf 7379517383576880857140) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 9445408580458776805384) (lf 843877) (lf 843877))) (node (node (lf 1155085) (lf 3408193) (lf 1155085) (lf 1155085)) (node (lf 11745468587) (lf 963870381587218448) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 131955757547606) (lf 13758980235) (lf 13758980235)) (node (lf 16175145161) (lf 6494001589552452780046) (lf 16175145161) (lf 16175145161))) (node (node (lf 29139004497941) (lf 109962102112272) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446957) (lf 131951596797976) (lf 62126769446957) (lf 62126769446957)) (node (lf 1744981) (lf 1130493676355878932) (lf 1744981) (lf 1744981)) (node (lf 111225898279995991998988336) (lf 9445561710542689075222) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1677893641) (lf 1080971124496269356) (lf 1677893641) (lf 1677893641)) (node (lf 9076626847213796245654) (lf 8855256897381701435422) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778323) (lf 1130533261190987832) (lf 778323) (lf 778323)) (node (lf 17249001717) (lf 129754720993336) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 872488965) (lf 3375389) (lf 872488965) (lf 872488965)) (node (lf 11611185285) (lf 774704900767711248) (lf 11611185285) (lf 11611185285)) (node (lf 12819226783) (lf 131953475846196) (lf 12819226783) (lf 12819226783)) (node (lf 1925283) (lf 8781478916191355863048) (lf 1925283) (lf 1925283))) (node (node (lf 918820095354028164) (lf 3375457) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 97318390292621) (lf 1080976068271767568) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 1130493675550572552) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057823917) (lf 135249460641806) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117108525703317) (lf 878297595049787416) (lf 117108525703317) (lf 117108525703317)) (node (lf 16174817457) (lf 6715398554930970476572) (lf 16174817457) (lf 16174817457)) (node (lf 12618104419557713788950) (lf 972862741730230294) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141303419347121) (lf 118758262374436) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 119307280490633) (lf 13087703092) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953526455) (lf 8855446048566051340318) (lf 12953526455) (lf 12953526455)) (node (lf 1663131) (lf 16375832692) (lf 1663131) (lf 1663131)) (node (lf 17248886969) (lf 135253889826896) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 1543577607) (lf 3211559) (lf 1543577607) (lf 1543577607)) (node (lf 100617059360903) (lf 900806791724777488) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620231151792) (lf 8265042170506912530496) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16443580645) (lf 9076770936559321677832) (lf 16443580645) (lf 16443580645))) (node (node (lf 10671480967) (lf 3457393) (lf 10671480967) (lf 10671480967)) (node (lf 8707709976289488437388) (lf 6346391613663047041048) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53331750395977) (lf 1130534357481406472) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194343) (lf 9002803822876323872788) (lf 16175194343) (lf 16175194343))) (node (node (lf 47830836387863) (lf 819744752848519196) (lf 47830836387863) (lf 47830836387863)) (node (lf 64325255864341) (lf 8855301932278463594524) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106603593) (lf 1130500274633703462) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577880275) (lf 7969930279830390702118) (lf 16577880275) (lf 16577880275))) (node (node (lf 85837127663780156267462668) (lf 1008913531800387648) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 417835) (lf 8855301941074556616748) (lf 417835) (lf 417835)) (node (lf 6510338079) (lf 1130538760896692312) (lf 6510338079) (lf 6510338079)) (node (lf 115457138711704186634747966) (lf 140753461313646) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 9740205143287027277828) (lf 3244337) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12416491657) (lf 864786790262095888) (lf 12416491657) (lf 12416491657)) (node (lf 7047159881) (lf 112163608428616) (lf 7047159881) (lf 7047159881)) (node (lf 16577847527) (lf 8707655913298387664908) (lf 16577847527) (lf 16577847527))) (node (node (lf 5435957261) (lf 3506559) (lf 5435957261) (lf 5435957261)) (node (lf 131403384971407) (lf 100065759117336) (lf 131403384971407) (lf 131403384971407)) (node (lf 16174948553) (lf 1130522263121756172) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946225) (lf 8560262109091584475156) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 118209782210711) (lf 954870333990141982) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857885867424645268) (lf 123155772080156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101272279) (lf 16845766704) (lf 15101272279) (lf 15101272279)) (node (lf 69826975162455) (lf 140749300564016) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 999903581552459918) (lf 13691805772) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 2056347) (lf 100067235512366) (lf 2056347) (lf 2056347)) (node (lf 8657838169) (lf 5534689829625983565832) (lf 8657838169) (lf 8657838169)) (lf 70926084087873)))) (node (node (node (node (lf 1597573) (lf 3178761) (lf 1597573) (lf 1597573)) (node (lf 6510092313) (lf 702645106632753168) (lf 6510092313) (lf 6510092313)) (node (lf 4228309023) (lf 7527136372163099492404) (lf 4228309023) (lf 4228309023)) (node (lf 13060808272824844976162) (lf 91268592222216) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 42334217805837) (lf 3195205) (lf 42334217805837) (lf 42334217805837)) (node (lf 15772016811) (lf 954868679756480528) (lf 15772016811) (lf 15772016811)) (node (lf 7315529805) (lf 139654083887216) (lf 7315529805) (lf 7315529805)) (node (lf 7449976939) (lf 7969786151448175050766) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801187861) (lf 117660831105040) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124826914795126800) (lf 7526983236581629083676) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311307530389) (lf 10403086356) (lf 119311307530389) (lf 119311307530389)) (node (lf 141303419363565) (lf 134150485868566) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 48932092846101) (lf 864786796906020910) (lf 48932092846101) (lf 48932092846101)) (node (lf 31339772813337) (lf 7896071241543333707806) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810643) (lf 1130538758749208632) (lf 1810643) (lf 1810643)) (node (lf 17249001689) (lf 7969930289725995352120) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 106501) (lf 3359007) (lf 106501) (lf 106501)) (node (lf 15369281669) (lf 864776894657298448) (lf 15369281669) (lf 15369281669)) (node (lf 1581121) (lf 7822284278442500816950) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 127552476479496) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 918828892453707908) (lf 3342691) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 130304007577765) (lf 14362001424) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027415695) (lf 1130500272620437512) (lf 14027415695) (lf 14027415695)) (node (lf 1080994218402152620) (lf 8707800029585975410702) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 99516339626117) (lf 918841536568459288) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282405043) (lf 95667980976156) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748119) (lf 1130500274499485732) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303419117745) (lf 6789194543922755797030) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 972861642219094152) (lf 954870335600754742) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953526453) (lf 139648580960286) (lf 12953526453) (lf 12953526453)) (node (lf 6510321741) (lf 17181139072) (lf 6510321741) (lf 6510321741)) (node (lf 1153056760913395896) (lf 130856380121176) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 9597689991) (lf 3326247) (lf 9597689991) (lf 9597689991)) (node (lf 12416508069) (lf 1080950779503951888) (lf 12416508069) (lf 12416508069)) (node (lf 1728707) (lf 112163071557696) (lf 1728707) (lf 1728707)) (node (lf 16443547813) (lf 9003074032256896827400) (lf 16443547813) (lf 16443547813))) (node (node (lf 9346855575561) (lf 3162487) (lf 9346855575561) (lf 9346855575561)) (node (lf 61026184060943) (lf 86871619387416) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750395921) (lf 1153006725885853704) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194287) (lf 7969822183543728963604) (lf 16175194287) (lf 16175194287))) (node (node (lf 100615582834835) (lf 918841536836894748) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702322573461) (lf 7822320292945868685340) (lf 134702322573461) (lf 134702322573461)) (node (lf 48934106505241) (lf 1130517866820010022) (lf 48934106505241) (lf 48934106505241)) (node (lf 2007157) (lf 7674674293757002055728) (lf 2007157) (lf 2007157))) (node (node (lf 990878240020267148) (lf 13087801408) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548459) (lf 109962706092076) (lf 1548459) (lf 1548459)) (node (lf 15101321431) (lf 1130537662727225452) (lf 15101321431) (lf 15101321431)) (node (lf 141304358953199) (lf 8560262142076933308496) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 10268778629) (lf 3424567) (lf 10268778629) (lf 10268778629)) (node (lf 15637881009) (lf 1080959575597105168) (lf 15637881009) (lf 15637881009)) (node (lf 48933703852041) (lf 139651399532616) (lf 48933703852041) (lf 48933703852041)) (node (lf 1908841) (lf 8707691942095406694412) (lf 1908841) (lf 1908841))) (node (node (lf 5436219409) (lf 89620666875920) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651750) (lf 8855301930079440338968) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132506252353741) (lf 1130537656284774412) (lf 132506252353741) (lf 132506252353741)) (node (lf 70926084202545) (lf 6494001593950499291158) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 7896026202252887867526) (lf 1080971123556745246) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 65424767508503) (lf 139648446742556) (lf 65424767508503) (lf 65424767508503)) (node (lf 14564384921) (lf 1130531061630828592) (lf 14564384921) (lf 14564384921)) (node (lf 17114783987) (lf 9076734929752535203888) (lf 17114783987) (lf 17114783987))) (node (node (lf 4362330141) (lf 1080980471888609364) (lf 4362330141) (lf 4362330141)) (node (lf 4362575917) (lf 8855301942174068244526) (lf 4362575917) (lf 4362575917)) (node (lf 141302345490649) (lf 7674512142180183867400) (lf 141302345490649) (lf 141302345490649)) (lf 141304358904001)))) (node (node (node (node (lf 1597575) (lf 3195149) (lf 1597575) (lf 1597575)) (node (lf 1351843) (lf 810731499300257808) (lf 1351843) (lf 1351843)) (node (lf 8523341855) (lf 105565196386356) (lf 8523341855) (lf 8523341855)) (node (lf 1876163) (lf 7969786148149640167432) (lf 1876163) (lf 1876163))) (node (node (lf 95118293049483) (lf 3391821) (lf 95118293049483) (lf 95118293049483)) (node (lf 26941055082509) (lf 1144019866924613648) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323595) (lf 1130480481410842632) (lf 130306155323595) (lf 130306155323595)) (node (lf 9224444023324234301610) (lf 9076590795872761413646) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 83418980840616371656237060) (lf 131954482479120) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 106114751783085) (lf 86871887822876) (lf 106114751783085) (lf 106114751783085)) (node (lf 990910679573217428) (lf 1130537656821645332) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 132507192074449) (lf 9076734915458884042774) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 48932092846089) (lf 1008901984982138926) (lf 48932092846089) (lf 48932092846089)) (node (lf 1405158271937331224) (lf 9371810767442782191646) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1827027) (lf 14496784472) (lf 1827027) (lf 1827027)) (node (lf 16577667257) (lf 9445669815625443835960) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 9463472261) (lf 3490079) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 1008892084880637968) (lf 1368103) (lf 1368103)) (node (lf 8657575985) (lf 8265060179407863906358) (lf 8657575985) (lf 8657575985)) (node (lf 7047258149) (lf 135249057988616) (lf 7047258149) (lf 7047258149))) (node (node (lf 25840603750407) (lf 3260777) (lf 25840603750407) (lf 25840603750407)) (node (lf 103915460010125) (lf 17046683664) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040681615) (lf 10402988040) (lf 16040681615) (lf 16040681615)) (node (lf 1080994217999302828) (lf 8707836058382994440206) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7822122132367603810436) (lf 10939990040) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16308953267) (lf 98966515908636) (lf 16308953267) (lf 16308953267)) (node (lf 1108007568621101266) (lf 1130522264732368932) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9445818464107209818288) (lf 9076590809066900946982) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 237595) (lf 12215148598) (lf 237595) (lf 237595)) (node (lf 1515701) (lf 95669054717996) (lf 1515701) (lf 1515701)) (node (lf 15101305045) (lf 1130533262801600592) (lf 15101305045) (lf 15101305045)) (node (lf 2056315) (lf 129757942218856) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208351879) (lf 3506477) (lf 11208351879) (lf 11208351879)) (node (lf 11879637129) (lf 810742494416699408) (lf 11879637129) (lf 11879637129)) (node (lf 1459221260487196744) (lf 116561118134336) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 7986815079) (lf 81373255860236) (lf 7986815079) (lf 7986815079))) (node (node (lf 26939175854089) (lf 3187075) (lf 26939175854089) (lf 26939175854089)) (node (lf 91277957943850287122169894) (lf 94568200896536) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843385361) (lf 1130493675819008012) (lf 62127843385361) (lf 62127843385361)) (node (lf 17114718439) (lf 118757188632596) (lf 17114718439) (lf 17114718439))) (node (node (lf 118208171548823) (lf 1080971123422527516) (lf 118208171548823) (lf 118208171548823)) (node (lf 103915996881045) (lf 112160655638556) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287234073) (lf 1071947981182058534) (lf 53332287234073) (lf 53332287234073)) (node (lf 16443662549) (lf 9445561724836340236336) (lf 16443662549) (lf 16443662549))) (node (node (lf 1302559) (lf 954873085252239432) (lf 1302559) (lf 1302559)) (node (lf 1564843) (lf 117659287601196) (lf 1564843) (lf 1564843)) (node (lf 1827031) (lf 76974940848136) (lf 1827031) (lf 1827031)) (node (lf 9445881521099734106302) (lf 9003074071839315427408) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1138699) (lf 3277113) (lf 1138699) (lf 1138699)) (node (lf 1044936280432230564) (lf 900818886352863248) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 119311039013001) (lf 123158993305676) (lf 119311039013001) (lf 119311039013001)) (node (lf 1621353597059760200) (lf 7969930265536739541004) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 14161191059) (lf 94568939094032) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 8265042148516679974936) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 792718756098211854) (lf 5839167571) (lf 5839167571)) (node (lf 70926084186161) (lf 7674638250666331865110) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1677910037) (lf 783720904101576748) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730988573316399126) (lf 8264925058224903012382) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311307448473) (lf 1130534360165761072) (lf 119311307448473) (lf 119311307448473)) (node (lf 17114783959) (lf 9003074054247129382960) (lf 17114783959) (lf 17114783959))) (node (node (lf 6509813785) (lf 1080981571400237142) (lf 6509813785) (lf 6509813785)) (node (lf 4094009373) (lf 8855392014166615818286) (lf 4094009373) (lf 4094009373)) (node (lf 141302345474257) (lf 6789077433839769534472) (lf 141302345474257) (lf 141302345474257)) (lf 17248821441))))) (node (node (node (node (node (lf 155655) (lf 3260675) (lf 155655) (lf 155655)) (node (lf 4362313753) (lf 15033720928) (lf 4362313753) (lf 4362313753)) (node (lf 12685058205) (lf 131953073193006) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564942032) (lf 8707538817509052563464) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11476787339) (lf 3522875) (lf 11476787339) (lf 11476787339)) (node (lf 1400875) (lf 900819985864507408) (lf 1400875) (lf 1400875)) (node (lf 1044953874766045320) (lf 131955623329876) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16175145189) (lf 8707529813608332689422) (lf 16175145189) (lf 16175145189))) (node (node (lf 1220629) (lf 105557411520528) (lf 1220629) (lf 1220629)) (node (lf 62126769446959) (lf 8855446045267516456984) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430134419) (lf 1071941932995690510) (lf 14430134419) (lf 14430134419)) (node (lf 111225898279995991999184976) (lf 7969822184643240591382) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 31337759301641) (lf 918828892922937388) (lf 31337759301641) (lf 31337759301641)) (node (lf 7010591510958326464662) (lf 98966650126366) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564270233) (lf 16845832248) (lf 14564270233) (lf 14564270233)) (node (lf 140204310421719) (lf 114361557975096) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1597587) (lf 3375377) (lf 1597587) (lf 1597587)) (node (lf 10773348923200854310916) (lf 10200743952) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12819292335) (lf 116560312827956) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 7674674271766769500168) (lf 1892515) (lf 1892515))) (node (node (lf 112711552835717) (lf 3211609) (lf 112711552835717) (lf 112711552835717)) (node (lf 90673421238059478307651620) (lf 13422362640) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062970472298815690) (lf 698140414741495816) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 132507057873069) (lf 9445561706144642564110) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117108525670547) (lf 734173610880778264) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460909) (lf 7379472334386467536924) (lf 12953460909) (lf 12953460909)) (node (lf 65426915254295) (lf 1130504671606538262) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303419347177) (lf 9445525689442251440164) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 119307280507017) (lf 900818892459933748) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416639157) (lf 116558836432926) (lf 12416639157) (lf 12416639157)) (node (lf 2056403) (lf 16846258284) (lf 2056403) (lf 2056403)) (node (lf 16443580601) (lf 127557308317776) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 11074183301) (lf 3309861) (lf 11074183301) (lf 11074183301)) (node (lf 11745419399) (lf 783713199668314128) (lf 11745419399) (lf 11745419399)) (node (lf 869299194305118384) (lf 123157516910646) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852564517) (lf 8560262102494514708488) (lf 7852564517) (lf 7852564517))) (node (node (lf 10671480971) (lf 3285391) (lf 10671480971) (lf 10671480971)) (node (lf 8707655931444491223180) (lf 7379400274593406222360) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130856783577230) (lf 1130531058946473992) (lf 130856783577230) (lf 130856783577230)) (node (lf 13503584176538450182190) (lf 96766955749396) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1237015) (lf 783715955829489692) (lf 1237015) (lf 1237015)) (node (lf 29140480991253) (lf 7527136358968959959068) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553951382) (lf 1130537657895387172) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577896691) (lf 130853024677926) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269899) (lf 954870336271843392) (lf 1269899) (lf 1269899)) (node (lf 1515673) (lf 100067101294636) (lf 1515673) (lf 1515673)) (node (lf 14832738461) (lf 1130533263338471512) (lf 14832738461) (lf 14832738461)) (node (lf 2089087) (lf 135255768875116) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9740205138888510980100) (lf 3506479) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416589989) (lf 11543085072) (lf 12416589989) (lf 12416589989)) (node (lf 5973352521) (lf 131954281152576) (lf 5973352521) (lf 5973352521)) (node (lf 16040927463) (lf 96766418878476) (lf 16040927463) (lf 16040927463))) (node (node (lf 1140957193) (lf 3408255) (lf 1140957193) (lf 1140957193)) (node (lf 131403519221927) (lf 7084360455804573614104) (lf 131403519221927) (lf 131403519221927)) (node (lf 15101206733) (lf 10403020812) (lf 15101206733) (lf 15101206733)) (node (lf 1974385) (lf 7969930269934786052116) (lf 1974385) (lf 1974385))) (node (node (lf 118208171532435) (lf 864780749256523806) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424759956) (lf 8855401011470265925660) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384981) (lf 828759096714264624) (lf 14564384981) (lf 14564384981)) (node (lf 1103514964915290292) (lf 130853695766576) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 855771350710796430) (lf 13423370312) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 2056371) (lf 7822230230848925761582) (lf 2056371) (lf 2056371)) (node (lf 17114587295) (lf 7674485120582419595272) (lf 17114587295) (lf 17114587295)) (lf 70927023743073)))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 6510092317) (lf 1144046259834699888) (lf 6510092317) (lf 6510092317)) (node (lf 4362592303) (lf 7822239241346715402292) (lf 4362592303) (lf 4362592303)) (node (lf 942181) (lf 90169080578056) (lf 942181) (lf 942181))) (node (node (lf 24740957921293) (lf 3473729) (lf 24740957921293) (lf 24740957921293)) (node (lf 11611234443) (lf 12214255632) (lf 11611234443) (lf 11611234443)) (node (lf 1925323) (lf 139652339056726) (lf 1925323) (lf 1925323)) (node (lf 1974505) (lf 7674593210272011567118) (lf 1974505) (lf 1974505))) (node (node (lf 46731190542357) (lf 109964249595920) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695672337) (lf 139648178307096) (lf 62125695672337) (lf 62125695672337)) (node (lf 7852466261) (lf 1130494775867523092) (lf 7852466261) (lf 7852466261)) (node (lf 111225898279995991730552880) (lf 114359276273686) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 3825410069) (lf 11544059948) (lf 3825410069) (lf 3825410069)) (node (lf 9076653869361651826838) (lf 100066161770526) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778315) (lf 1130537659237564472) (lf 778315) (lf 778315)) (node (lf 16577896681) (lf 134152767569976) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 2483101701) (lf 3391773) (lf 2483101701) (lf 2483101701)) (node (lf 15369347237) (lf 783712100156669968) (lf 15369347237) (lf 15369347237)) (node (lf 17114325167) (lf 139650057355316) (lf 17114325167) (lf 17114325167)) (node (lf 1990851) (lf 9445561702846107680776) (lf 1990851) (lf 1990851))) (node (node (lf 918828891447050372) (lf 3490145) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 95119232770189) (lf 13690830864) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472097464460) (lf 747682759421771784) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057627309) (lf 140747018862606) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 99516071190661) (lf 864780748853870616) (lf 99516071190661) (lf 99516071190661)) (node (lf 1080969475564880044) (lf 7084333436405832597532) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12618104422856315822102) (lf 1130533258909286422) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 132507057660081) (lf 127554355527716) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 119309428007061) (lf 878307492667850806) (lf 119309428007061) (lf 119309428007061)) (node (lf 12416639129) (lf 123155906297886) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956932425629850) (lf 16846323828) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17248755897) (lf 140751448047696) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 2617319431) (lf 3227943) (lf 2617319431) (lf 2617319431)) (node (lf 127005875364007) (lf 918821190502694928) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620231119024) (lf 109964048269376) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638241445) (lf 9445705818034183798792) (lf 15638241445) (lf 15638241445))) (node (node (lf 11745222791) (lf 3482023) (lf 11745222791) (lf 11745222791)) (node (lf 1433647) (lf 7084261376612771282968) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 1098963530357309448) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192058031) (lf 9445525680646158417940) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 47832447000599) (lf 864780749122306076) (lf 47832447000599) (lf 47832447000599)) (node (lf 64324987297813) (lf 105563585773596) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106603545) (lf 1130504672680280102) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577880243) (lf 8707800042780114944038) (lf 16577880243) (lf 16577880243))) (node (node (lf 103914386137229) (lf 1080969474624847936) (lf 103914386137229) (lf 103914386137229)) (node (lf 94905178124558540946620442) (lf 105564659515436) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523604055) (lf 1130533264412213352) (lf 8523604055) (lf 8523604055)) (node (lf 115457138711704186634616894) (lf 135256305746036) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 10268778631) (lf 3391797) (lf 10268778631) (lf 10268778631)) (node (lf 15637880997) (lf 900815587817930768) (lf 15637880997) (lf 15637880997)) (node (lf 5973286921) (lf 116561655005256) (lf 5973286921) (lf 5973286921)) (node (lf 16040911015) (lf 8781442889593360089100) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288473609) (lf 3539327) (lf 3288473609) (lf 3288473609)) (node (lf 105015105872015) (lf 7379562404179991855128) (lf 105015105872015) (lf 105015105872015)) (node (lf 16175079633) (lf 1044920335097200652) (lf 16175079633) (lf 16175079633)) (node (lf 70926084202601) (lf 9445831925420820168724) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 6715326495144419672198) (lf 963877533244899358) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 9371954881531346681884) (lf 1499191) (lf 1499191)) (node (lf 123709622509721) (lf 1130517867491098672) (lf 123709622509721) (lf 123709622509721)) (node (lf 69826975031351) (lf 7969930285327948841008) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8191210140077751713934) (lf 1144026468625399884) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9224227824150015983770) (lf 7379562416274619760686) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8657838161) (lf 6493920521460625080328) (lf 8657838161) (lf 8657838161)) (lf 17249067249)))) (node (node (node (node (lf 1138823) (lf 3211529) (lf 1138823) (lf 1138823)) (node (lf 6510092305) (lf 711652306021711888) (lf 6510092305) (lf 6510092305)) (node (lf 8523341879) (lf 7822284277342989189172) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 7969741112153366380552) (lf 1892581) (lf 1892581))) (node (node (lf 80999653353768227677749252) (lf 3227973) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633859947400709554314) (lf 1008911876090232848) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436448781) (lf 138004682096667) (lf 5436448781) (lf 5436448781)) (node (lf 16040960235) (lf 8560081961807954444302) (lf 16040960235) (lf 16040960235))) (node (node (lf 83417800140907063963435012) (lf 123156241842192) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124835161333678096) (lf 7822131141761518780444) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 134704470319253) (lf 16845537300) (lf 134704470319253) (lf 134704470319253)) (node (lf 132507192107217) (lf 135249997512726) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3825410057) (lf 878307492130979886) (lf 3825410057) (lf 3825410057)) (node (lf 35737953558553) (lf 8265006123018195828766) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810635) (lf 1153022670079524920) (lf 1810635) (lf 1810635)) (node (lf 17249001657) (lf 8560226100085774745656) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 2483200005) (lf 3408159) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 900805692213133328) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362543153) (lf 7896071254737473241142) (lf 4362543153) (lf 4362543153)) (node (lf 7315726437) (lf 129751499767816) (lf 7315726437) (lf 7315726437))) (node (node (lf 1171471) (lf 3178857) (lf 1171471) (lf 1171471)) (node (lf 103915728511117) (lf 1080987063388209168) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040845521) (lf 828737101985177608) (lf 16040845521) (lf 16040845521)) (node (lf 8855504637150434525356) (lf 8781587005880947834894) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117108525670533) (lf 954870333587488792) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170899) (lf 7084360458003596869660) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 1130504672546062372) (lf 122610110881943) (lf 122610110881943)) (node (lf 9445818464107210014928) (lf 96768163708966) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 972878684850667668) (lf 1008906383028650038) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288703129) (lf 7084333445201925619756) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510321693) (lf 17181925504) (lf 6510321693) (lf 6510321693)) (node (lf 1108019664322756792) (lf 134154915053656) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 10134560903) (lf 3375405) (lf 10134560903) (lf 10134560903)) (node (lf 11208532105) (lf 10603446288) (lf 11208532105) (lf 11208532105)) (node (lf 5704884297) (lf 9371864829330008408128) (lf 5704884297) (lf 5704884297)) (node (lf 1099008067021611172) (lf 9445795890026731372552) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 1140973581) (lf 3252619) (lf 1140973581) (lf 1140973581)) (node (lf 61026049810471) (lf 7084324427007554584600) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843418129) (lf 1153059502443986952) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114718443) (lf 8707691946493453205524) (lf 17114718443) (lf 17114718443))) (node (node (lf 118207768879251) (lf 954870333855924252) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702859493557) (lf 109961632350236) (lf 134702859493557) (lf 134702859493557)) (node (lf 53332287332425) (lf 1130522264866586662) (lf 53332287332425) (lf 53332287332425)) (node (lf 1675403390463148084) (lf 8707691961886615994416) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 990895282651873428) (lf 1144021520621748288) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548443) (lf 8265060173910305767468) (lf 1548443) (lf 1548443)) (node (lf 1843423) (lf 1130538762775740532) (lf 1843423) (lf 1843423)) (node (lf 141304358887647) (lf 8707836094666878156880) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 110511187370117) (lf 3506487) (lf 110511187370117) (lf 110511187370117)) (node (lf 15637815433) (lf 11677319184) (lf 15637815433) (lf 15637815433)) (node (lf 57729796874249) (lf 116561923440716) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282160193960349040712) (lf 118756651761676) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 82209907429028706310520840) (lf 107212852920336) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 8781442908838841073806) (lf 105563317338136) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353737) (lf 698140415144149006) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084186217) (lf 7674593214670058078230) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7896026205551489900678) (lf 10940039198) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 65424633258023) (lf 8855211861385427648542) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709622493385) (lf 1062946276330831899) (lf 123709622493385) (lf 123709622493385)) (node (lf 16577880279) (lf 9445669811227397324848) (lf 16577880279) (lf 16577880279))) (node (node (lf 6509813789) (lf 14228414548) (lf 6509813789) (lf 6509813789)) (node (lf 4362575901) (lf 105564793733166) (lf 4362575901) (lf 4362575901)) (node (lf 141302345490641) (lf 7969660047360073564168) (lf 141302345490641) (lf 141302345490641)) (lf 141304358772929)))) (node (node (node (node (lf 1204363) (lf 3244301) (lf 1204363) (lf 1204363)) (node (lf 1368227) (lf 864774695634010128) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 9371810779537410097204) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 8707655911099364409352) (lf 1876131) (lf 1876131))) (node (node (lf 112710479093899) (lf 3490125) (lf 112710479093899) (lf 112710479093899)) (node (lf 59926672416805) (lf 918844280247222288) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724082829) (lf 698136016694919176) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 9445525677347623534606) (lf 1941613) (lf 1941613))) (node (node (lf 86321931657363) (lf 1335312) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030849709) (lf 9371657643955939688476) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098997070630109332) (lf 1130493676490096662) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 132507192074417) (lf 9445669796933746163734) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 84122774184073) (lf 1080971124630487086) (lf 84122774184073) (lf 84122774184073)) (node (lf 1405158271937314840) (lf 109961766567966) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1827019) (lf 16846094424) (lf 1827019) (lf 1827019)) (node (lf 17248985321) (lf 8781623057767711047736) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 10000343173) (lf 3178789) (lf 10000343173) (lf 10000343173)) (node (lf 10847144912193109418018) (lf 1080949679992307728) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 96718788228421268288241712) (lf 112162400469046) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852630117) (lf 140746616209416) (lf 7852630117) (lf 7852630117))) (node (node (lf 81604190059559036492267526) (lf 3309929) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130304812884133) (lf 5829873772398985314328) (lf 130304812884133) (lf 130304812884133)) (node (lf 130856783577290) (lf 16845438984) (lf 130856783577290) (lf 130856783577290)) (node (lf 1957999) (lf 6789077440436839301140) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957885309074) (lf 13087473688) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16308920467) (lf 7822239228152575868956) (lf 16308920467) (lf 16308920467)) (node (lf 999917878962176150) (lf 1044925283906158628) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 9445818464106941382832) (lf 9445525690541763067942) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 253979) (lf 13087719478) (lf 253979) (lf 253979)) (node (lf 12416622745) (lf 7084360466799689891884) (lf 12416622745) (lf 12416622745)) (node (lf 15101305037) (lf 1130534362313244752) (lf 15101305037) (lf 15101305037)) (node (lf 1040507) (lf 134155988795496) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11208417415) (lf 3359023) (lf 11208417415) (lf 11208417415)) (node (lf 15637815463) (lf 864785690750451728) (lf 15637815463) (lf 15637815463)) (node (lf 1459221259950292996) (lf 117660629778496) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 7047274535) (lf 7674512144379207122956) (lf 7047274535) (lf 7047274535))) (node (node (lf 44531361898505) (lf 3219847) (lf 44531361898505) (lf 44531361898505)) (node (lf 91277957880799342247591950) (lf 7084333434206809341976) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 62128917192721) (lf 747682759690207244) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203773452463) (lf 127553281785876) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 100615582834823) (lf 10940022812) (lf 100615582834823) (lf 100615582834823)) (node (lf 134702859460757) (lf 7896161312436369653788) (lf 134702859460757) (lf 134702859460757)) (node (lf 12691792317210438565912) (lf 1130534359494672422) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16443662517) (lf 114361021104176) (lf 16443662517) (lf 16443662517))) (node (node (lf 2080563215) (lf 963880284506996808) (lf 2080563215) (lf 2080563215)) (node (lf 1564827) (lf 8855446056262632734764) (lf 1564827) (lf 1564827)) (node (lf 17114587351) (lf 7674476113383164837896) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099733975230) (lf 9445795929609149972560) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1006739467) (lf 3359035) (lf 1006739467) (lf 1006739467)) (node (lf 1044931881714614408) (lf 918833285130780688) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 127557846040777) (lf 131955086458956) (lf 127557846040777) (lf 127557846040777)) (node (lf 1621357445551800392) (lf 8560226075896518934540) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 12013723795) (lf 107213926793232) (lf 12013723795) (lf 12013723795)) (node (lf 35737416622125) (lf 109961363914776) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430150867) (lf 828740400520060942) (lf 14430150867) (lf 14430150867)) (node (lf 62129722499121) (lf 9076590800270807924758) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 31337759301653) (lf 878297596391964716) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107859607) (lf 95668115193886) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564368537) (lf 1130537658700693552) (lf 14564368537) (lf 14564368537)) (node (lf 17114783927) (lf 9445795912016963928112) (lf 17114783927) (lf 17114783927))) (node (node (lf 4362330129) (lf 14362632278) (lf 4362330129) (lf 4362330129)) (node (lf 12953559221) (lf 116559910174766) (lf 12953559221) (lf 12953559221)) (node (lf 141302345441489) (lf 82472499068936) (lf 141302345441489) (lf 141302345441489)) (lf 141303419248833))))) (node (node (node (node (node (lf 155659) (lf 3293443) (lf 155659) (lf 155659)) (node (lf 6509797401) (lf 15033983072) (lf 6509797401) (lf 6509797401)) (node (lf 12684992669) (lf 139649654702126) (lf 12684992669) (lf 12684992669)) (node (lf 1153045214564909264) (lf 8781325793804024987656) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 13624270987) (lf 3350935) (lf 13624270987) (lf 13624270987)) (node (lf 3154485291) (lf 918834384642424848) (lf 3154485291) (lf 3154485291)) (node (lf 1044953874766045320) (lf 139652204838996) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 15638241481) (lf 6493929531958414721038) (lf 15638241481) (lf 15638241481))) (node (node (lf 29139004465171) (lf 105564055535632) (lf 29139004465171) (lf 29139004465171)) (node (lf 62125695688721) (lf 123155503644696) (lf 62125695688721) (lf 62125695688721)) (node (lf 16309182611) (lf 1130534357884059662) (lf 16309182611) (lf 16309182611)) (node (lf 111225898279995991999184944) (lf 8707691947592964833302) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 48929945346057) (lf 1008913530458210348) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651925158) (lf 7084369466302363254814) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778333) (lf 936849882931986459) (lf 778333) (lf 778333)) (node (lf 140204310421687) (lf 118759604551736) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 7158066364012550996100) (lf 3457297) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348927598900822020) (lf 1143997876691730448) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819292319) (lf 117659824472116) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 7969822176946659196936) (lf 1990891) (lf 1990891))) (node (node (lf 112711552966797) (lf 3277145) (lf 112711552966797) (lf 112711552966797)) (node (lf 90673421238059478307651596) (lf 1144024264971190288) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 990906280989769868) (lf 1130485978969063432) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 130307900154029) (lf 118756785979406) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 86321931657349) (lf 878288798956634136) (lf 86321931657349) (lf 86321931657349)) (node (lf 16174686381) (lf 8855211860285916020764) (lf 16174686381) (lf 16174686381)) (node (lf 12618104422856315822162) (lf 10403102742) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 132507057856721) (lf 101166076067876) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 119309428007063) (lf 1008905283517022260) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953526455) (lf 8855401012569777553438) (lf 12953526455) (lf 12953526455)) (node (lf 1728667) (lf 15973179502) (lf 1728667) (lf 1728667)) (node (lf 16443449529) (lf 129756331606096) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 1105927) (lf 3326245) (lf 1105927) (lf 1105927)) (node (lf 15503581351) (lf 819741997224149008) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545776) (lf 131953610063926) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 827429) (lf 8707836055084459556872) (lf 827429) (lf 827429))) (node (node (lf 11745222795) (lf 3375473) (lf 11745222795) (lf 11745222795)) (node (lf 8707709976289488486540) (lf 8264843990133075312664) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130856783528078) (lf 1130533257969762312) (lf 130856783528078) (lf 130856783528078)) (node (lf 16175194347) (lf 7969786154746709934100) (lf 16175194347) (lf 16175194347))) (node (node (lf 47830433718291) (lf 878297595318222876) (lf 47830433718291) (lf 47830433718291)) (node (lf 31339638464533) (lf 7822284264148849655836) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 1130538757407031332) (lf 1777753) (lf 1777753)) (node (lf 16443662547) (lf 135251071254566) (lf 16443662547) (lf 16443662547))) (node (node (lf 1286173) (lf 963877535526600768) (lf 1286173) (lf 1286173)) (node (lf 516157) (lf 7527136367765052981292) (lf 516157) (lf 516157)) (node (lf 6510338135) (lf 1130534362850115672) (lf 6510338135) (lf 6510338135)) (node (lf 70927023792239) (lf 140753327095916) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 9740205143286557491204) (lf 3178801) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879620745) (lf 810743593928343568) (lf 11879620745) (lf 11879620745)) (node (lf 7047094345) (lf 139650862661696) (lf 7047094345) (lf 7047094345)) (node (lf 16577798375) (lf 7674638245168773726220) (lf 16577798375) (lf 16577798375))) (node (node (lf 26939175837705) (lf 3441023) (lf 26939175837705) (lf 26939175837705)) (node (lf 131403519221903) (lf 7379508360984463310872) (lf 131403519221903) (lf 131403519221903)) (node (lf 16174948557) (lf 16845471756) (lf 16174948557) (lf 16174948557)) (node (lf 62129856946281) (lf 8707800032884510294036) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100615985488007) (lf 878307491057238046) (lf 100615985488007) (lf 100615985488007)) (node (lf 9002839869819446395028) (lf 117658213859356) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441764505) (lf 1130504673351368752) (lf 119311441764505) (lf 119311441764505)) (node (lf 2023543) (lf 134152230699056) (lf 2023543) (lf 2023543))) (node (node (lf 999886538786652302) (lf 954875284275494988) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1400987) (lf 98967723868206) (lf 1400987) (lf 1400987)) (node (lf 1843297) (lf 7969633025762309292040) (lf 1843297) (lf 1843297)) (lf 70927023743041)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 4362280977) (lf 17046986878) (lf 4362280977) (lf 4362280977)) (node (lf 8523358271) (lf 100067638165556) (lf 8523358271) (lf 8523358271)) (node (lf 942183) (lf 7969732104954111623176) (lf 942183) (lf 942183))) (node (node (lf 42333143965709) (lf 3522881) (lf 42333143965709) (lf 42333143965709)) (node (lf 15772000427) (lf 900825483422728208) (lf 15772000427) (lf 15772000427)) (node (lf 1663115) (lf 131956428636256) (lf 1663115) (lf 1663115)) (node (lf 1908937) (lf 6789194530728616263694) (lf 1908937) (lf 1908937))) (node (node (lf 46732801155093) (lf 112163272884240) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446929) (lf 6420178592157042720796) (lf 62126769446929) (lf 62126769446929)) (node (lf 5973385237) (lf 1130500273425743892) (lf 5973385237) (lf 5973385237)) (node (lf 111225898279994892218925104) (lf 118757322850326) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 5972893717) (lf 13087637548) (lf 5972893717) (lf 5972893717)) (node (lf 1515577) (lf 7527136360068471586846) (lf 1515577) (lf 1515577)) (node (lf 778267) (lf 1107986671322202139) (lf 778267) (lf 778267)) (node (lf 16577896633) (lf 135252279214136) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 73733) (lf 3473693) (lf 73733) (lf 73733)) (node (lf 12148056197) (lf 810733698323546128) (lf 12148056197) (lf 12148056197)) (node (lf 17114325151) (lf 7379562420672666271798) (lf 17114325151) (lf 17114325151)) (node (lf 1990819) (lf 114358336749576) (lf 1990819) (lf 1990819))) (node (node (lf 918828892453707914) (lf 3514795) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 103915728511141) (lf 1080980466318344208) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062970472298815628) (lf 1130494775062216712) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 130307497500845) (lf 7969930266636251168782) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117108257235077) (lf 878307490654584856) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466419) (lf 8264925057125391384604) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 1130537656955863062) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303419314385) (lf 135250937036836) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 119309428007049) (lf 900819991971561526) (lf 119309428007049) (lf 119309428007049)) (node (lf 1515703) (lf 9371954882630858309662) (lf 1515703) (lf 1515703)) (node (lf 1810525) (lf 16510050422) (lf 1810525) (lf 1810525)) (node (lf 15638143161) (lf 127557845188696) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 2617368583) (lf 3260711) (lf 2617368583) (lf 2617368583)) (node (lf 8486322024707295297670) (lf 954849988058529808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1153027620096901296) (lf 7822338327135587500096) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16443613413) (lf 8707908112678497615880) (lf 16443613413) (lf 16443613413))) (node (node (lf 11745353871) (lf 3277173) (lf 11745353871) (lf 11745353871)) (node (lf 26941189316623) (lf 8264852997332330070040) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388905489) (lf 1130537656016338952) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114734831) (lf 101165002326036) (lf 17114734831) (lf 17114734831))) (node (node (lf 47832447049751) (lf 878307490923020316) (lf 47832447049751) (lf 47832447049751)) (node (lf 93091568025198314593337364) (lf 9371810766343270563868) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348809) (lf 11141341222) (lf 53332287348809) (lf 53332287348809)) (node (lf 16309182643) (lf 9445669805729839185958) (lf 16309182643) (lf 16309182643))) (node (node (lf 121506572181645) (lf 1080971125838446656) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564861) (lf 7527172396562072010796) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 1071984265065775208) (lf 6376054815) (lf 6376054815)) (node (lf 115457138711704186097745982) (lf 140753863966836) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 110511187370119) (lf 3359031) (lf 110511187370119) (lf 110511187370119)) (node (lf 15637717129) (lf 954858784151683088) (lf 15637717129) (lf 15637717129)) (node (lf 7047028745) (lf 123158724870216) (lf 7047028745) (lf 7047028745)) (node (lf 16577781927) (lf 9445525676248111906828) (lf 16577781927) (lf 16577781927))) (node (node (lf 5435957257) (lf 107214463729699) (lf 5435957257) (lf 5435957257)) (node (lf 131403384938639) (lf 7822284261949826400280) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085556937) (lf 1130533258238197772) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856913489) (lf 90170020102166) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7895918115861830975622) (lf 1008895937332641822) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772698647) (lf 131951865233436) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384969) (lf 1130522265537675312) (lf 14564384969) (lf 14564384969)) (node (lf 13798732086116386390070) (lf 8560226095687728234544) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 2080612377) (lf 963886881576763476) (lf 2080612377) (lf 2080612377)) (node (lf 1548349) (lf 7822284274044454305838) (lf 1548349) (lf 1548349)) (node (lf 106390194929471084095537232) (lf 6789068426640514777096) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 17249067233)))) (node (node (node (node (lf 1204359) (lf 3293449) (lf 1204359) (lf 1204359)) (node (lf 303139) (lf 774702701744422928) (lf 303139) (lf 303139)) (node (lf 4228243487) (lf 7896071253637961613364) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 96766150443016) (lf 1925349) (lf 1925349))) (node (node (lf 81000834017446539126980612) (lf 3293509) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 1080969471201902608) (lf 1417261) (lf 1417261)) (node (lf 7315496973) (lf 138005219033115) (lf 7315496973) (lf 7315496973)) (node (lf 15906726091) (lf 8707655914397899292686) (lf 15906726091) (lf 15906726091))) (node (node (lf 83418980840616371656237074) (lf 123158389325840) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11216124835161333661712) (lf 8264852999531353325596) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 121510599237781) (lf 1130522263658627092) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507192107185) (lf 140747555733526) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5972893705) (lf 918829992434565166) (lf 5972893705) (lf 5972893705)) (node (lf 1405158271937331252) (lf 8855301933377975222302) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 2056413) (lf 13959913552) (lf 2056413) (lf 2056413)) (node (lf 16577798361) (lf 8707800052675719594040) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 172037) (lf 3440927) (lf 172037) (lf 172037)) (node (lf 125906229502117) (lf 918820090991050768) (lf 125906229502117) (lf 125906229502117)) (node (lf 70922862534705) (lf 105565330604086) (lf 70922862534705) (lf 70922862534705)) (node (lf 7852597349) (lf 130851011411976) (lf 7852597349) (lf 7852597349))) (node (node (lf 17043571204103) (lf 3211625) (lf 17043571204103) (lf 17043571204103)) (node (lf 130304812916909) (lf 15033171984) (lf 130304812916909) (lf 130304812916909)) (node (lf 14966988943) (lf 828747552714588168) (lf 14966988943) (lf 14966988943)) (node (lf 1080994218401956012) (lf 9076734911060837531662) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 117110136348821) (lf 1008895936929988632) (lf 117110136348821) (lf 117110136348821)) (node (lf 16308936883) (lf 7379508363183486566428) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415255) (lf 11007123492) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445818464107210014896) (lf 7674638259462424887334) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 972878684850667656) (lf 1080963977066709046) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953526453) (lf 8264925065921484406828) (lf 12953526453) (lf 12953526453)) (node (lf 6241820749) (lf 1130522267685158992) (lf 6241820749) (lf 6241820749)) (node (lf 1153056760108089528) (lf 135254426697816) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 11208302727) (lf 3391789) (lf 11208302727) (lf 11208302727)) (node (lf 15637733541) (lf 1144001175226662928) (lf 15637733541) (lf 15637733541)) (node (lf 5167980549) (lf 8265096213702441074752) (lf 5167980549) (lf 5167980549)) (node (lf 1892455) (lf 9445804897225986129928) (lf 1892455) (lf 1892455))) (node (node (lf 26939175854093) (lf 3277175) (lf 26939175854093) (lf 26939175854093)) (node (lf 61026049777679) (lf 8264916047727113371672) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192777) (lf 1130484879725854732) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773485231) (lf 9445561709443177447444) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 87421443301511) (lf 1008895937198424092) (lf 87421443301511) (lf 87421443301511)) (node (lf 101716973625493) (lf 8265060165114212745244) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287332377) (lf 1044926383417786406) (lf 53332287332377) (lf 53332287332377)) (node (lf 13724904574675183108148) (lf 9002839867066505691184) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 990895282651873420) (lf 918844286085726280) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056381) (lf 112161729380396) (lf 2056381) (lf 2056381)) (node (lf 17114603743) (lf 6493884492663606050824) (lf 17114603743) (lf 17114603743)) (node (lf 140204310388927) (lf 9445705857616602398800) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13490135177) (lf 3178809) (lf 13490135177) (lf 13490135177)) (node (lf 15637880969) (lf 819754091852234768) (lf 15637880969) (lf 15637880969)) (node (lf 57730333745161) (lf 117661435084876) (lf 57730333745161) (lf 57730333745161)) (node (lf 1621357445551800420) (lf 127552744914956) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 10134659219) (lf 89620801110032) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715618958) (lf 7822320290746845429784) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1080987069898653896) (lf 747682759824424974) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129722695761) (lf 6789194535126662774806) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7896026205551422750854) (lf 13087522846) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 65424633159703) (lf 94568603549726) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272277) (lf 1062946277337956400) (lf 15101272277) (lf 15101272277)) (node (lf 16577880247) (lf 8707836077074692112432) (lf 16577880247) (lf 16577880247))) (node (node (lf 2080579601) (lf 14228676692) (lf 2080579601) (lf 2080579601)) (node (lf 4094074925) (lf 109962840309806) (lf 4094074925) (lf 4094074925)) (node (lf 123709890961617) (lf 8707529810309797806088) (lf 123709890961617) (lf 123709890961617)) (lf 17248952545)))) (node (node (node (node (lf 1335435) (lf 3293453) (lf 1335435) (lf 1335435)) (node (lf 1400995) (lf 900803493189845008) (lf 1400995) (lf 1400995)) (node (lf 12953575599) (lf 7527172400960118521908) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 8781442887394336833544) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835723) (lf 3244369) (lf 112711552835723) (lf 112711552835723)) (node (lf 59926672416781) (lf 963880277192015888) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306960662733) (lf 1130481580922486792) (lf 130306960662733) (lf 130306960662733)) (node (lf 62129722466349) (lf 7674674275065304383502) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 99516071190675) (lf 1597456) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953460911) (lf 6641602571436743295004) (lf 12953460911) (lf 12953460911)) (node (lf 1098999269653364884) (lf 747682760361295894) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141303419363537) (lf 6789194542823244169252) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 101715094462613) (lf 11678277678) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719541) (lf 8265060166213724373022) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056415) (lf 15570526312) (lf 2056415) (lf 2056415)) (node (lf 17248985305) (lf 9003074058645175894072) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 11074084997) (lf 3195173) (lf 11074084997) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 10469212176) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 141300197744825) (lf 116560447045686) (lf 141300197744825) (lf 141300197744825)) (node (lf 893029) (lf 8560226073697495678984) (lf 893029) (lf 893029))) (node (node (lf 9961376916589078724614) (lf 3342697) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 130303739076749) (lf 6346382606463792283672) (lf 130303739076749) (lf 130303739076749)) (node (lf 122059750981774) (lf 1130517864806744072) (lf 122059750981774) (lf 122059750981774)) (node (lf 69826572574767) (lf 82473304375316) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7822230218758660702340) (lf 1144021517937393688) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8929043885775664726162) (lf 100066027552796) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002144061571222) (lf 1130531060825522212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445818463007429755056) (lf 114360350015526) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1286299) (lf 900825489529700416) (lf 1286299) (lf 1286299)) (node (lf 12953526425) (lf 7527082324569524437036) (lf 12953526425) (lf 12953526425)) (node (lf 15101304989) (lf 1130537660848177232) (lf 15101304989) (lf 15101304989)) (node (lf 2089211) (lf 135255500439656) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1122313) (lf 3408175) (lf 1122313) (lf 1122313)) (node (lf 12416508041) (lf 900814488306286608) (lf 12416508041) (lf 12416508041)) (node (lf 1459221260487163908) (lf 9371909865326282195008) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 7986864231) (lf 7969660049559096819724) (lf 7986864231) (lf 7986864231))) (node (node (lf 3288473615) (lf 3416479) (lf 3288473615) (lf 3288473615)) (node (lf 91277957943850287122169870) (lf 8855220865286147522584) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396716473473078755400) (lf 1130494775330652172) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16040911023) (lf 134150351650836) (lf 16040911023) (lf 16040911023))) (node (node (lf 118207768879239) (lf 13087506460) (lf 118207768879239) (lf 118207768879239)) (node (lf 134702322458773) (lf 8855392004271011168284) (lf 134702322458773) (lf 134702322458773)) (node (lf 12691792317210438467608) (lf 1130537658029604902) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16443547861) (lf 118759067680816) (lf 16443547861) (lf 16443547861))) (node (node (lf 6375596055) (lf 1008916278633300040) (lf 6375596055) (lf 6375596055)) (node (lf 2056383) (lf 123156845821996) (lf 2056383) (lf 2056383)) (node (lf 14967038111) (lf 7969624018563054534664) (lf 14967038111) (lf 14967038111)) (node (lf 9445881521099197104318) (lf 9445840965605423759440) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 9597722763) (lf 3391803) (lf 9597722763) (lf 9597722763)) (node (lf 1044936279761125512) (lf 954862082686615568) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 118761216090248) (lf 139651667968076) (lf 118761216090248) (lf 118761216090248)) (node (lf 1621357445551784008) (lf 8707800028486463782924) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 14161207443) (lf 107214061027344) (lf 14161207443) (lf 14161207443)) (node (lf 26941189365777) (lf 112160387203096) (lf 26941189365777) (lf 26941189365777)) (node (lf 16309199059) (lf 10403037198) (lf 16309199059) (lf 16309199059)) (node (lf 70926084153393) (lf 9445525681745670045718) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1677910025) (lf 864785697394393132) (lf 1677910025) (lf 1677910025)) (node (lf 135802102669463) (lf 6715425577628246376478) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272265) (lf 1130538758212337712) (lf 15101272265) (lf 15101272265)) (node (lf 16577781975) (lf 9445804919216218685488) (lf 16577781975) (lf 16577781975))) (node (node (lf 6509813777) (lf 14362894422) (lf 6509813777) (lf 6509813777)) (node (lf 12953559213) (lf 117659421818926) (lf 12953559213) (lf 12953559213)) (node (lf 9445746397716005191888) (lf 7674521149379438624776) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 1157564758318907584))))))
set_option maxRecDepth 524288 in
private def p29975 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b8a29ac5350a6714cc2d6512385a208fa2a1c6430a1a117a2a0c5410b36150a890c4fd0a7d447e287845e86d70ddc1b548bf910e22fc33b48178c7219ea1c6c8a9102d0e2e1c583d90719447601d90e0a11f085c847436b84320daa88dc173001e01e205ec219059e08fc05e8823909a23544115119801e002c0b65117801605ba1b5c65d00a209021b3c36b07a20d9a88ac5db0a75444e2dd91118ba61802887c15b0bbe14fa886c4ed2217175430251098bc21b3c3ec5043885a410a883cc1b02eb0fc41f98bc282e305d400b8170a20b122425f510381ee04e235dc57f21d513d627a857f0fee181a35bc01d013a401a30bc6bb0c2e1ada42cc8cd10b1440626284bd010e034287fcb0704062daa87ec28705bd43ee1c1837f04f543e634a86e2a1ef43dc564820b160d43de101821116d543d603f80a883d70f541e785d903d525960628026924b259449681fd124925960fb820f12c943ce2128384a1e318bc01350ef81ee05ba876c6150c2e1b8a875c7fb0c0d435e0fb821117593fee16f87bd1ff5419e833839c90af435c42b4225842e00c41508224a1d303dc09f50e781f63f92872c07f01a1438e2ed85aca1c301fc05650d791be2392809c1c1202616b2582c12521ad2b468708b0503fe2b42870c1f704222eaa127c21d0cde093a86ec59121b9437e2ea860121bb165425e50db8782113286cd0d9041e2c1a86cd0d315e141fe10a821115e92b1e108892c926f083c49b4891a0fe2b1a304c3250895181e30485910c0d221647683cd1122221246cc37911ce21ce46c8872958f436456381f1159d43660fb8203162d435e2e18fe4959b435c86c821503fe2b3286cd0d7159e07f457850d783ee08441078b94a1ab1fdc3f786e3208b10ac82250d38422083c63141d7837e075a868c3c10889113e22782150422082c56150cf8bb2180255ed0cf041e07f41048abca19f433c56181f11599433e0fb82031621433603f80aaa19707140df80aaa193087c1468026a18f0dc412050c5883e1112861c0190c65430642188cf918a233a85fc21d0cda18ca85ecfff102542ee07f85330a1142e62ea84bea16f014c84450b580ca20fe41f90b391ba2052435c8d510d542c633c90af847e42b67ff88b4a157236c43350a985160bc2853cd8d068e346a5d1cb5f174607c45574b698dc2034425f4ab596d22ad40f88baaa14b0f3444488e310f9428e206843ca14316642d584a6a13f085c112509d8412080c579509b80aa01e284cc0e501de03b47334ebd831605fc0ca8ebca12f28540f98a1c9a13014c25f4ca59a1232940bd8ca09a13062c0bf8d088e8f1f043a350958c72119c22e50938912129a848c5d50c011d1e3a385aca11f0d1c31d8035044d423631c846b0cf5422e1cc884911b621da844c28b010a0342843c0f7027502ce2f2842f0fbd02be057800d0165400e213900283d307040f450838bae420a842c5b10aaa17ba841c7bf0fea108c3ef508184162b2283fc211041607fc55e507d98c6323c3f38c90889f113c563820915e1113e101820f1691050e24687c30bc21b543ef83db0d3504f609e800f0285113622783cf0899200e282853c900300244018800a0f7020c24e80aca0f33fcc45550218636408283bc42d0fc141d637886590cf941ce31d822485d3021417480d0a0bf000482f507186760fb2837c333070d41b64238878a0d70a5c196505d837e4172834c0f702e51f863df87e0a0cf22ec43dc8c510f523462e085ac9187236c461480990122342682cd071a0a16b2832c847116d418e4548896a0c32294423c8dd107d0d7e07b804506be04fa405c80b108d02260e28088a0bf18e433d902b08bd229e46288a6a0bb16b41eb81d8a0b716f424484e5094d41661158026a0af1efc127866d0cde1f8282ac21d049d414e07e816ca0a303dc0b64fe78b7e3f9a827c40703a9413609a8125004d412e090812f004d07562e181d4a093170428d5047877e0ffc1928444a08b178c0e080cf03d540ce0df9032a0871efc2f086e10fbd41061ff8448a07f1fbc3f88c62903b235440e503d8b0a3f8a818c1bf206120a6462882891832354460503b8b7e2d6a81cc8dd112540de46088d51129228e46f8856914322bc451480d901a228281ac8a3115e21d2819c5c5206310040eb502f863e111a816c897115221127f4c5c51fd11f6e3df87daa057224c46e88b6a0531a543595027863e407a812c8cb0e15408e14582f291c31c34465c8e111c6231a407c80f119540861ff8444a03f0efc2224fed876a3fb217cc3e105f1407605181d6a037087c11083eca01b0a2c1634bd1a01a2a8c1848bd0a0330f4c179500588164012416c8df1059405e201828b063208a480a84a30585405611484030581404e07f81e890db237c436501188a2114c2d6500f89f614a2806c30b061e297a805c40502523f92804d009040a083c51a5009943e0824562500783ae074c202813ea00b0cc41bc5003838205640f45001907a3ffe46d8848911f23b421e88119022223a7fdcffb0f9d3ff6036815d036d3fee4748863919a218a42ec8e310b93fe607b80269fef07040f5483391c620ca7fac8eb107722bc41d4ff391c623827f8c3d1070d3fbe1d98fed87fa11127f5c40305853fa60df80a71fcf101c0eb41d5837e04ac0ea4fe5837e07527f1c0770371) (ReplayFast.packedGroup 6 0x15dc91cc5bb0c0548de2b18602a46b22844755233851e1ac2918c6270d6148be12182f0a45b16fc818522b8b7e075a914c41d07521122913c64723e543be0ce90eea3f748041a491faa44b06448f8883f00d1488e01c9201205a150a910c041028206fc0e785ac9ff301647fc521f81f20cfa90ec05b23b1486e01680e7216a47b290cc5df03d1485e0728068a42b1974026919522ca0cc4909c411079b0b7c43183cca423175c3ee50b3805e066c8598542a35f14448d7520f871a22f4906c65d0cf5215643e8855054d482e2ef8ff68e931d2419f512d808244b28f6c63b23e51a66032838d23d90a5634c8294a41316b407d8508a40f18ec32c86f10cea47ca069c02b0092034a902c5c50949448e3309122a4030d2490052038c8e1172900c645044d47fe1998388a3fb089c8fdd06d073147e607b81e8a3ef03bc03251f5834a426a8e2d1c508b9208e0278822a32f014c8cb51f380620a6c84f51f1806e0d1c11351ef80a20dbc8b2482380fa035c4114675908e19d28f6c8bd0cf9438e27e90e2a3d7166c30050ab868e423c836839c953f013c167865d2155292e54f8a1f0296292a8f4c3ff088a479e1ed82c6a3cb178c0f451e3825210148f0c5c51fc9477e01c863b0cf222dc81c884708ba427c2488297223912be4388378895312a42ca84aea3bb424c24491db8b2212f28ecc2ef23af19b482a51998486033c0b84517a3324632289c5170a2547561d48444a3a7107422351d186660d828e7d02b0cf9473608180268ceb22dc33a51cb8b4216ac25f51c98c9245628e3c61f0d613bbe33f8eeea38b40ac33a51c38846112a8e0c421089546fe28c813ea00b108480251bd8b8a46aa8ddc493212945368bc914ca18f014486345618ac2227a8dcc5bb0a3546de2f28ff6a36b18d437b8678a36716f425251b18c6e19ea8c6c033231946be321845ea35b16743024823859e208a8d5c4011fc946a621081e4a34f2a140a78a9ea34b0cd408151a38b3a180233fc5251e5d19f633f860b0cf946862ec81e68917122c044519f9a6e34e42d6519d8bc6079a778c36f06e23bc28cdc055200d46668159192a32f069403c5161809e45828cac65d047d464e31c8678a32317a4550518f9fe2111a8c6c4952129462e3dc87450f6d462607b9006a30f1a243cb87a30ea218ca8c2c59b0b4612fa8c1c7fb089946063fe844ca2af17647fb51538fde181a88fc5bf03a5208e0608823047d446e2328f2aa1631fe422650738bda41f282bc5d5220940762f1842f1fed401e0b78173084e40162f18ff691c71e742264883a122175444140bd809e02f246fc059223523760df900691af197485848d58c6a455a466c04d11b5231610e9056916701348a948af842e41ca456c5c52039089e10b8226839706ec0e548a9872240120f0c1bd03c108fe10c823e847b086411e47cb8f7a1f2a3e8c7bd0fa11f363de87cc8f931ef43e447cf8f7a1f3a44fc46b223d227645788ac910f22bc44e4819910e2062403c8a9100d207e454881e904f2334413480591be201244dc8df113521be471886e9103231446b487f91aa227a40dc8dd1035184e4598612879b22041e6480590fe0f32004c8050011201e4038008a287189c3595113837e450a867c5bf219d19062b19112844b190411250bb88a642ea884c7bf2211408620f902085d3016c1744fe7837e3f9a81dc5bd2075040e0e181028ea31f043a84295843e0a523ecc7bf0fb11f763df87dc8fbf1efc3ef41d1837e07420e9c1bf03a507660df81d88473086c11c469b8f861a6a19fc221067d1426229850883cf07040f341ed838207b20f2c1c103c902ce3df80b2a2ff13f429d517182a2009a120c65d043245c412042cb86a60fb2162c2c507a60b2a8bec5950985447e01b911ea2f7007405451798b22220e2ca84be906320c41e688af110545de1dd813ea2eb164c29d517385f609ea857c21920ea0b4485744ab891212aa858c21905a21bc485850ada15a19e283bc5dd20ed419e8338676a2e342b433d516f8bc645b624484bc8d6f171435b511f8c72447a8b5c21d04fd45a624686b0a2cf03ec2d648178cba205a8b2c2190481431e10c865d218d034e0698064a2c7031c01351238432448a8b0c65d2251457e04185aca2bb1a5c2d6515b81da01928acc6950d61455e37c8678a16742cc0334063a17a018a429c8530c26221c45945138a2616b28aac8d7118a213c452515383220d2c46d44c5891216b2260c4c10b3a1312845c6430a221d5a46dc37121162292410c8db104142ae10c90aaa2a3175c302487d91c621f41e6514f8d1218ca08cc50f006e0462894c219225145362ea85fea29706ac8a4c03d00f1148634780788a3b14742c98520a28f1e4422651458f0615028a1c5c303a545062d1859d0a7542ae11f8315109342ac424513f87a60bc2863c36f0481229610c90c6912700bc03345619126143c46e88a50ac144f634986a0a277188c3128026a2730104055513791ba224c2a1513582c206da458c7730c65225e46e88b10c252026404889691a7236c469513384320134863c663218d01ae34a86b480d301a4000806aa26300bc22f5069833e41a2897c29307d942ce8598892a25b07340a0512b805e150a894c2cf047d449e0209086917f10bc2f281e8856b22fc42942ab856a0aac1f651258c4e)) (q (ReplayFast.packedGroup 6 0x200416080e707ba095c531c2f3263520066b4880101da039c6b483e707ba298c5f282f2983f10d421d8d9497cb095c6728d3705362992531ca6307aa0f748684a738b5616842634a63979e1c9c6b4881b903623bc52e8301152d23be17e830514c5206e52c8a73061629aa400c0e7199232646b483e707ba200465682f30cc24c6c4118c9c900335a40738bcf0c921c9c64c86b3038a070c3158629004e206c6648261193235a412b8ca905361e74400481b9036098412b8cb7199a0f541f18ca906c60a6c992481b999a190c66483e707aa0f742cc83e30b4e32b417982d12636327402788ef008a09b4650851f06ca206c65b48ef995a32a48f990012245206e288834b17c9200665b83d507ba334c22386f32641039e5e786950e2a039c40086490d652066016802b19b1200604a8d9e81cf02540738d9e8213244c2a4891081cf35a404a8bcf0d2a0f541f382c101ce07140e1821b0456009c34789e481cf32ec10d83d507ba0f8c2d3846d1b3e366c332825704da1ea43cb91871a9e360c1c384471b6636bc1b884371359025604a846f197502566b48cbb183e339404a80e70056070c0e08da720ea18e445b88bd20720e3422f921700ca142c0bc804d00964ccc6a7931d1a4d025665d8d6923b2307c67280e7005607140e18bcf0ca2086c40c81bf0d2a18e425c8cff00fa012406988152072206c22f845d0a16124435a8297045608a404a80270282344c084811311de200260fcd691976307c67251d98ce6464e0e08481173920666b48cbb2326339440c8c1f8ce616ac2d085990b4e467c90d9207009a01240258da71a9e33fc69391d906fa0a0a40cc6730b56166425384811b2e086c0e181bf038a463424a889913b22d4440c8027045e485c0228c1f0216344a8c9ccbb179e1c546b485ab0b4216642d3919319ca467c9038da6a3272f3c38a8ce51b4e1b9432c802b0c72464c45b88bd20720e3422f92170a1605e4999818b1a254cd62d585a109794cce0e181bf008a04ea998c695217d4cbe6d78db30f1636aa996c21b043a09ea995c65b0cf543c60e181c50c5a43c2994c19b00cd44ee0e181c522754c9e38891588c27202c309531f8dce19da5e7d31f1ad12c9652f8b25011e2f3a98fd31f1b45025e03e80d7012d4c7e98f8ce4a64b0d245e1532388da366a990c43717954c7e14f83d507ce0b1c24b85ab0b3212b45eb4869908e21a298ec16d06fa344c0c88d829a0b0b4c06b831299ef33dc16982cf1ab533de2d585a10b32169c67b82d11a094c6e0e281c101a119d633a88aea63322bc42388b70ced25ee0e181c512fa25ec0134b11842a2c42351c6a30d5218ca98bc64f0a314c5610f821d05e14c4e2e1808700fe16b41eb81d6a62308341098a12a61f05940b48026a61b1144252530b884e177c0b581e898bf171c2e48c5ea613109c0ac81e4a60f177c0ad81e6a60b177c0ad81e8a607159c975530196224bfe51981f514912c4610581ff162101ae38a806aa5fb11a471145318a6216b297dc5d30ad6180297cc79f1ef94bde3be842925eb17843ee52f38c4e1d92978c65304710bde3bd85dd0fb90bd617b83db05e94bbe0959112a24b101489252ed8da24b92975c12b0a354ba60af81b6a5cf175c3f792e5885a1f7a971c5bf20154b8621187f5259d46061959180a5bf0efc96d52dd8a0a040a96dc32b2161409e20f9026a5b31fec92652d7883e1004969c3c325a54b561e192aea5a71fec22452d185f649727fac5d108361db47fa41ad8b7e10047f284230fea175c0d68448a59f0ff41da8448a59b0c04143869f01260a9a965c6bf2593106c2e887cea58f175c30152c5891e0222892c12903a118863109124a58703ec960c74b0a114afe180926ea57b0ff42244ff5829e1f447fa81e0a2a31fd48a852bb883e4ae61db8448a56f1df43ee52b58f7a31ca959c7f924ad3a9671680d91d494ac62df910ca46f16ec886458d8b7648da24cc4990b1a17ba957c40108914ab6195844ca5570c7c22552a9850e0c0415352a78bae1fbc301529f8b7e4a7a952c5d30c094a8e12590f28d4b1aac3528632a543103c3e6529f8fee443294ec5830fee13b430351d5883a475292ec3c323052e7692e8b9ca53748d4294489ba04a1c2c2c6889b11914a66114833506c14a5e1148360a52b1afc3e7529386660d92948c2490709497692e81fd15494a3e81a8378a4bb4974626528d8b7e3f9c7f280410136047401341ad835a180a945c5bf1fc94a262ea84ed0c014a1e2808102a4cf16fc9335285877e4a0e03681b6a4ff0f0c224525da4ba49fc552528182520d9293fc1ff18dd49f61148362a4930ffc18d9248a4f713f429e5279865249de3fc92758786113292ed25d154a07c45aa52738ba615b430152718ada4242937c6bf204949b60368282a4d7142491052318c3248c292ed25d24d316fc3fd92678b0649962ea8602a4b716fc92d525da4ba2bf2931c7f9089549863fd83b70899497e21187f10895409681287cea4bb07dc552489b9136126292dc7fd221949662ec9002a4971ef43b683312495495e20e83ab089149561f082c2a4a71114928c3db0585493e09b8fe4a49b174c2b58602a49722143e85249883e112a923c5bf235549163b687cca4871fec91d5241866221f291bc5d3246d48fe1fb85b7012648f608981caa477) (ReplayFast.packedGroup 6 0x205440990391ffe117489188a50c86369c6d78dab265e1a5438886650e8a1e2c38184370c66111c4e74d059a9e01346b48d9701e200ac06d8d37049300b40328815207206fc0e28d050492480a676c6490d6100ae6b4806b145642840238da301821924672802b00ca204c7ff91cb00b6353c89193271b4d33763c3806a94c7006c86147878032006c32483e707ba1a5438886650c66298c371878709724c92531c5a107ba0f8c2d387730fba1e743a847878b5616843c386e291331174816909e8f0f033425f42d38f5e0afc13c424989220b4a06dcd690492368c06080db0f0e16ac2d081c1097a0f541ee8b9d01da13a44a2844b0f5611123c3c00b00d6010402f85ab07aa16841ee81c50382118c991880b0e4e128c3d787a9088e13dc263856b0b06034460f919901da329450e42499b46092406040db81b6353a124c00b0f0e01aa06dc00b00d609249918da301b60302124c23b0492030206dc787047600a4005880119fe013406d806510263ffc8918da68493002c035804300be092240cc801098d202e2348d9690030f9c1ee8a628f0f192434a87110d62029435947858c8e47c22a2c5451436043451745458226043c50942498f5e09e2060d3210181034e10d8043004d03066cf80c101a635a40178da3037e07143c28249015647640549333052e0afc44c85451e51092626482488f0b002c400878509221e1c81c8cc89003010c00585ab0b4216642d382970f0e211c457919e8f0f1e1c40a915a8f0f07140e0804d0092353c67f82ef01a11e160df80ae8a8b202c45740d38182034c2a28d688d3316ac2d091d9097915160788da3037e369c6cb84a323b202bc0148043052e34dc83a9065115d034e06081c3037e07040698d69005e369c83a8639116e22f481c838d08be0194034850b008e012c0bc8d2702da0df46c18191224e344a169c2970161034e6b48d4f01a6369a124c05f2325034e32e804d215d03060358a2b008e030402d80d3264209246a48cdd005601941c688bd1ab5092603580c100b6034c990824905a600ac67242d380d6011c515806510263ffc8ca8da705a235a2124c06b008e28ac6b88ced1aae373c015880081a7030425c8d9f00d6011c5158d691b2e1c046cf8ce51b2e00ac23a8698818301ac023801b1456368c2d585a1103219446cf8d6919fe339403e846f01a6204c7ff882122c2353c02e8d27017e030416682d31b4e1a5433690bf04921e1c34a80470b5616842d384bf0f0a1ac42a284e3234d4cce2488cc98c7211723c3c715097d1e1634a85ab0b421b8c35884bf09c61e1c3c291a7017d20660358047145620649908065102a211c6645325848a0bc2664cd9f1ad233244578d36a64311bc6cf4cfb8cc2448c11f82d719f5356e6ab90751ab5422e15c84a3015d2026404908a85c70b8c263531da63a07cc1008958a63b253c0fa89caa43706fc0e0921aa603259c4a1820d12e1486e90b89670412250a90bc1f103fa253a903c1bf03822c444a251d98946432a89dc1bf03822454878c95703e225ba84bcabd212d42d62538616a12f425c509500183860714314862b004d36562d585a11a1201aa30fc61f0d6534ae0cb806694fb09d41614a5b94b6024c53e4d058c8e00e485a909e99b306140344cad809a01925e7c6610dde145e2338516928b06fc0e08bcf037e07044a24ca190b2223264cc553029634aa5e7cbcf1452080451d4bcf841a07cc528431390d20c4a4a3c727097902563bd853a80d72f3c04a83e707aa0f740358947058208b411586a7043609ac89d90f10c6628ac2228998945732646b44947979e02546b481c3038a251c10d8651007e08e40138a2b193303a46724a2b87ba3fbc4ccc1bf038223d447c81f31211251e04a8d6919ca03a44a38d690536265e2d585a10b32169c8cf4947838606fc0e281c111f6290c51588fd004e07bc0398a16909300e43238ca1244d208e222881a80d732645e788230e2a1ca404a806b1ad221241ea83dd037e0704039844b0b560f9c2d084c726360bcc12f8c1f157a25169808a94909313b464c4823979e0f541f3809500d600fc53940e79b3e11ac6cd406b83860714035861b0c3a009a035cbcf012a32641f381c307aa07144a280270c5201ac393826f01cd01ae67281c5038625140138629179e025464c8d6907aa0f74411806b0d6a1ca4424825f04aa111c664894692f710dc4e04947983e2602424c3e7037e0f74179931b19ee251c4bd80931331208e6728095193235a41f383d5052e0b0412a8d9f07ce0f7441182f32636353c67f8da722c21bc44248d04904712e46a78cff0cba208a4a2cbcf193235a41f383d5037e0f7410d821d058201ac179931b19ee25ec4a2899701263392650d02d08b9326699a8d691b2e328464c8cac999316ac2d085990b4e339414d919e995b16ac2d085990b4e33948cf8d9f23da2114831918c94bf2a7451a809314bd32665e7869507aa0f9c65082c10c923262650cd97038a070c2d58599094e086c04a803f004e02541ea81bf07ba0704672849512a625a40e481ef03e6344c49989c303521112073c2c10d6902565e7809501ce367c32485ab0b32129c9939334993b192434a8c998e221aca5f2c2571a9d29ce16086169003019485e912280c70134031912281cf02546cf880101ce29ca400c3d507ce))) (q (q (ReplayFast.packedGroup 6 0x3602894c22f06c1449e1178366a1e70f6c16443cb8d9e0f2a877c12d06c1046e02980590365045e34787b88007046c0018116a18708846b843758f860a3c1f642db86ea0b6a857c15722e142b611b876106cd42862a5900e8e6b1a3439a507782a24a1a4b2c0cb12c941ce0a183e6879717843ef437b819a458a16cc2d907960dea6cbc0c91b2d40de11a812d06cd3d3e7a78f1d06de3e6a800c22904fd373e13d80570505216642c882e97d32fa405c8b889b5f439400590e09b57179480146a1a06e1a826d3c1230266009a6cfc69505852316462805b236d3006181830f1801365e06180269b2b07a4809817294070cdc3a84809901229b2500ca01140618ca6c8c77b20ed3606246869a9ae30cd40134d698d161cd26adc123004d355e27c85289a9f3f940eb8041015935260eb8fe50082438269ec7ed0e9134de19b83ec9a4f114425e4d1f80ba2312689c01d02e534163a5863299ff17843ec4cfb8bca10bc3f04cf78dba18ca4c9c5c31325121e2c28077090d33d62bd92ea99d71b4418e873699d3109c1f64a4b880a292a672c5a3094904c6098851c8f0318cc3bb824d070d1dde3bb87810c651b1e36386cb0c651b362028fe48d931b24366863299bb106495f480b8fce202a669c1bf2625333602693288ac311ac2b046b7801a1ada65bc419252920662e38818849307dc12446378c6e4caa0d7c645035d23be18188ee996313f49814ca9842a4c4264ec40525013266027912893330c644cc47cd8ba21f324a2c4151289163e2ea858e8d33178434c4c1f8bce481a5f2c039240529c6236912a94db00dc8d74a5980aa43ba525c5c3249d28ae2109156915b06fc45649b7880207521f1c5e311310d4e1a983e2935f10849824999885a1b741239022932f17642bc860293273f940eb807f20991f3620d87cc928f090c87949458b9a4912458c5d708521f7244cc42b019e07b243ec40725190566213833302b20e8c3be8388904733ac67485ac8b1f16f427285fe86eb3fcc3e787cb0b1e0dd443e48198a92403a409c425245d202e20786bf060a4092400c5e5085e1f723c3c159084e0e123a4c6cf01651d167fb8b9c8d5b100c92a927c8d331b6c3bc87d88b43016c12745998daa18ca1f3c77911610f8e07c874887ab01348ca42d38b82122487141c580aa03dc0ce817281a7070c0e280d2849307bc0fd8a3a835f0d3411340b1a15a08fa038c4e32209018e02c8176805700ac65d8801038a06fc038806b01520a5c6d190cb09221d14031846301b6265a038c07100c735a4058806300d628ac1ee805707ce014c1788249035e16842d380550a7a070407382d300da292a169cd1f059e33d2124c5a10b4e015429e81c114da29c4522806d193228620d7c06300d6368c3c3824880c7200403190cb1b4607140df80a9052e12443a280b101ce0b4c69e80db8c8e036a031c8011b46476403187872669018e0588da3100247643a281c5037e09dc13181c307aa16841ee859907c6169c0e0807900c6009c0d7879d0f2214641b1853b070e05040bb81b4835f0f541ee84470183486c4cc406381620f542d083dd0b32018c2ff84470181018e6d180630162070c2d083dd07c6169c0e087910a760e1c0bb8d970d32349c0d78d4e8d3326bc48184db136d06be1b783771b210306903913a817b01e40d7827a816300ac65d80c10d3207040588b9d08ce365a058c8010182368c8ec80b100d61ab46b4805500ae353c6728d270cba02f2356c05319fd03060608d9e817b01f40ee80bc8d330304356847b10021a646cf4801801600ec035469990021a623a2c1bf038a1d12400cda3037e07146ca8745857e02a234ccd9508c60b4e0df81c5015612440548297132e18ec06dc0391131030601583d507ba0f8c06082570f46098c13087a906c632c46668ca919a632dc2238349086e306a060c0c11b4619241ea85a107ba166406d86950f0e01ac3cb87a90f5e1ac43ee8447094618146cb82d320e63602169c5990b421814079894481b7030401583e707ba0bcc16980db0d5a014c67b86990e8a28ac1f383d514b209bc160474594560f541ee829704ee208a34ccda301b6002c34c46ad805632ea2d5c0390c8e427a06dc02b0f52036a169c5ab0b4232c440c82498b56168402984c681b735a440083e707ba0bcc03581c307aa071465d8cf70076112c13b8c1f1326265401340c19b461c442d585a1128d018e0df81c501521ab4055402b9b4616ac2d080c100560b4c4a38da301b600ac060806305a619242d585a10492016c263424980d6400412442d38c921a54388878700d6092635884a31015018e6d180c100564c8c02f80630f0e3274169806a80c700ac99193351b46036c6d38d69018200bc0588d4f00c606543d78d8281634764515402b81b600ac0178d69016201ac515804700ca204c7ff824900b6353c89184b91b4d09262d085990b56169c6d180c101b600ac0588ce51ad200bc515806b008e019440a8847244e467c4098fff19ba369c67d8be4816347646d1402b818200ac05882571a6e35a406d821d1b2e03c402f81c307aa0f740e281c10c8e0924023804b004e349c13084451b062e7421a8195244a11fc49781a11a2502c66b48d9701e200ac06d8da3018219241ea81bf07ba07146a7804d1a0a086c15f826d016200bc6c1849100ca) (ReplayFast.packedGroup 6 0x182421190ff191e2dac5ef9351061a07c45d688010166179480e87670d7a400c0f480b5188a05141518c03273649d2151c33107f206ec143841105be0f3442f88610b1220b4451887303960a8c1a38378969301cc119827e8c13182464845b987f216e491e4865877e489a304c60910ca318c10783c5160d21963048c6303fa2eb4822860918c607f45d6820916d6323c187886520fa300c35f8f7f18c607f45d685e3200608245b58fe918f613542038a05140e3a949d68b4918513a967d08f9b09ee12e403b8ea49eff300c35f8c6320fa0cb49bb8f7f0bc64f648018f7d188a458c1c891e318514e4e327876496f716145ce4b4982524c9411491b706c12c5e2e2812727d5223e447820903fa2c5a447cb4903e22e52440c88f1289219686c860990ca220430483c327e918261ff84210c1122069138865a7e60f0c9c993f3191e113417d8bdf175a07c420d85d116d610049148449188a107c60186bf050e02e416f8ff510ca218c644883b11d207843e881450ece2202597cb7b03e22cba9c9d3f307864fdc9f98421259e26bc647844907de10045ef8c2916d6311464481bb2726492e143924aa7ef4d4c9f9d3f327e90b860a782e0a7eb2c1c0fb8baca57b0ecc95e53f3a7ae43fa9f8c15f00a606da93fc42124fd4fbe21091e4a6db10549b653ed87fe495a1a7c3f1069d458e8b18bdea7d7028c0e949478672251a9f4d0451759214e10c885304794f9e3ba85030a754f963ba877f0d494f8e9c092bea68f25949a38026a7c3141408183e50b59201614383f71009470620091c0a7bf0cac86d53dd88f6452a4a3c3af128d4f6e006801d027d4f66814869527451d1e3a38764a7af100421093d5878211229e9cc7b17be1a7c64753d18bc606fc80d85c5115a122480991ae895712e425553cf875e0e1a9d3cc01274e2fc29e6c1a503d14f2e116827aa7930f143468280a78f0b0434a86510d614f1600f801901a144863bd9120910315cc3db8275036d1dbe440876ea7870ffc30453c187260de29dfc3ff064a497a920c41124814ef63a78505067d4eee19d8386a7731b4c39b517d8b2245f29dbc3190486109481145078a0e1d4246cc41526da1db40a688d89e3b0dcc78e53158856033c98a53b589424042290c52104f14ece00e800f01554ec618c828b019e204a868c41f07fe0c64868536d8b9a4db29d7c73f09721cda9d6c39118894eae25c81e4a7531e0c3db53a798020c1c630504188424102052c22b014a0b129d2c03b01554e8e30a86e2a03f108480f53a1864a10841ff90d0a73f053417051218aca44829cec76d11514e4613d939105014e6e05982e720394aae20f92aaa25b01048bd912ca7330cac3f190daa72f1a3c14053958fe21f72175c2e706590a561758294a7274114601524b88221afc2e6924aa72300fc97842e1882a1db446c894485bb0b841e482dca71f1934162538d807a04e29c5c6670f114e26191841f088d0c6e20f831b088d1d663af86328eab114c28c460d8eb218343aa42a587e60a9267bc6d719ed48be9c0922f01594e1e34b84c6a70b002c09d538386ca01141b15381802a002c056537f8042004c05450ef845e43ba9bed0511fc91b0e46186c2a6f7176c80853798c9a192c1b35377a0fa1ffc7ad53758c9e1aca9b9c05d05e94dc614892c48e0f203c383536f8bba1f829b6c76d0fa11e0619987610eba1e02897c7c3225d4dae36c86df0c654da60b38163004d34de3e08d36a6cf01040218366852b021414a529b8a0a16b2894c405026644a28d7c5e3202246ba2dbc0910d3e16dc44d4d5b949610140df85c523c622b435b8d5b0d9915362e6876d128a153427d814d25354ade21492b6a6cb109c1c351b78bc646da9b1c40502660d9c02181d0a40f109c9034ce9866633a29b0c27b0506015c82a535f807a04ea9aec68904fd0b6e20c885d05b5449e096912682db01640b643cb88460f2a9adc7f1259d4d662c2868b0f714d5e20c86bf05bd4d562108ff6a6a7178c8014fed88423fb28b8c4eb22e14d465ef808d16d51fce9a78c0287971fcc1e5534f81722eb29a6c1b9036215cc0bb4dcf81360ae46e78026a6970a2c18c82c29137135418384190d7e226a9a4d0e5001643329a3c15723394d16029805705e14a8e0ae92a2a68712e47fb53418842112299fc66d0dc54cf62ce933b8136022299cc9652339280e28187750eba280a99bc6a51b0218ca99ac76d029a3822999c0b30f2a33ea997c5730a814ca62f1932783d201647fb5325880604cc05081d0a6433fcc4a2531392ca0792988c5910b2a131a981c05502d94bae1f082c0a57f00ec03c529591ca2512948c00d01a11f7e28485ac8b33178434c85990fbd4656310919486a30d441f6515b8bc607a48ad8ff6846b100c11a813306c14a362b981b6a50301540b9527d80760b0292ac4230891493e1f680592111491611b86aca45f003c0b94fef864a3fba913c32508994896141827b2437015c12751d780ae475a903c1672521480e3be8800a3e3173465b51d981420b02807c54d201d472e8e58172918b179421788c4a3970cd407b8360a36f0f6419a91af92ca3fda8d3d21d097946662b9815b036946563358788a327161408b51718d1612128b1c69f18f5456e0a88964a2771d841188366a257281c50280b310021b541f342938526)) (q (ReplayFast.packedGroup 6 0x130a7ebc5db0a7923b62cd88ec9f2b005400580a89ee7316c2a48c5c9e9f2ea42a48ba4846f1d8411b86549e6f18cc14793369e3b3a6c7184efb87b20f3c1b14ecb803a003c0564eb98ec6147a75bc0fb02753a5610d8e94902308544084eb58b3e16a425e4eb187fa4312124c5e7049133a60e08ce89d3f243c265890c9d3b369c7f24e9b88de3eba74ac21f05853a3e2378e30989f16cc2d88c4e9d1b478c5d54e8b89ce45ba743d36721c1315687081d0942b0a7414d8e7e94272d3c62a808f153522464488b010aa23202448c5570a922c0a124c8910492179c4488a15040e28a2124c24903ea284a4f3c5b30b62279a6eecddd213203ac0798dd69cdf1014861836506c6086c6d34e43843645aa658c21b196138862d98aac9ae3003400580d0946b28d4547820b168528d610a820d1469344e2da85b116c132c610e8278995306a40d191cc98eb04b408f896498af179c654844f1466081c50e4c51866a047c0814be982b615c429e4bab96224bfc106820114512c8e0478b2294c7406c6b883ec92e316cc2d88c7492df179c566896f03f6084c524496f942a080450e48ed8b46131a42bc0151a252046108892e8eb7005c00581408b9f173c0a781e08eb31d6c3ac4343a552215c65b42a5881a17443f387bd06160fc41438cb711ca23b4451880510220a941a1843c8e0f1c1c47448398afa412c0dc437f86fe47023f9c063156d182632792f30d610b7e198880480c7018c17d82df0c12410c9d3840123851ec621192bc8ef3170c65845a18b86075a159c40124a903f69e28a630c65021e029929100f1018e30490430c12018c2f087dd079e1f6495b869901fa0b7c15987b1159a0f145d587f3188a021c7478e9b06e20dcc7458de51d0d021e1e2921d0972021c3478b9d09b63dcc79b83711ea5021e1e287b7050206ac03690e503a1018e07e860905be0acc3d88acd078a25c40df87bf0efa1dec0318f5b18ae3a7406a80d901c22fa44b78e6f0bc238847ba806d00ee01cc90d84f71e7a1714244809d06de16b401380ff1dfd018e3bc877b0ee61df43d88acd078a25c45d58c030fe63114644841100c63a3c21c89c9172a053c2e781e11072218c04386890c66178436a848d098d021e74a8c510dda43f45ef40638ef61dcc3be87b1159a0f143df85a100c6178404381b70f2e0a02043d07d037e01b403b90e501a22e74977808709b614242d685c509ee3cdc77d836f1ea5379602e905498af03f42d08063188a3cf41b78efe98a31de43be932d1d2a4d8437686f5045a3a6474b869507cd1ec6200925e8567182482182b28e9b07f45d642b38e9a3b2c07e87f3056603f45d58acd078a0cb416f8fe90f6231443db868f04ea2e7427b84db1fae11b47214c5181fa2eac56685730b0a31145ce84f709b63e6c75c8fdf00c63c723d8c0fd17562b341e2832d05be3fa43d8868f173a13dc26d8c511f091ec619682df188a0acc07e8bab159a0f147f487b70f6216145ce84f709b6315c75b8e9f1d620dc42378e8d04b6379262bc0fd17560b7c7f48acd080e18242f087d90fba1b5490e83db216e1ac47ca8c518872318a159c0fd0fe618243bd80fd17562b341e2832d05be3fa462890d905662e7427b8c4509b63ae42d080631e9d31461e2868f04ea1e5c5ce84f7036e136c0318eaf08da3792159c32d05be281c30480fd17562b341e2904f1fd243645ce84f709b60acc75a8e9f0872315c22a8c509d6b1efc20381bf0fae406c3b983c520e61664094913a85670acc75a50d980ee16142414eb5973a13dc26d8eb50dda3ac2159c3c50b42178415990d904fd2eae63081fd175542de116864f04fe0b2403690e493370e041f6496f92de02e44cd50738f7e1f5c80d877320fa4874159859907f21a241f690b704fd0ace10d822d056641ca86cc06d00ee13dc8804063a0fa018a0b6d07d02d925c64b881fd13953b2e16f86091ce3100421193d492af186c3584295877644ea07ec6090f7e0b7c2f280b301fa281c80e8957243a10bc0f481bf21b20a548928405045e01fc80d90ae852b436416f80fd0c12255c2f280b3140e407490e842f03d220040df8381052a101c76586892256182214ad01d085e02cc3df901b07da39c414a50d985be03f48e090d892af480c30448618456476242fc5c30a3503f64ab8609085e179416f81bf0f7e217c430901d03d2101c07e901b140e259470cc0a1024e074242fc609085e179416f87bf10be4c9c0f480fd055710bc90182f702e503f620381bf01fa03dc15581d090bf255c430860887030e0442f49578c120b7c2009341076e0dfe4008401268210bc2f281e906fe4c9c80e80b3037e1efc42f83ed052a0aac0e882f720d10b7e8b189572326223c22786091ce20b7a6eed0991bba03a470c4e71885e456c11592269bb339c407580ef1bb139c673880e51c493e567cb86f51f29489e4008773078a179480180b3203a4874217915b244e16624abc95704122722913c07326b9464e4ac82091395458e16f860908464f0a87fc1a303d141f600e801701a134168088d050b59298e531802101a13dfe25c847c9d970f149c882810f72464c03991f49d4b0d241a38eca90c34e6c196485f81fa0fe23a6d2f70c110b7e16f858996d60824631422f877208bc039827887f31d3419f42dfa1fe182421192cf1852) (ReplayFast.packedGroup 6 0x366413282511ad6095c6d087c30f821b9437c86f11b4a36a432886b12662138c486423184ca09446b580ed224501a6034867c838b09941188653038a369412b8da104a235ac38091230f860d5c24884950d720afc67343578c7200bc8e7845c838b099412b82310ca636841288d6b0e0213240e287c30b521f042cb869d094a120424989d918d242fc39c426d8e862022118c2310d3a111c891826504a6094412b8d851b4235ac46a80f100d322f41c6819500d108c629b844722460994129825104da194411982311b1635e46e988d501e222dc45e9039071a0d5c5368cd900d2142c68c864d1a5909b629b84472246099412887c31ad636b438091b1005e145c45b8ce720724254248826d1b49111e13282571b42099412b825104a6448c32b81c50436138430584c90f861f041eb83df0cb6196433780f10dee19443198d85090236a44f18713088d1bde6c58fc51ba619f445b88bd20720e345388cd91b8a11e4696466f84ca09446b5460b84ca094429b87011ad514de13282571b41138627086fd0dee35ca270c60b005e124c22e8895207221fc45b867d1ae603c427044798a6e1f043df866f07061e22132cd5104ca448a1acccbf08e2330a1abc63908de44c2136c2bf0d710996136846f08f209941368357102e22f41c6802f12f50d5e32e804d005e18e41ac8d7d0cf618e445b88bd20720e348988a6d1126142c6878179008a0d5c09f80f702fe348a1acc6390f820d6432987650a16117c815920c84db11e41368da092f703b46564479a3de11e46d0464d82f243a223cc683043619341348cd51b0a07143e187c107be0f943198d51005e11e41af8797070e36c41b889bc88f335ac23c8d6b07ae0f7c3c8868f088f111c4bd8db488f3354402683df07ca0e1c6d8913306e221444d8838d199a01946ce80f108f2366266ad1ef1b0a071410d8cc504d2193434187c30f8218cc95b8cd119aa1e5c1af4cd599660f5c1ef87910d1e111c4bd8cd4a56f32bc1ef83e50ece0dc41c389bca3df07148f78cbca523010c15890e0a3df11bc31c91ef071a22f49068d50a3df36146a8804d032a224e2378892a31b36842379123838a32f284fc635263d33261b883771a490d7e6ce846d197908f623584671b6d07161af823d038a09ac133825507ae0f7c3df92910abe18f46c28d6b1aa234a486386391ffe22d433b86e50dfe36d45f6c5fd088a1ffa45dcbab111e294454a81f314750d7e0e2835f0479227e3bf853a8c7b119c6cc435f86be157e2358d9c86bf118c01f91f4847b09bc6d041c584de368431e8fff04d6071497f8d290cba47bc6c241c584aa4a4412a826704d618f46b5909f1176229c0e292ff047a3ffc891916506da36148b087c10f7e0d7c3c4866b1b510d7e29185371b3a34046d481990972157c2f48d98847b09ac6c2863d1ffe22946d841c5a56e000412a826704d618f46b5909f116e40e47ff92ff25e60d7c0e282d11b5212e46648d99092246ec8c68da519ce0afc88e41c59b0a0f5c1ef823d06da111421a8bed033206346ce8d150a6e07121afc3e90f820f7c3df82cd05e608f4335836d0f1214dc31c845f1b3a142c44f85431a2a36b40ce835ea5ff09546a84bed97da01dc56e52b784aa099c1358d6b213e22ec43d92b6a5e7458468052b79b0a0f941ef838707ae111421a8d511b620dc4617839b033206346ce8d150ade071231ec8b504aa09bc84f8da088b718f4286849308b5235646a91b11ba54a4632e8d50a13f205c6a8486990d20c427e7c29d213d2a7e06f8a9e9e9321a418b4f3182764b3c0a04ead95721a7c5564c99880207423abc50d0c861d5a404c34b101102c632e80b091a30ffc194844a919f07a45ce48c3885e4d6a426c42327291d062ec842103d11b1624488d08c1f1e4430786c504c63d22362c7910f2e18469488e3c8c1f1e443cb878d24aa1a347dc84630cce11b495b8e3d1f9e09bc13a86430a1a3cc47b580390692480441e8843108a3ffc46188a7119e418c3ab84610c22183c3a0849119323ab427b84b90bce3f2c16886c5047a1f141b687890a4606642ae481f80620a6c04b884d103e182c42291f2909b326404b881d109930362888c0ca56f3eb42328fb89ddb0d1c1a48eeca52311b47dc525f80a601e292ac7990f223e42306c0390a1a0d243069200a18343041134f999e523e64922c34d1da148f63f48c92a44f16ec28c4aab84162c62551d2271546132c555522789b2134c634521ba6822e7254ec4d709ba2a728ecc017270947361fe8efb0891470e2dd91c28c1b430430651c38a32166c30141d98b7e07628c9c3c30ff24d628c3c00d001601d441c50eb8b0643aa8aed3170d621f0c8ae516b86624e7a8b1c4e9212144ee19283ff23a944ae21585e5203a07a40a88d96a24f0c2c21e48858f7a0a1c4428cb6a203106c0f04cf588de3d8235bc5c319e9173e0df86b68827104c2e750fd8772449a83bc4012681265e09090768db316ec4cb41af806a06ba283c0c726e10cf619e850685271b6414950d98d06461a861c4051b4e430c1b450c5a18a250c1038926a18b07d40fd89228c97192c92249638832258a85bc61b0c521ae284ccfa308ce3912839c161228927762f3907293b727bc4ee854913b527be2a7855513dd41ce98e8967041a250a2e5c5c90b96295a7efc59f0b52)))) (q (q (q (ReplayFast.packedGroup 6 0x1e41388f8701ba3cac01c8d9d1b36114422980211d4e18c4361884b108e22bc3c282971db64dfc05681cf094616b47d886e70edf12d47d946c3809e05e432e80dd1e5600bc3148623218e08fc4528f0f059a0b5c7db819d1f663b6c37190ab0fa610e47dc46319d4e013c00d865d01ba3cac3148623004a18c442590c7047e45944528f0f059a0b5c1b68fb71f661b8c80e87d70fa60bdc0bb46319cea00e4314861b108e22bc11282970d663ec2188c4630c190376188802f04de3ebc2338fa304ce3d7c1358f871b3a366c23184350c1a246c06e89cf01d23a9c2268e7519b213dc25b93b48c1b36746cd86f10dfe1be47d98fb91f62336427b84b5093f127c8084311805e09bc7d784671f46099c13584630036004c03c81790dca3ebc32e86391ebe3e1c30d8013086a0c4411c834120cd0c463728f871ebe3ebc06e8ea7086a197414b860d1f721c7c3948fb31f620b4434983110d86219a306cf871ebe10d43f1844d121203a473a82bf275d019688d8f28805f01944d5868d00ca26ac3068d0f122e1e743c8802f0f8a18c412e876f0fe210d407689088edf27e47af463193f201947db8fb51e821d0c89983710cc61dbc427402f80ca26ac48b87910f3a183468789f912f618c40178fb71f6a21e47a0825710ee3caa43ccfb522660dc4459884f1db621ec43c8341072e10cc3ff4879804a004c22989f7027d21de9008349108621ec3ff8433032a0e72318c0651356118c48b879d13e625ec318875509ed18c648b897b0ffe05e403289ab122e1e443ce860d1a1e27e4219863106da0e6c43c8877108e3ffc0178fb71f6a44cc9008f4104ae3caa318c17900ca26ac3118463122e1e443068d0f13f24c8c4f9897b06be18c4012801b002606dc0dc896d084241148d784f720aa17140a083411f6e23347a0496d80ca26ac48b8791004a006c6918176922f31a4308809525ee26f44fd891713e6009400d836d12da05dc68c89ff029e25da4b6c423016617949a149178c2231a448b87eb13a5245e308860d1a1e10e44e7460d98d201944d587ab0782184448b860d139e1fa4506460d8fd6183248bc06513561eac1d783c50f32009400d89fb100205cc48b8d19137a05240a6896c9a3327e47874d0f93f23e1a634c97b140d27e62368064935711b474d406593e601944d5872f13da38c24d5c97b1356281a4fbc5190b8604e24d5c0650c46186c00d80131c62153c2aa855b0d1a245c3dc8e2313ee27fc49e876320e626ac4de839113a60cac9e4828320aa08e41ff938893e731a46874917878a24f2032c97b00ca27cc7478e450f3a1e3430889b3122e282c3f589d3109b178442649f380ca11ac719879d0c2225ec2f58a0680cb25ec0328e310a9e281a306c7e513a901964ff8453222a25ec0328e8f1c8a1e44307877b122e02563068a0a80cb27fc2358e331c7225ec22980650a32164429d809513e3183c4d9ca0b140e18363f28a1080cb11ac719850d12f627cc4f8855b126a0f148398e23136601944e2860d1a3101962358e330fd60e443078e3b0e860dc40328e1304ae3832306c46b1c6609a43068e0c93df27bc4fc854b13e1348e22991149a33176c22991470a7527ee2ee809485a727ec16989f2922f018c48b49dd88a6272c497854f0aaa17ac4e389c50c1e443c3bc89dc9977004c01092650b7e02aa4f6c46b1c6525ee4bd8c6909da25ec634835f1a3232ec66c86111a4627b470b8d271c6a1bec86d89ce9a4f13944abc62912ad27b6634846b1c66348c12e82691c2638341398e23033218a430d8d271c6a27b46f186b305720c946ed80d5121127b665d8cd90036008425c8e371b160adc15c8325063248ac6ed89cf12122654068894f0d7e1394059808f13d9362e314861b09ca1ad2693c0130042183471c878d1c760dc41cd8879108e08942d58ddb052e13940564d2388d638cc21c843b1c4609cc70b4d1988da25ea660c4a3057202b24bdc35f1982343c66c86111a323a6c66c8d230e6213cc7af80ed0876243c4848455089a24443d2897a9a4718a430d8d2309ca1ac2691ccd91f621394009802124ca16fc0558e75092e03944874d1986be33046878cd90c22346427684e50c52186c009802124ca16fc35880ab1c8e377c24b80d513d2379c37484b91c91346666c84e50baa243c91d84551221343e71884691f4533069918cc09a1316f498646a18d261a8267ac5d51a4d336622884530bea17ec2d64cd58e860192634c46d18d132b62378e2e98d311947174a6d8666100c94b409588a60252528c30f0e191d562e0875493631a3c03b848292f7114c91348d58f7e175c80848958a2211823abc1c9031a000a06ec435153d0196322803921821d5a024c04901ba11d403246798c7619e2424c1a32501205e2ec86029013202407680df1bcd202674980d91c351ce667a8e168dfb10044c946f789463eea33ec495109119be2be851c83bb3c3c0ee8ea68ca716ec300464da63a4c02305c69527461ac222fc03908bd150e30087fe8a6f16a42cf8d0888b7116c81c88b7236913862a1902b21191176345847c888f07fc51243578f861efc172933e84cb1ca4225425192de2b345108a9503f22942118c44f18ae288454a8205147501a6034826504ae46320e2ccbd08de3682034c26504a6095c8918d851b4208c40348231038a) (ReplayFast.packedGroup 6 0x3c841508e648477019404b8725005e09d406e84630036004c01080ad015201e4250823b037e10044db844d088a0f7c66c8754859f025c392802f04ea0b3c11d83ff24a50b3e04b826f005d08ee31889d2812f00bc231801b0026025c03c4223888a0f6c160409781ba11ac04b8f2d01ba11ac0328631005e186c009825504ce088c11c823b1212260416791e326fe253c0468e76859f260448480130042270c05680911ced08ee7b08f4307fa407c813801b002600840688ea9059e25f447f830d01ae26741cb8e76844703742358f611e86019411183ff203e08ec75482cf062e037c47f4317883e42a211dc01b0042034425c841f2045088e06e846b0c62242411180e91ced088e318890901ba11ac1e28f89005e114c11180a704763b74824850f138908ee4a7819d1e22485c105836f12ce272c92c89ac844718c400984530042270c0558455138a039e095885e812f037423583c51f12368407380650c6200bc00980210c8e00e411d8f4304b63d8404b8909093e39dc11182970b5621148318317138602ac22a904f13890c5e24880a70942118490b90110aaa259c2ec89ca8447004c01083171301025e06e846b005e0f147c4823b1e86004c032825b1ec200e432380e70042025c1118297062f0a7437b80ac8447004c12d80390c8e11ac6d080210b562114831844d19b2088c4c380ad0aaa0ba624884608447188c00d90212276415204bc02f04b63d8411186311cee0a6c8f98841103a21ac24f88fd062e0b141ff86e50582407c4ab82e90922025c754449f84b603a47b0423b847600e4323822301ba18c4017838f096e210c422887b20c61984230827b092203742358da101ce0194231801300421dbc7dd84971cee02b4193849e8edf019439689568cc305e4235850f07363b741b7819d1e2112de1c7823b0072191c06e846b00ca18a42d587852402089c14b8edd1f7a0d043308f61096e39dc1128fbb0e5a4dd225bc61b002618b401084b701511986111917280cb0374032846b08ca3e92032c63101ba00bc231801b00261194137827704ea01947c2803900f205e43b792011f521e74330476f8026118c00d802f01ba18c4232826f00ca01e413b8f8504c63cfc421887b02f20e6c1ce836f068e3c340ce8ed88cc3181c22689dc8c6318c406e846508d61984219802f08c6114c13a80e71b423e9466c873309ee1ffc2f089fb0d8a27ba3aad37b13dd18c606e846b08ca10cc01780c10ede18c47d282771f0918c60098463003600bc03c80dd0cc21d541e286308eab118c01780dd04ee1cbc6c287548edf10cc33080dd08d6119406084630ede10d47b08d6b0e5e1d5666c84f70f3a1e44691875513dd1dbe21a8f5c8e4b09dc017466181ba00bc330827104ee1c94235843b1ec1198606e802f0cc23e4421a8f6b04ea1c962358fc08e071c0c10481f311f11c0e47a81fd12851b0e2ec86778b7e180a330c0dd005e10e4318827508763d42318c46b1f11183634689ce896f04ac3b2439789ce02b218ac9c308aa2712189c5911fc90b46393895681bb00bc06e8f4104b63d7c12a8f2b04c63ebc2338fa30626210446082d10c8e36746cd84630c1a0c547d8829d13160b141cb849f89ee336465d43979b3a366c22884530922128489e876f0b590c56231802f01ba3d0412d8f5f04c63ebc2338fa305a2183448d8957094603a473a43138c8e00e4009802106250b4601780dd1e82098c7d784671f46095479586470072096c7af801300420b44189d1ed115e3f3c73a82970c610b460098463003600bc06e8f4104be3e1c12d8f5f04aa3cac1318faf0dca01e40bc86470c462104421884710d621ec45b84350cee0e6c32c836d1f664d8490e82cd1d4e037c18a41dd8cb2427a06ec02f08c6006c00980dd1f0e0f1403c40dd83ba1b9406e8f2b0c8e00bc231801b002601e41688f5f04ea3ebc233865d103e3e8c3998fb885a30e3c795823b05f609ec18984350dca191c01c80f31f461c6c3938fb31f620b4414e88691f9d0c4e17d838f0c8e00e41898fb9086e113448443138dca1c643928fb31f620b4414e83131f9d0c46900906d072d077601781dd1f46119c7d782771f0e09d47af861b0c46118c06e8f2b0c52006c009862d00f205e424f8fb90e0610dc48d89cf09b243ac50041dd81ba3cac3238d9d1b3600bc23186290c46186c00d80130c5a0c440ee84b900f2246c7d986610d863e1c3eb8f5f04ea3ebc40f8fb919b213dc50084b7041640442e2895a903f05e421c8677215622d476d8fff033a431c78747d79f0e05e47d98f2b04760bec168827b133a127c7dc8437139e4aac20f90188d8736746cd86290c46186c3168271077e3d7c4e7843b042a3ee466c8a0083bb03747958039005e004c0108ea703ba3e1c13882771ebe3ebc8b0884b108e47b44578e75052e0a74318c0ad09463ec20eecea706220374795802f08c6006c00986311ebe09d403c8faf03ba067476d908f107a3ffc36141dd9e1e07741b78973261226e2318cea70622037c48d4311805e0c447d782771f0e09d47af80dd1e56118c00d801300f205e424f8fb90df61bcc7d88fb309723a9c4ab84910946207c73a449f80721e743c88fb51f6e0dc48fd43119b3a366c231831109723ecc37386ed1f623ee466c84f7096e127a188c01308c6006c01783111ebe)) (q (ReplayFast.packedGroup 6 0xb9c06787230e3e0094009813f0bf225544e291c103f625aa2fcc10f1dc50b9e067895905ce0f1a254c9090fd22482173c0cf0e461c7c86d42d3819e25641699399078d0b4e16980cf08a20b9c2fc92050e263eb2173c0cf12be082c10384a90e3e1c8c173927511e112a606789110e420b4c4af87150952081c105894305ce4dfc38b88f092230b4c7d64715819e1c4c38a8fac8fab18e401c91c48bf3139c06742d388a2132416992050bf11c5e1ff901e8bf3256c4af45c1819e256450842d385a6272a1e3ca110fd2274a169c0cf12b6257c38987172382247c10a89d285a31f3c20784190da62652067c0cf135a1704169896d05a20f1a169c0cf085e179416989ad004a006c0f4891312d90b4e48882d3019e26b43ea89610bf225b24b0c7bf2022368c4648451094a17f44b6491185a618a430d86b28b8324442e082d3019e26b4314861b0d664dfc3df84510566281c2eb896112fa404425688c91b4525f62fb898a92c3009400d87411227160c15549118fe2033a464ca0b131e1a7c4f545c18b82033a451c91f0c63084449e42d3819e0b4c2e0c2d112d912d6358934a878f160c31842d3819e26b416983c70fea178421187dd07fe1e6c22443c7878e257a1e4c58312450f1e2c182ef0412247a177c909040624ba173c20b041a2422169ca070566033a153c9c31339033e50582ef0c4618a437182d308a212d406785d50b7a342425f869d05ce00ac8088d9901e635aa067c4b505de188c31486e305a6033c35e8a07142213743f285c9128607fc22885c5094e022c902869d139e17044b088c9061a228c81283c9078e0a9a2e0c451240a273c34e8961061a1c2a25ac6bd135a18a431186e305a60bbc067892111f2174425a8a070fca1704475889d12fa16142be8983121a421448844b5819e23e4012801b08a217542de8d090b0615ac25f869d11e2244c0b782e7029600ac694901085df188c31486e305a626b422884b50baa12fc17782e713de006c00985830afe01e44f889e512f2133c26d89e893e3243448d890f099a25e24f7c49f0036004c4f784630b061ebc03c827900d240442df90cd1bba247a4f7c57f13c9277603482c2896b0b4c31186290dc626b425a8a07019e2dec49347038b0a431225ac9b3140e0b4c25a87031f5a1ffc16986290c361ac431186e31f4a3e9c18f8f5d0df2282a381c2d3135a1ea47d644b589ae132c4f442d38c4618a437189ad096a277427484e5208a17dc2fe86290c36008435889e505a640441ef83d700d227bc0e287af0b0611249a58d4f0c631c0c318894e93df006c009858300f10b4e0df82d293bb281c31186290dc641144ee8943124e278e200902693bb188c31486e3208a1c9c50349cf88a2171405384a6819f11442f180cf097d26b62ad8a070c52188c4d686e3208a272e4bb81ff123d270e3599204933b18a430d937f0d6612a23b7c76f1236134c4f44943933a23d40ff8942933b07d44ce49bd880211124d6c55b12db281c159c02500360acc4d685e5085e26f43f8896c937b26f44e9476f89a21dba4dec2b3102226e610988f0935b0acc493c97d124e084447c497d83fe07ec478497b842a247a159c8a50566088a393c9770402274a326c42312f50ace2c289590f7e179c2f0897d131613dc48b87c50bce1c0c32687f107860acc393899d841623e24c5c5e1003611440108b69097925f62c2901d130e12e44be89591306178421793cd12f227924c3c0b30f2633ea4c1c983123613644f1498389ba135c48649819546134454e497d8f521e5c400497b8fe24b52159c1ff03ea24241e182b292b31fb44ac4979995a3e924acc5e112b125b615581e892b34bb400d8451004225624adc20b123d256636784c70e92034243cc13710f1255e21782f692a716cc4f54917837e171480845b58b6a16cc4a941318ec615f4098485f825615f442f48d588a615cc032c5df00c9230612183af04f521a64348f88914b16144d8487988a6170c75c485f88a6217a43bc39f23a521ae217930490d311bc71148678bbe2fa240fc81f140e081c49e481f903e248a318c63112ce0814493484f88424ae240fc959042223d23ebc95113b2024c4c1476f89ba243a3aacdb51b664042159c8f505662482393c943056625e2392d0790bdd1bde017845d138119862ad89cb04162422318c631125e07bc4a7463183f207cc491460d8b7a1394848455b8446458c2df855b05a70b4c48f45c191f24b24490455b8c5213a43038cf50c46435225bc1f7041e259a251c92703fa24ba250c8171739127e00d8013219601aa1cbc95f0412274a06ac0d501b2378218bcde901ca3962169c95f03e225da168c1bf0b7e2352167cfe90d6508ee3b287b8844700bc4f240dd8036004c03c40978842482a032c15b0a7900be032863101ba025c017822309ca272c2ad89dc805f00bc111c09700ca0b4411d402f859e0ffc04b8065047600bc137872504ea128c11142cf8c36025c032823b0e4e18a4359423b862e0b3c11d8097005e019406e82d30dca118c017806504ea037400d801308a201e492e84f7095a17044f789fb13e2348a169c27508c6006c00980790d1a006c03584630c52188c30d84510c5a497427b8a01095a153c2aa859705a50c5e017809704ea0b3c11d826f0c62260418b860d0c620c3448443179ec6) (ReplayFast.packedGroup 6 0x213c09f8c98805f136406e8a07012a033c18f80bd044603740178a07056613242568211126624a449c8935127e16dc49540cf8802033c05e84010446009400d8013004217cc64c813f076e3ac4222842101a102561598094817b088c2e181bf017a404406e8a070bc6249a153c01b002611ec03c423981ba272c50340cf819e00849888d4e8447088c153802f01ba188c30d80130042170405691250472114c2fcc8a509ed170611184d9817a037450389170bc6272a229c3bf06560f24226872f26c1114620c8884854f0efc20f831f137a088e4af80dd12b6281a017c2a7019e088c26c802f08a2088c30d862d08a6171435b900b1291114611180dd140e033c8b78926805f00bc153c2230c52186c22882a68a8f1a3439e402f805e088c06784d98026008405491dc805f279401782230b8a10042a384d9123d151e00d871489b3037450384d90d1a25e21e4c40123a9088e06e8a07044619841e490b71f4d0f2634e80cf079223243fc873a87930cac46442238c52186c1e486b5044623247d344f185420a6c7b844c1883e40ba256c90f124223f448d88ff0b92117634f8cdc8793033c314861b0d721fe46b4422381ba281c0678451097a437426085e308ba40c488e848104461a2c1e44223819e130486e845d2062447424082230d16037450381fb0b0a24cc268893888bb033c22884bd0bc6088c06e8703140d0f264b484d112e5088e06e8a0708ba1dba05ec0cf1d6a02f4017822309c62792111c5c109d6088a132c0691a7614346a24223844602f62cf85970f7e03742a380bd0f5217e44d98754817b151c1eb83df0c52186c1e480bd04ca1aca05ec3c90dee01a41eb83df0036004c6d284ad08c602f2256c49100d2033c2568da91a721b9c32c87d4895b18fc0348dd11a7e35cc3758be5053a1a821e4c6f70a8e165c22883c90e3a12b4278937e8e3b18a430d872d0d6513c61eb859f07be165c06e8a0700363f948a581c5119e24340d0821112610f261e485470dee18a430d84f10d6636921e4c5470dee138c22886f70b2e1a74256937f07ae006c1e48715a2963f9237bc5c10656151c2e080cf0c52186c35c85f90ff21cda2fcc3d707be1cbc398844a8be7004c01080ac8b8318a430d86b91192369205ec1c5017a097c22245b580d23ca414e8d6c8a8f033c75a40dd819e11442ad80dd0be617f425e42d187d2277206ec0cf0ab6114416880dc893f033c228855b05a317dc8ed413b9b3211a465e40dd8ab6009400d83150ad60b442f880dd03821d04808817307ae495a06ec55b05a217c418a857f01ba15ac09d8025003605bc4f2849f2022329449e449f87be0f5c0e287af08910b460678cf482770b442ad80250026160c2bb813a859f0b3c35842d188024aac16843c9838a2792168c4011fca06fc2ad80cf003611440108cf50baa131c274901101a227948a590770f5e0712084c7f70c09033e0848a070ab615fc06787f7079217544f28109140e0b442df81bf20221814067801b00261c6c03c81c485a3042450382d10b7a033c2798d090e264432168c2d10a8e033c0848a070ffa156c2fb85f10e46127c80883df07ae112a2a3c0cf0212281c16887fd003600842da924911a2108406885468b6b033c16886290c361ae419580cf0212281c3fe855b0e7e1c743d7918285a30b444e9454788a242e2254c4a9087210d47ba44a99f3610ec7a943c98212281c18ac5830ab50b9e50382d38afe156a168c109140e156c0d3820f04120f220d3c55b11ea08142c188f08213033c35e895905a617042fc81a70212085416982e7034e033c1688c570dee16142be831485a3033c16981a705a21af44ac85c10bf2204408442d1834e033c4ac83c710be069c16888d50e4d0b4616989e70d7a033c4ac85c10bf2069c0848215138a069c2fc85c10b920b444e385490bdd04262e48453121e12a448485b3081e1f3c3938213041a23ac47888f5113a17bc2a3802f121a1adc4338108834f033c36988a30b6a1f8c0d383c320ee272a0d3c94305a6008400980ab0b6a1f8c06785f905ce10842f188d103d217ac0d387150fad069e3f180cf1146069c95647d7805e1f5c73d45b5914617e42e085c905a61af443b85b51286178c80189110f9e23ac44e85ef0a8e00bc38a89510416243238ac42111460b9c067847d0e2a11fc38c90ff089921de35e82d30bf2228c2e085c9080226dc4a98877084226bc9a9891305ce033c2a389db08fa1c5438c844a90ef0b4c0678953114626dc35e85f90b821724173861b003618b4010887901a223ac8bc889d201621dc4a4c7652325244e2f788ab1fe61f3c488c419082a264243cd2c912c61f3a43bc5ef173a151c0174315862a270238ac32b019d17e616985f88cc33a7c26984d913b117e648f84d313d50b9e06789590e2a0b9c4ea821512410b9e38a82e70e4e235440889b912110b9e2e487150bf20b4c4a982e709920b442f78661042a083447a8a4b021119862a389c70cc215244a7887913890b4606786bd11563fcc16847158bf20ff406787230e3e1c541da844c8e2f0ff443b4715819e1c8c38f844b0842249a2fcc0cf0e461c7c2fc897b24ea274a2fcc5f9042624f22fcc93d040e17e44a48717134517e601280130bf21c5409c89d30e2f033c391871f2382249a38ac5e7103e170c8d589d28bf3))) (q (q (ReplayFast.packedGroup 6 0x36d406d8357047a0a7c1ac8031009e1efc639865d00d21eec33d88b5117a3ffc1c683d50d820a246de8d43192a00b411388af00920fdc90a404f80d21efc6988d531aba352c10b863b005a1bbc32c84430cf222dc45c884710fe1e544578d61052e013c44b86931ab21cac30b87ff0922179c26f404f8e861e846af404b80620d6414f8db501b60d5c11e80690096350c6ae863b009a0902025c03106b20a7c6da806900960134058804f0f2a351a025c3590cb200c414f835701b636d403485a90b2e34c46a98d4b005a1bbc33c88b7117a211c1c688af00920a5c22d804b1a4203bc66f822505ae3562077c01306ae33e46da80db1a96110c6a98031053e0f5c2cb807f173a03bc542890b151e0eb49b4900900823f9222dc0691a6200b432c86ef0cf222f41c691f681631964034804d22ca3ffc45a8637009e1e846a2404f8c760902018c0b106b20a7c6da80db06ae08f40348cb3197e32bc6658cab0dde18ec0278c9f002601a4655865d0cf222dc423803100fe22d47ff8cbf0b3e165c3ca8cd106d6329c3d087ad199e180466181af0bd2328c4ef849e806301a465585a90b2e326c0188225115e331c14b82d78e5642d2058c359053e36d406d8357047a16a42cf845b0985013e16b804f0161116e1ef859f119e014c0d1827100f2352c6b68d7b00762f3c670435981b60e5c6b98359072e36d414f87ad1b8636e42cf85970c0217a40cb83c515f50a7e6da839701b60a7c6b987ad1b72370c239835984e2331214fcdb501b60a7c3d6827106b10a7e6b68471053d08f66b5859f0b2e1efc221872104790f1e906867b0cb635821acc35908ea11dc6db435781b636d475a8d6b0e420d5a14fc7ad1add099631e8da0847b1eb42a140f180d203c414f8d4081e30a7414d8cee81b70e5c6d083c705f636d403487c301e23ca401c80db1b7a19643788265047a1f5424886b90c9e36fc270845a85d3142c174426580d23ca401c8297115e211c45b863d20e9036e0348f290f861c4c1328cbf08de036c14b861726ea12446df8be5207222dc31b87951b81036e237871300d23ca401c87c301b622bc24888450d62418c3278dbf14e2116e3d68db684cb09943e1845b0c3a40a43588297092218f406d426580d20fa42d483d70b2e124a078c3c705f636d403483e90b520f5c2cb870108ce03c4132871313c2116c249c4a714e5116e29b83e907be124c22d801300760f942d2807f195201e2132c46704ca128c2568dc70b3e165c30080f323210996252865908ce18e438080690a2e336c3d084ad04ca417c12f88d71a6112b601d859f07be1d148cb88ce894b196423387010f8619f43ea8679092222dc42385ab052e1ae432784a523be3f7a252c0390b52167c2cb85a519e613843d68822894701a46a1867d19e103c66da83c708ce1c0407884a319961c4c63844a380d232ac01c87c30cb241d43ea88b70922211c2d582970d72193c66784e10f5a330a078c0f108ce2a9224fc0411ff1125617d806904f9124e01d859f07be1efc305910500a601e487f90e488b7097c178423d8f5a08f21e3c2fb072e36d403483c70c7e128c32a84931b421be422d8f290b6a00e498c445b9b4201a423384951a8a116c3d68d3a8927004c2cb85a9094a01a41f482fb07ae0b0c3e187c10cae18cc24f8d3f1b720a742498984893f087432d865d093e354c24989d689471e846da449f88ce08f43cd8dc0892b1be431f8039053a19d21e3cdbb1b9a119c3d080131b9a01a43e187c10caa374c1e386570cba18cc10e8d58878f01a46a0803909c21eb46e243978f5636d214fc29f19b50c562cf83df119d0bbe01e8055033a01e2173c8b724190a9e00985bf0baa031415383df07ae07a44568ff91fc90a9e00984e5091216fc0df85d50b5a0a9c051896505a703ec80982b3879e3f92153c5bf094d069e27e85630a3104ee00982c7058601fc82c40d387c20f4c1b040c19d7a37bc0bd8dfa80d7004c069806a804b003c88b40218042125c2498e7a80433f5424a8e82803704a494b40138026281c4bd84d880270c54010801b0026281c15983c68027008401280130ab6030409d85f70be20a9c80883e507ae01a42bf857713ca07143d187af06c604fc7f282d3072e069a169c0210182156c09d85f70be240441eb8013004a15dc153857f13ca07143d183e500d21ebc1b1813f1fca0bbc4a7413b804204ec169892f121207dc4b342d3895a04ee00d87e301ba008406085d9093e404200dc8a3140e186c2df81bf0ab6008400d801305ce242447881f911f2176480882d300f204ec48642e79146281c30d85bf037e156c01082e7125e12dc2ec90110afe228c503855b0042006c009807902762702173c8a3140e186c2df81bf0ab6008400d8013041e128c2ec901105ce01e4498813b827617f46da42e791460b9a30dc0210c36188c4a7820f1245188e010820905dd186e010890911e2081447a45f389ae17063928cb689b300844e944ad92ee07e449e447b8bae1f6206ec5970b3e1812010c91f004203743188a0688a70c1c11cc41924dd008611c8021073f0ffc192901e812b107404a4223873e41ba068c5c9196d033e1ff9026817b108446840218042088c06e881e812b0e7c8ff402f863e26f2010c4d9005e1fe406e8a07017a088c0098021015a249c20080250026) (ReplayFast.packedGroup 6 0x44aa249c013230d11e60098e9c88ef004c73744758026430a239c0131e6d11c60098c7488bf004c41c445b8026298a1f3c0131b4d0f96009875887ab004c9b443c780264d1a1d6c013215d0e5e00993e4871b004c99c438980261e021bec01326d50dee0098cf686f3004c6ad436b80261b1a1afc0130b310d66009931286af004c6e743158026456a188c013236d0b9e009837a85cb004c4b242e38026365a16bc01313250a8600983e6853f004c43e429d80261a92144c0130d9109060098776847b004c98742258026412a0d7c0130d4503be009904c81db004c86c404b80264322024c0130c65009e009802680630e94837402d9b6a00c40168241009603bc3cf86390c7a17f4339806907be1efc1f2827b0e661e4c27b87ff070e12442198db1009203b469a8d8d1a2200d40d7902d11290126339806904fe1e4c6d883e507be0e1c1eb83630b3e0bbc0d581e9044a0a2411e804881db01a41f283d706c6165c2d2851f01da0a746858d0d1a3600e41b88310853b01a40c690ab1a6235141b88c0c844b33241128d4c85132b8c5bf81f714ed09960348d931a8e0d246ea40ef809609040168673006201a41eb859f07be165c3a288cf04fe09940d281d715fa036e5aa82031549019e8048aed151e080c5a1404b81de00b4339803100d20a0c03382410b3e0f7c02581a5119d012e0778067051236d401882410b3e0f7c46780690f860fa42d483d70b3e1efc025933f0e261c7c16184bf04ca036c5e9404b80ae012c13285a907ae167c1ef85970b4a452c82e8445097a17f411842658076465a077c03104ca019c6da802d04821e7c18a847900d2361469c8dad1b623454077863684cb36d4018824100d20f5c1f2825b04ca1e7c1b142658482019c1328db500620904033879f00d216a42cf85970b4a467c11e8ae71b0a065465e42658b3e0f7c0d088ce80cf00b4339806704b60712033cdb5005a090433980670bfa0992033c3d700620f7c2228031048236d43cf806700ae0a748a580ec853b019c016863d1b6a1efc3ff82410f3e01a41f283d700620d8c02b872900d20fa41eb82c30b3e0f7c2cb829d03ae036c5de8b1f041a2f0214ec03b229647d47f2829c80cf00c4033802c851316a42cf828905ca0b8a144c0131b6a00c401682410f821f0c10e82470c660a2475a867300d21e7c1eb83df0f7e17f422287ff0e52195214ec1e911750a26121921d006209046da85a907ae167c1ef87bf0da62fb425f4259863e0c843ff42419b3a090401680311b6a01246c2863b244636b412c80390c761f0481c884708be2f942d582270a160d043b2864f1b4a0a748dd869f1ad636643998c7084b322dc995878b1b61019e33980668483157c01640efa0ca423a016cda101de09d4016423d9b5a0d246c2422586e63482058cc2317861a7c615402d9b4236d40778031005a0974058879d199d02c66578069195632e43e187c107ae0f7c1f2875306920d8c058879119a102c6009876706e20e1c4d080b0805b36846da87a91b4203bc018825d00d200b469d846d044a35140348d31009a42cc69a402d9b4203bc6da803104ba00b41af82250f220a241208dcb1b2608f46b04241805a1e4414483e507be0e1c03483d706c609046c48d5506920dc460542418482066c12c834911990a266c68dc91abe375466690bd226509669118d5e848300b46c68d4d009a44dc40a8d2a847b480441f8ccc844b36843ce8db481df368407787c100621f0c0098cb1016103be6d080311b6a01a41eb83e501de1e741b140ef9b6a00c46d087a90f221e740778225047a10d46c2423d80d234cc6b78d7d19aa35fa112c5a50b2e14641ef83d7088a30541ef83d7088a30443df8c1d0b3e0f942d2853b182e152c6e5876d1812098c9e740f18f8633b2077c7a906821e74076803d0b2e16943c880ef033a03dc8df40ef8f3a03bc13185a50b3e14fc1f283df071203c41eb844500d208f41128d3b1a3a34c433f84351de230d211ec5a50b3e14fc1f283df071236246928d4d1b260ddc2928c41186a0c3c54542258b4a167c29f83491b9234bc6af8dd5086a0dbc2928c3481e301a46b38d33069235f2077c59f0b521c6439784bc81db01a40768d351a8a0d2c68540eda14e0d241a68d1081b701a40788d3319c20a846bc40b18d06453a033c069050500c61cb8da11b6a019c01880b1072e36d43ca86391b62125403483c7116e22d44238fff1a7235448f6916106d6339c6808d290076014c0d180788163097c65e8db5016236d43ca859f07be233c02e837d01b60f7c2cf88cf0b4a1eb41e2853b15f241a40cb818b1a2d036e1ef859f119e0df401880ed071e1efc1dd83c514f62a9c542916b143d02c623b87ad1b39019e3d6855e8097167c1ef8744806335ac6da8031009218e422187ad0e66012c033846f04e211ac66140678cba19ec45b88b5108e3ffc03382711979019e01683d5115e013e166906a809709646a8404980d234e2018c3590c7200c46da80db06ae08f414f83590096013c026838f00d21eec024920d116e22d445e88471ffe0e341ea84110f2a351c64b802d044e22bc0338331100a21c41bc81870f5a372a024c3591b6a036c1ab823d053e00c402782e701620d646da80db06ae08f414f8031009e197410c88470092225a058c29f00961efc3b48c728093)) (q (ReplayFast.packedGroup 6 0x444239fc0c90186009c1ea89468e7b0a0401f827a8e7746c4832920086270c4c0f4460b834a182a39bc4ff0d891cc618e900c8e5f003c00581728e5b1fa457a44f189e2399a395c1cd22590e261d28388805f107c017472987fa213a393c46719591c8e1c9916a8bff16ec2ff40d18fca034237bc32b0ded128e2b184a28c37177c30d431b87fe0c6a111c41d0445069e2dd81a68e3f174488044ad8fde12b2168c3d705a10d5e05083568e3b4c9c6ca4719838246ba16cc41105b10a960de82a48e2b0fdc925471390ae48ba1c4c425071111e6202847888e70dac239464b8c92192a383cb11111d1c0e19592628dfb0ee4877431184420c4236dc1451fad0bde21187f105ed1406280851a8c5318a44838ac713911b1e9718022843f087c11087bf08460fb2360c42d07d9137e21684de8cf30eec01144e18b02181a26fc6e105e511de878820b03fe25021c2c5c908a50dde38392c8869b0b2439682c084370da43d38360806b2574104891c803f0f1433c40198ad2181a008c259043a004400c82210436007c36d8179078a4cb4658868d0d1e138401a8341069a11dc77d8367033a452c1c2837706e61e4492a860f1e4a3e049118f78869b087410d879d0f1a3cf47928f5b1f060dc4323803923f900d612c86db078a4cb434684e10d1e08741108633069a00d43ce8f3d1eb6137c7c1821504020dc437e88f6869b1e4430784df042a242a01ac2590c661b6c1e2932d0d1a1384658821d006a06741c58373120608544da403584b218cc36d83c5265a1a34270868f196200d43ff86c1069a1b1c4d3821512010d3610d8f571d863c7c1a689a886ef240c104894a806b09642708179006a0ddc0d287b28dfb1e1c48146db8db60eec29046db84b218cc31446c1843a088421493ce8c5318a449b89148c53084c49d45ff8ba6158c2ff42db8f7a0a1c35f82da80a31e6c40040359eb6087410d8eff1e7a3c94766805106de0d1c01a88db23f63e0c3c68f8089c3138436088fb06162462270c907139a0c344bf437784b2086c92a860f134a26fc7768bd11e490966110821b04b20f3c36d83b706c6238c31443738dfa0dcc2708ef686e70ddc1b98f328dfb3d641b98efc8def0f0433c46db84b210844ba82590846283c12c841f133e1b6c3de81bd04b2107420489a9131a0b7c4dd46db91ca174401186db127607ec50246dba4ea49dc3f18cb714111a96418923e8c530ecc99642598782263422283ef07fa100422689a9265a1a344ae8a0903761f8c10e82210ff61fc43c88a05141e4f3c2e489bb066211444cf825903ea25d20bac5bd0c51008e0ba893b002205d431980190de201e40ba86330c3a18bc36d87650022008c09f86f70ad61bf43d787970d4a030675e80c1030206346f546fd8c660f0472146f78ff60f0422687b904ea1bba378c4e90d751bbe377818f032e06646f746ef8dde389c0c68df48ddf06540c58ed28307060c377817f03163b02377c1831bea05ec70046db8c661b262ea92428307063c0cb81831bd51ae60ca817f1e091ace0cb81991c451a9610e8019004608840b7936502e518ce319891c8d470f5c7f246a18b7e458a319c1751276083c4e8434f841e080c4a643278b0618320bac91d0b061a9419381750fc628243f38a0f0a6e08244ae417582ea1a9435c891c82eb05d419386a5078a24742c1862b0c4a496482289a914121a844dd899f07e20e44198840b087a222c436820912ba16fc8278407254e27d47f28a0f0dc6041435f834f0a1a3e7214cc62b0c3a3fa420386b11d2905d619386a5078a24742c1862b0c3a1acc31986c104121ae492c86a302ea086c4d4898d1376102c1c883311eaa3c7c21e8d631aca0a6485246a38bb21f8c35146c7872226ea360c309061e2622319c327123a18cc19686a5208a1ae60fe89748d6f175491d43278d4a0f1448e85830c3a18bc3fb868d064e1ee43b286d903fa08244a046a593a218ce1e285830c3a18bc3fd925d0d4a09d43dc85d50c651ad64ae81f112e91a961e287fb0b0606e43529264862f035418b46a58022008c2dd85bf02811a8e33b895c864f160c30e80110c5e007c3fb868d0c0e4cb43dc84f3064e1d9405692ee8d430bec18786791411148610e80110032086c290932c8d271fbc4ab467f8eda18f233ecdf108d23b6233dc1811d8119e6346932c8ceb3bbc79546618baa13a42ff465b8bba448212cc25926291966008801f0152478405646578802406a31ec331278118ee039822b04f118de7568a648747005400580aa80e3176c038436586660e8c1b24633a4861d92318c42b22ad18b62eb877b0ad645d495345478856151a17ec2fd214518a62ea84e50c0917a620085bf245617a47f246238bc60b5e7fb932705ad00be1e0802e8c3714140b2853e8c174a0400791f48bd31d0426c8a2a8b6b0a2c04d80c72589166680e84b90165157e1de81b48ab7175c3fa84230fb9151e2ec9157002607a22a1c4e90c0d14de2df92c68a3f1b6c36a80488a2f48043a1883d11a61dc21b9c37306de3cea270cefd06e23bca26fc063122901be03a806f004d05863c18161265d013631c804d241e224a26cc07f0082004a25bcff7079e075a256c77d1161129e1459023079e0b0a252c7f70a8d0a9e27285d5054e4412251c5d322fd004e0098ff8893f004c37e44958026) (ReplayFast.packedGroup 6 0x1eea48ecc5d12322334559891d03fa2ea248ec90f04122d9a48bc20b16cd1d7e644891715650d3e3af834f119f127c467491999122acc48c891b83fe2ea248cc8cd15660e7c6448917842a317248ac619228513be2de85f509de1e1a489c05502ed244687584b92105243e2df890b080e09947f280150eed243694e88cc9217101c70c49098f3e06e2483c7e30d7e03f2481c87d206517e61e193410ff217e420083c3268210849a985e305ca3fdc09380731a9232640dc859500861ea48d3827e9203026c2c9838d0712040a191c32324ed22562f18b170b8a18bc8ce8895096d0abe1e184211b561fc446287dd05ca1a245a442a985520abc1f648ff8f221a2424f8cfa91fb16446a448fb8842235417248f98d1e120a46ac12701423262252c6d309da1292466cb031566235458188cd1566080c0fb8b6709262ea247bc1730e2603dc88f48f58f8241c224ac5bf092923ce20388b491e345ec0b748e38eba1d841ab48db8c920b3a46bc325074d19862bf866091ab083c62e48d3891e4cea467c78b19f523364668c8886b34ca41ac48cd9566084458148cba08a2ffa464c3bb0f7122f621187f1257122ee3f28c8a8fb31fc43ec47d78b7e160c9534537a48e16fc0df87bf0bae420c2ad87f522a214dc25887d7258616b245cc42b0c6207a40a8829c916b16fc9158fe500820e5e213839700fe455a35ac2990d69008e992900b224a04a42c9809b0712008c1ec810307190e9e20e83a7137922c63b9845e8fbb17843ee8773069d22be1de90ac91471fec0ba48978fee189244ac09d0711224e3f79042911f1fd4821488b8ff6495a442c77f0eea0122438c3ab2161196e0ad865a90cf10842ef8867012d05760ae887c8def04d443884d90ded21fe369881483db177c11e81ec90fb02740518026823701fc0d9811b0076009a43cc4fd0b86146c43bc5df09fa04d44388cd3047a1bda438c5df09fa170c0df81e71fee12dc11e83df22bd21b614380fc8c5f0314317486789b207a242fd325053d213e3fc8329238120fe0ad85730252157a41cc50502ca048c8d241e58256075458b81e49063108417241e5a5de0f4404e89970712009c1e7857d02360792411c42b053a079240fc42723c903be0779112902b1ffc03142d78802108416b48118ff21ca23ecc72906fd1f5e2f885bf235606fc3df90830962144a3eac5bf22151eee3fd86768ca715dc32947b1847a46823c3c02d0b591e0621782e48efb13248484495880e3f9c04d8fe5014212523bbc11d07191dbe2df84071fce13647f247698b263f5a3acc5d90b7e181239fc57f22a51cc61b78f408e3315fc35046f78bbe49ea363c333074244a490380268d6b0a2c1e8833905861cc402180268cf3139482b46598e1a232c96444f1942a13c232bc31910250e5e2ec839703d1192e34182291fd6192c356828f0eba0122319c3f3224d18be2f184890b8a0a7c16983df07ae07a40098fe485a706fc16985ac885333ec214936f004918ae2928f008b43009c09c813f01361682314c40703ad0be61ec82f888f71fbc23d46258b06205a311c5d509ca45b230ec61d0c462b140898af68c47042c0878b528c3b2cdc573810d184117a634a93868a8f00ec02990cd04ca4afa290c64f0d2e0122008c0110e7d147e008862289b3004426c406f802201ba24fc0110a3d1256008854685af004416b42a780220a9a249c0110bd104ee008813a8027004400944798022127a23bc011092911d6008849288e7004423c4471802211d222fc01108e50f9e0088d0487cb004423843d58022117a1e3c01107cd0eb600883e4872f00441ea438d80220f1a1c4c01107590df6008839686f700441c6437980220e221b5c01106f90d7e008837a86b300441bc435780220daa1a7c01106bd0c56008835885cf00441ab42e580220c52171c0110e310a8600882e6853f0044172429d80220b8a14dc01105410a66008829c8513004414442418022090211ec011047908960088224835f00440d740ef802203ba132c011053d03b600880ec8093004402440278022009a110c29b1e9104265488a3703e6293201ac1d103a60f3c011c59103d1007e3bd8cfa8023042401a80230442179c008801f0c51042601a822113a103f620c8ffa804700d450280fd004619e497185208023088407e82990212004212cc5bf24e1088607e82590dee0a6200fc0fd003d00d601a89d1078200d44e880fd04b20ffc226844508421fec23b891511ee07d4479421d850e4d5a084ca0513a21fac50440fd82120cac07e41098212247410e89d08213042401a929f01f90426110891d124a0d3c2df80fd0bb20994084434f844224741a7892c84cb13b407e4221a53a03f607e8a08843f15fc8b1421d842a281207ec0fd123a274410a820f140a00d449d92e30c6503f648e80fd140a0c9432b86250c3a08743178221041608440ff862b12ba24ec4ba84010cb20efc4d789b70f0e087c80d8765135227f43c489bb141e1db41324657884207fc4ba40fd923a18ac07e842112ea07dc0f8893b0d8e2572315c1c10d6903f618f891d01fa283c3fa87b1004503f64cf862b0c4a187431787c50d7e1b8c3ac80fd12ea02e40f88d070cae25723acc7fb0e52008a35ac1bf0d6916062c091628cb31014094865922491d56116934a8ea71fa455d47458ad2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e543d69140809b11bc026427b84f60a0401f807880d70a2c035442b87f210aa338c77f0ce11a5634a86650e221b8a4b6c28f1b3d0cee1a4924480d7092c19d806b07d91ad602c905286770cec12686b492d719249c74969960a1b424b3c22b24f9034e11480d32029259627e896712ca01e24b3c03d0a35259602a927a92c7176c0f48165053d25867b6846b1edd234e1f688d307f214fa4afc7c10d4e0b4244fc5930b22227a02dc05b00a60a024aec615238d169e2d388d2849f093c2a0495b87464afa4acc5b315fd08ee8c5823a92af12c42d64651a1ca01642a042c7858e194416048d38b4a4ef41f64089804e1b44044428d851a234a1bac88507f20dd2334c7a90f2219a46f2854092ab15c47eb495395321fac55c495192a21fac91e495198ce1f94632494f82ca0cfa4a6cc331862115461749418b2633921abc35712810b5e0ad930707ca0b5a4a5c4eb08f925261878947860630124a1c6892795250624484e709790fd61fa8a3e927f00fc32a448b83864a6a04fc48b013e009a49ec54515611b063df828b0d8124ee02c90509273101c7f2493786060c3c56f4935956224ce5568455154921e62b788788d5f13f47eb46a78d5e1a9c024448b8916009a498c7990a810da61b4878f06c124be1ba86b086a301a41a849238136248a496c29f125714147eb4929807a120a493c7910a810b2603482c88917012c2454923814208f248fc59501112186145831910c11d46281875090c3101c430490d91da3f5a468c5731361217e0af885e8da3026c36843858da64eda061c28b06320b02037c06f070a07d40618a3e911f057c942438591a2030e061806f03fe0a161058b1a80df01bc142838501862954142c0c30abe01be03780cf050a223c14288d181862952142c06f019e0a12447c2011531217e0aa802680df030c037837f8abe0782037c06f06fe49e442f82f71175217e061837f00de49e40ff82f70b972ecc3f28bb0882f294c0fd8a22870b07ec512406f81860e1403781e1944a07ec52a406f86fe26dc1c28ab1070a29d42b9837f07861b6c061838505ee49e452a85cb11aa3fa420b8ab910be20ec0f0806f1301217e47592cb1575078636d837f11aa030c41d889d210a2e74037c1e1013601ba36dc155023a06d20f0c8d5193218a408e85930b2a01bc1468089016a1b6c0f0455f83fe0844569406f8ae201ba215c04b07d90e160ff821101862b4c0ff8fe901862e841bf89b703fe030c5d280c303fe2df4061837f05ee49e426983c30ae623540ff8bb117660e1406885c90d3a23ac44e9085173a10ac04d806f0a0a05547eb406f804e01bc974442b864a47a21bfc0c3050a2a641008a5485af15cc2af4285842a030c0ff8b98818707042ef930b111e101c7f4828508560a2c7fb81e9018608f4050932503a218a4022859705820b241f6831d2462487a142c88f121a108414282d70fc6234442f837f11772aec427c7e515710b5e16b87d91575155e16082c50c9248ca16bc5df1fd20b5c4b885c9123e29d45588aad0aae213c45d8ab8923f26bc5124285921a10844d7888f04220a143f188d110be0dfc48ecb0d122f1f9458542858422243414289af05ee2c32142c211121a0a14447485f90be025a142c5df084207a40b28097135e213c2e480b5080e2c2c57084dd070a1afc183869d01fa0a1414f80a119320114164490d922e243448dca991233084c51246f7880e170c2b286290dee3f9248bc90d20fd217e41c885e8ea71d4c54c490d911e242c46548cd82b64cba465d30507b24c1c0ad80c5071a1ddc96e48bb81a21344392401b880e006a447d3a11006315a26bc5c901a2135c83c90849007056c2b983c5036e01cc2b9930702b6177c06288030719208e10a8b4c8fdb174426a84528fb7005c005813e8ebf178c8fc82e28e97036470f46d18142009a319c58509ed102e3b9835e879b1d2c191c0ff0a1108d61d08229066633a40699207046a0a340918026835b2acc46681ad079a24645ed82ff17fe0c341918c8a879b06b417d8ab318ba0c3c1818c8b17fe12943af431393321b44216868d0fda33ac3ed877305310b6e17d9276853b10ac145840712160a8c411829d07124cf47fb42a382a2047418941ad835a243445d41ad917624645ed88cd1566322c0d68b6705b631741518c8d1246232c1fd81bb12461afc20c82870f7a10845159259016a310c1e68331184e0ff496942a385b6317448c8bdb156606b45b388bb119a0a8c4478bfe8547023448f892325c2309c2ad876721061af43a09259028a0a8c62142db835a2d9c1048ab2835b322c45d891917b6233455992e3184e0b6c0d68493080232345d4840b123a2ffa205c41b0ba206f43de83f7050e1afc05c83cd01fa0cc43f1922918850b6e48c8bdb119a22ec9718c2707ee322c5598c5d03fa2ea492c8c4308160e443eb8c8d0fce18cc444904505b62ffa45dcab31912245c3af88cd11763224559891b124b1084490c7f925a922ee6448ab3122e1d7c55988cd12322f6c6448c8b1242323445d892513c62ffa492c5c909ba1afc1438cdd01fa1a7c05c8c771752082c44a8b66924332245598917119a19343af491f816a02e480e8ba8923b107c96949199566233448c891d123e2d9c490892383e22ea2490c3ff08424b4a48fc8cd123249a448e47bb8b06) (ReplayFast.packedGroup 6 0xd2c79192f11ef512be1988411100a12ba496c92d21312726007800b02ed2716714818b1da92636059879119f524b6232846b134d20ee41d923526d922060058138907717344e4483590761c7a19cc33902424a1a417c5cd082a1db40a689c4904f209c0ca81811c0d209e715817f1e110fce1fd92cc8737090402441ed891e07b217ec3f305f900261cd887b0011103e207888085c30cc41c882e08ffb1a2411682828feb1294641845518dd1d1641a8412868b047c0968026809b2c1c1a28aff009a1fec2c6856b0c0e13a4580845515f91c26274874489eb0c1c07e42dd8d7e0c1c32c42ab8b7e4b62026c04d0ffa48dc57f804d0ffa0aac5128b0115921fd404789d5015e13d43948afd027a2ba4267811309da3972155d25b009b2bfc3648b0b05560b7451580b50ff61ca424981ad0b9a28945808ac915d2023c2dc882b1fe6411457084190d7e01343e8898d27da275a16ec7f5160216fc10f89c685570b7424987fb0e5204f42ec8421264e1d045158a2516022c345648ae909aa420c155808f02264ecc25c8e5c85bb1fd42988b0c809b0c1c26a882b105e2174413880f05ba03d402687088feb289456981f115911d1686e8744868b2bd41a28b07253e27721a2caff068a2bd22b4c56908f90d165838345161627648228ae113b2411429b89e113be26744f289dd0d7e16fc7f3821f01421fd449685bf043e2bf45128aeb1fce022c2038fe5035a275c9b688e711d221cc413880f0e1a19cc4f380b508de03d24f3d1a123120514177805d11522ba41dd900093cb278458649df8bb2109c8ab89df03d1278680e88bf13bf1dbc4eecac9041228924edc7ef01650d1658389d916162bfc57a8adb131a2894104809115920d14586899d113621568228ae0868b16fc80e8d49080a0d12349c4ad0d250d1657a89cd203a22fc574904515ea2b6c1f98617065a2b846ba8d771cd61034143885509b243847648043068a3c8a44dc4d511350bf617e92a893b32bd456981fd14490bf665082fc92f7177c4bd49d795d61db458149d58ffa02f24e9c5d9248509062128243075e09049dd49d187a60a446a7458781221a7c2c38342939f442c30184b30a69226e22985878b0e226a4e6c30b061e285a4d3cfd308da38fa4b4c4b305e91fd626684d5143d156e5618aef02262b9229bc53715ba24dc50c4537860a0c1c50e45318fea156c2eb90830f7e06fc2df85370cee454425885308d271fbc05986930b7e25a2496c9230ad624b48d0499d961a25de58587e715e925a62f2842f0f7e407425d871c90b725a462947038bca10bc45f932723951176109845c8b67084c1038b5a8427084c42d87030b6608444a9485b90b616cc4d387e327ad216e4ce885b12ee16cc3f18e70939710049ea485b8e06216c2d9474987fa495a381c5b30fc61c0c3a4896f07961c0a4e3c4551739268e0a6814b170d1c0e2d989a713461c0c4e349c9829a1db480749c784221d4a4e2d035201d270e22a8c4c8b67084c2d949c1860a0c0c55c42358f7e08d24dfc14d1719206e477881a93770e8494945b3842216ca4d8c7d9136126e60a6814b148d16ce54c85b303f626c43ec8a54936b08245b945b3842616cc443c211153116ce2d9888692ff1084192897e8b67269c20b81ad0422268c2d989a31022105c0d68211136a1c8c54049b391563fcc4a28a8c8b6715442e485b3137217bc82289b29373134455c49b391563fcc4d98a748e07108438149b5931e2a324d9c0d11571269e10389a5842228fa4cfc7e918fd227634f8c64882f105c822899f113a2b4a4cfc201113a2bd420b889d005e267a4bfc3c11379227610981fb113901ae034806a922f2e643f48bb2913b2e6420b802f1339216e0fd85ca909f2dcc3f28b6e882f25fc17b841689331a7c268849910b64aa220bc41715fe11761088aac882f26b44d3897f109e105c04b80b5161a01bc58580d111d2218c10e8ada882f213c586884f134e245c2e4884f134e01bc4d2845d0bce2b4420b484f934e213c443c2111575213e108884f0b92084403786371572134466e8a64893316cc44e888709311176268845c9363081c51f49ad95c2084453a49a99582082c50d49a792fe0dfc21089a70e0626524d3c97f06fe108410382110e0628fa4d2ca1703fe2b2a4d1c1fb1343084452a499f83ea2b224cec1fb040e2c6a4ccca1704162afa4cacac91327082c51249918d3e2dba4c7c4012565025604a813c888f111c56944cb8996134c55242df88321ef416f470388021c0a4c6c69f15b5262e34f8b7692d31fac63e40898096022211ac4070469252e0e193e089df1f8c27745478a8e44723bbc1270eed192e1dd864a91df23bc4a5435b880e25a21a8c35b06a11cde201929880370ee400d44a5878a40f2190c32109490876180821c8cff1f0439b4415882a19fa4c4c5bf0b0122f61fe88bc8caf0a2c32b42e7857e0b9a33fc14d0cfd0dd63c183748d4b0a1c3524985812629724c1c10d18291c2e34f870a90171a7c405497f923625f61098215144925ee11e81e885fb0fcc17e497783f62e6248dcaf50422246a352c3fb03760cc4352470b86021c2a4a5c94b17e60c345da494b860e0bfc5e5491f9fee0f6c48f84b68ec3280c3b0804891df0c3c4778309177108ce11986548d1715bc345894a92eb1e543d6854092e7)) (q (ReplayFast.packedGroup 6 0x82c4114343817a4b7c54c820d104502f60d285e709a602f44db87ff068615ec30b84dd042a319226ec215179a13747ee869f0b3515ee0ea83cf025613dc172857b00ea14740dc87a50905166e10a8c52868702f42698abb157229940d2863725de022c0ea83ef136e171c1a1904526a6008c40d8a6b135629a2269c895017b134c05e9353134102f626985c7104610842f1904526a63fdc5188b411642311c59580b5061a02f2269d0450046134c0d2857d0b360f0c418812f00e606e22cdc20d037627641058a9714ba1c5453544d3834a178c4118421078620c4993800d00e60f52265c59b1fed1266097866e86f30f141ea435987e226aa0d2c7e106b206943ec837918b5069682280230fc20d6444a886b0fb206b42a481a51a7a132c10a8bcd18a631941fb80910931132e10a8bf4834b1f841ac886b035a15243ec88bf1b56179421790451a3e22540a8901d1a7a0a7c40d832d0c2e18dc0938f771e723df476481a500a21e4c3cf8e1d1eaa3f144598f7a86b3279c3f085e706b210042fc435989960d6410a8c5a89972ac41acc7e113ba279c8228359035a1f84983815b0ae6232c08dc00f024e046c01a4359a6a6132c10a835909ba134c63e892518a50d6610a85490b9216c42f788ab06b23fcc210894512422fac3928c4689974d4c4d98aad151a132c16b8145233a03143bb84a4936715242e485b1136617ba4eec9e513ba27944f387e1035a15248228abb0046319c6038be318fe108449083f70122126464949e7912a1f824f2c215157527764d78c6693570e4420747e19a26277410587e1041a277c54c47e193ba082c0dd89e1135e2acc822802313562aec53a93530fc22a324f0c20d11c527764ee882313bf411415749dd96c2208c4d789df25be277236bc6d7167d277e2a481ac93bb208c4d781ad208a2dcc5b78b330e4a28fa411c823147d1f8616f92948daf2d9c4a28b7286cb2e7414acba108aa2e92148d1e3224a4e04765900b0b2204a420283bd085a0d9436b934d02ee00ec0da80ad05220a5469b835f25ca1e4c3f0412d825a01d40dc49d993b229041068a9a93b3082c10a8b4e935b411401149ab9652082c5324761829e0b5a36ec29300910de610a8ab086cb04a420281bf066610941bc83648daf0ef450185730ef6364436e86d706be1d849bc87b4935301dc0db435d80b24dca0d2c1a5117d0b2e1ae82ca9343082c54645cf9342316a239c5c50b9e11ca3f4cc4d0fd231ca4d2cb730fd22d324d0c7e9190d1cb63968b0c93333c744d589ec80a31eb40284379a25e0de2484c7a306cd233e1fe92ba86ff008c1bf47258b8e137439291f09187186430a8788898b1efc2f084c4910f233c57a47e597621fac5cc478183fe07d451f44d78b962ec45d984d717491d3e5558a52850b0a1452a470389b206da238c9a115a5116e13683a584020da610a8a54867f0e949d4426d973207fc54c41598d121ed2068ce8d12dd02f635f886c8047008c05e80d117ce221c5fa40d1935a02f606880bd02b209b4011839f14f102f6136815901a2008c19f80bd08e20da205ec7e3017a116c1e19040817b1f8c05e8c1a867f09b40ac80d100460cfc60d847187fe1fc493f433f84da01bc0ac802301a20e7c60e8c1718be0cfc7f4904f189e3fa48278c13182a134c2a485ef26a622ac9908c0884db03441368a8088b730643f28c1c867f082c59a43118e9e0cfa136c15908b603442388311112a185c058842125aa0f0c2f38831024e01cc25281b909ee26043d4879f0f263e5c7738fd91fb63f14393826c8d8f023c0468bbe88e3056496f845b81a20da60118c1a8623082c59d421398561f94616415981a2008c60d821302b20ab62f18401115a18bc9aa4235884226f20acc9a9040e084451740d182b203443c0823482b3034411a88c3046a0344156832d02b22314217822f05c90ab669e80d0846b034445e80d10bca10bc3df81c118ae407445f9327080a4f440628417078e07443638235264a0c4422d82ad0e0611c41b487a110011b1e3898ecb0d8d219e22e8af481a30344443802301a2219c01188e384162a62433c867110f108496783b5106204b487e80731211219e5a6840503aa316c8f18c53025212944e1435991563fcc4a28c3681a3008c068835915ea221c1acc3fd076e0d64564886310ce10844de83fd0bc64d540f49327018a0f1c64c929123a2472a1acc42108ba0d644d2486788420d62431c417043b17148d5886703ad03460e385e311c6082c1038c57144e288c21080d11fee23a405a8863043a3fbc4cc49d58d7e2ae2471c1c71022315a109cc2304262ba2467c7eb1615201601d90f485af1db44a292351031008e10a897d05ae2a0401189dc8f03407421783bd0f020b941f29037115e1d7446742d7842a2a0410a897d08660ef416b89dd23c604a4892900b0b22238c7fb89d5223a20140dc8953065a206c30b863725f1238e2178aba85af25f410a84330bce1f142e487e913b20b5c0d689dd2016164480189b311c60cb440d87ff0c2e18dc7be48e3a01610140ea81ad1c420ef44ef88e313c217bc2a48ab093c3132486e49df993a4d8c18849dd842a083451f49d9842a08348f18a3e8f0310bc3ee88af025a1e024ebc895184527568f18e872249201669e8aba897f139c2ef8489053e12fa1a5cec9068e) (ReplayFast.packedGroup 6 0x34463080b9050e241a106c20d00464a7c631420d840e2e6454c8bf518a6319405c8307041a413c9778617065a36bc5e6869f1d2d08366298c5b1312270a103c02318c501be011806f0c9a49a4648415b80461fca037c02300dd03460118063152901be63187d718cd00be0118abb0a622ada011c023042a24640118215041a28fc11983a5004701bc01182071325008e03780d1004600bc1cf815a83ff4d4c546415b838e0a12068c8e300df008c0ad80d1042201bc0ff899506222d320ffc1ff1236084422382eb035a108420080230bc6147c0f48b01028a0b5c4c78aea83ff008c0179279046609b2037c0d102b601bc5a68211132a0924142406f842201bc48d844716162154108844705d6108420082ad035a0844223802306fe1c9428f889080df008c017904f1fd201bc4b881ad04260c4c11981ff00462ec45be8f4f0e49084e011802f00de06b47f4904f12e231941368f73049a1c945fa40d18426034451f41fb879e07a2068ca9901a207ec1698a2483f7034401188fb005d0346068802314aa07ec512802f136e01bc1948ab1035a0f241a1424d80460a74017421382b628fc54c8213144a0da40fd82ad08e1084e55c85c9004600bc10989b7062601bc7108aad156229d40d684d10a9217020adc15b03fe08440688b73161a08cc5d9406b8516109447a8289063a0a2c21288f50aaa0934035829905850c4e01180cf005d0c4693c802e85d726bc1ea42d3855a0da2124c023073e00ba0adcabb01a303440ad89e11045056e0ad8249046625f2148c309061e2dd2124c3a502b7034401182490bba01bc0ad802f0b8a25bc21788bf203a4c9c00f816510fa12e4849424981a21784124842f0466407499380c5052203bc43380a30c5d0a4606882491a7a407445f8233085e17840df87bf10ce17147f48489098a18bc169871d0a124b040518429122a12aa124c0d104d908ce011835f005d084e0118fe9005d082e1058aaf06122f62105c30f061629820f0c9cd14460c2456c415b8046105c037802e81a3034410881e1136203469df80d10fb2008c017899481a31fc421189cb004600bc12440238426082c4a8820b01a2084c0ad87e300461f92105c45b01a2084c0ad89ad122d03460ff80d10426254a068c1ff01a2084c3a940d183fe084c068820b06260c440ed87e3175604a445791090d3222c2068c20b03b6084c60f8bab12de03448928291201636bc367931081a30344109c21327321f8c11982eb0e52172a175d399046607fc45d4233917a084e119939902b61f8c1098b85004702cc3708022846707fc105ca8102b708cc0ad89510416056c11988bb04222472105c15b04661f8c45d83c3041641dc0ff85ca8417056c119884f041622ea0adc2332732056c3a982110e59056e9cc82330ea607fc48b82eb02b60d7e1af811d0eee0d2c00a86d086bf242c17283d9080e07444808fe482b708cc9cc875303fe245c17581e50b9e22540ad868d08aa1fa427584868697178c093811d0eee0a7c48f41e5878a07542be812b03ca4bbc1e781b9223a132c07342eb84664e643a9820b13490a8e5918bc682b7267c629411ba60e232c0ad811a84670d2c22d87bf06821f8c2f389530bd617b410a81ff0422082c3f2888709e2179440080b3085e480c80e889505461dcc90e82eb10b6185c29b889d082223bc23b835f0d1208cc1e2939088233ddc3198f7085470704203932712160a8c215434b8fc6410c2af87e303c220043b392030bca1f640e082f70f7e06b42e3856721020d2c2a88207167e2ccc1988411029a0e4c31e854f10ea2d844508d570d89159e51f82071449157e4ef81e183c20a14326855e83c30a1432681e088b70f2c22d4555863a408a22dcd3d08b5153e94788188673272419c4537979a1fac5f044f1969a1fac5b744dd829626fa26bc55b1306134e085810f168d12664e18c5a892f115462d4345803a0ee41a2873688eb21a421a873888e7217c1a7445d8dca14da0fac1f515690fce525847287ab100443142a980d20aa2120c61904810876200821c86ff2564026431186820dfa080c10106210da60bc845c869705e42d94201925204fa032c4f11e5100be100802f136e0f52017c34b03fe00bc0328ba486972ac4017c8a500ca0da410092df005d0d0e52a8abb0ec22a32017c06504020f5432685b1068607fc55d8ab9069600bc53a434380ca0f54100864d173a00bc1a141f58e9e07fc0fa8a3c87ab0194142c78105090de638181b886d315545ce434f87864a321a5c5c90be62e72100c20100ca09b2100c20100ca0da21a1c4d716f90ce607b814083873f6424b8e7c834b054c19c40cb8a4a06b205ed23f10b20fca03ac1410386459a032c075208a0abc032407580ca34f405e81a500ea2604032901d0196031411284a485c70d2c7aa40758bce069403280bd208a206c196842f0bca01d4095857b203a4c9c9778f75018a447433787a107a901d60d28065017a4114196881b0c2e196c0d6857d015e10bc2f382e505c63db47b8854f0c6e28d403a8ddc85c710bc172901d09ee12e49998474817b069403281c10bca19fc217834f085e12641724065834a02f40d6856709fa0192073c57d01cd02f605e81a506864bbc9c081d507a2265c1eb83cf0b860b8c006803b06f10d0e44a80bd86864b7c05e43438686))) (q (q (ReplayFast.packedGroup 6 0x6b42b982150c1a093210ac035035a1de412685bf01e601bc08d8989042a2e72126c11b040d01be01a81ad260e01bc982411b806a06b42b9824d0c1a262408d8779173a07f414a424d806a06b42b9811b0497008c3a6424980462eb2119c0231921084e0118bde841b24b42378469134d075604088d281e700d40d6857301c20f0c36d927911aa3fa44328325111e1fec09586d11932234427b81a501e606746ee40f389ee15cc4d7834f04de07540798b9d01d239ec2358e7c83ab008c5ce896109b6133c63c41b38046300c5d68c8f19221fb463d4155823a05540d9412b880e012c36882c081c300d40d68573121603840ea85d30b7e0994301815f02561e5494141d58046038401a81ad03aa1dec0d28815063a0df448585730b6a08343ca8799277108360118035035a217c36d82a1034a21fc48641d5806a06b4070890b025716d410940e186be00d40d680e10f061dec218823306fa1dd43bf890b080e15cc0df845f025641f41fc820d03aa4fc2106d07d21120832095c3c5121600d40d6828d10be03843c18573036a06dc036812a846700d40d680e10ef6101c0df82330b7e099400b837521da057c2b985db0c063f5c3ca85a327e2131a119c023102a0692070c023006a06b446682330ae619447f380e0846700d40d6890b051a084e42f932e841b4394164842a83cb008c63741d58d121e543c793af055219520e6c023180104ae20381bf024e047409585a9085504ae093811d011103364e08a74806b00d406680e7080a409a073c0cd25c60792066c035041a4b5c06680e7006a0734822812a839b0334540412b83fa2e12073cc1b019b083401a92d7041a160c2df9289041a499c10685830c1a0f1410687e3019a160c01a852301ce0754822812b039a08cc109824903fa2e32124c1fd05220d62119cc4d042b125c629412b82564bbc9c08214839b00d410690450399085688f81b51d9605da108c5d91171039e106826500da08341328583036e017402c814503aa16fc01a828b092a1f8c06687d706320a04178835d0ce6102435e82110efa039c2e687cf11ce23a4439880f273a311c5288a8c84272a341708a5484230834827858315322024626854b18b507564c4820c82bb0c649cb40cd841a033493340e7957607f45d940cd876200d4212820d0b061f8c10885cd019a04ac0ae904f03aa4bbc0da81b907a2051488e80e709f223b412186bd070e1d9c3e488e7101a14ba066c20d0fc6262401680cc8423083492c81cd8fae2ecc63381fd1575033601a820d076208442c1860d0b7e42442ea8523019a185c14981cc8423447c9158507024e047410841cd841a16fc01a89d1076210942c18523037e3b2c10981b9024e073483d88f524d5084e01d907b04821f7a066c5d5084a16fc0df84070516099447a83ed002e092c066850912ae0be2108c02707a24a8a106c1e513c600d20f2c023006a081c55b81fd27d100d60f292e3006a2f9c0f29269041a07943eb85bf25c600d41088625112e243c616910717861f8c615858713ad084610681e525c600d45c281fd183508360f292e3006a2a020f2c1e50046292c8f181290fea31ea0f2c023006a30a2070cbad01c2081a0dec023185103860fe8ab680df0f3c6a4403580de00d40709259092616fc31287d7112e243c5f58bf50fc6301c40d835881c3008c6018035837a01bc01a9259092616fc31285830fae225c3f190cf099207944878895060603842e68359188e2f144058c3c81c3324c5f18c4918fe02441c880e083cb319c63285cd08a6079444a8c5283cb22741af8bcc81c31a7c17e403580de225401181bd00de0834108830319220d7c5ef87bd0a4631ec0489353188a0e443b683590fc60f14070834b19c600d40a284ae81c3008c0f28433102a1a341e28c9117be4d4c62283910f7a038488e807f0eee12944348c6e81c30e441a0919d028a12bc67e8d8f01c203644618d87196a08ec275803b23e9084601181bd00de083444a8c7b1a7a008c6d58c45072222fc0a28303081a0fc40318c8f0fc6135421e8889111a21bc40788a90ece33ec35e870b06be2f7a106c023041a318c64889b70842249464192d5191e1f8c1af8bdf0b6e225463d420d8046193463141bd94ea01bc0d285bf112e06f40d285bf00de496431287d7151a27043f18359157506f603781a509262a620d2c023156d0576095911f0afa0ec40d2815d036903f62bc926480df01bc94f81bc80df008c07e806e837b01bc0de8a7503fa2df20dec06f07e227040de820d042207f45d887e70b060d645c683b11ffa09945bb85870425084603781bd04221f5c5d942138c1a2e82108c20d03fa01ba106c06f037a270452a8ab90fae2aec3f383590b062a341d88ffd04ca2994152860d1d5906f601180fd8e9a2ada037c02301fa0834037925b180501be03780fd041a496c0118401156e2eb405c81bd24f22f7c3fc9229188a0b7c3a2420d841a08440ba80fd0ff60846011820d1fd201bc2e68ab7191e2eb46018bdf00c602e435f82870fc613d2106c0fd24d2008c07e806f0b9a31ec55b8c8f175a300c03186bf060e135420d80b90fc63fd48128c4511ae4f4a07ec06f0b9a08347f48211040e13cc5e681750fc62fd41438a9905fe2e6405c80fd0d7a12242ea84bc84233fa4193802310362e5454a8bf11792) (ReplayFast.packedGroup 6 0x12cc4c383910d1a11c40f243f3900604cc1af93db12f50d7e188856510ed0d5e35483568623069440190f685fb49046154231811e0244594413382660bdc099842f1006177c10381a5041e08c42148022839f1ef41194133834a04cc401802921ed04ce40185df038206942278839097a04cc1bd829f02d208f47fb83f3091e247c1ef8023039e083c2d6853506be461447682fd09d64afc38d8999062112f6401844f0d9a12be2e284aba1a6008a252ca8f15221154549437d928a1afc47040d186be1b941be80d086bf0d7c372839087430e84536433788060cdc3ae8362892f1fbc3ee44938b2647aa243c7430c2511e63f38b7288ef18ac7c74475879e43ca238c72712f211a471942b7856e24ba231c5952359053e2ca91a281fb117c01181db03ea4b8c231874925c24b3c55c841f03e22cc46238b7101fa2d942c684e91746271c63e40fd8ba22ae405c81db029e1db4209883709d220345ce90a101fa2e8a231c45f004607d49718ab903fa07c45a5445f83ee2ae222dc7ef0bae48ea223cc2b021e2d7a222c4011115110e27e8505027d10f60fa87fb18c910b670b846d1ebd10ae3f1924c88534c9c1f9441b8b061ee220bc4b30e3910463fd8728881724445154409820216b207ec5bb01f90fc6221815a87930d841c1c1f104910bfe18f828d03430fc41e48383064a0cac18f8b7d114600a459982ff08421d0453a8bf90c2e02bc26a869f1cfe080c57089af035a068474189d317fa152c2748bf6834317f40d08579257a39845fe811317cd0fc618f8a7503e207dc599926915c10f26192831f17750f1e7308e7303263a0a1dfc6150c3d0e0e195831f18090bfe53a8b33011a2eea16ecbe319261a7c63f42c993162e82156cb2713222d6211ac14b029a2e2a111cacd06be07e4164421d8fe2056a014c029092606920b3c30705fe0b7204bcec903163872014c97f084200a404b896302ce080601e803b1931059e0b383c10469059e014849302ce087404b842112c626bc011844306560e1430b82010082088c2b788f8844713dc075806103c903ae6f080eb1c81059e20084210926018c0b1c32b089500a60d6803500524fbc42b897f02c6100415685e30e260efc0e84163805206b401a842108021cbc45691a911fa07a2014c42123ca06b401a816302ce401c0d6803502c6059c4818023092600a464c86d1223a0eac4c783850c2e08064e28195031a37da014c42108020eac22487f911ae00a426c8167035a00d40b189030046124c100805f032a37640d24201892606b40b18167120611e426c8401005210842248617070a111401a802304020694075829f007a3782100cf971c82066401e8fd504b643a43c982228053059c23c81ad006a058c48180230926235c4c783850c2e13dc062829f0972118c1e38029007a01140ad83ab0d1e09fc10083830f3e3f141e483d51ca238a47088e4f0cbe1cea1eac1951f150f2672981951f3d0efe2109355002607a211cc5cd04710ee61c286171ee10e961b98334873f0f44975437f83260dfa1cdd061069500061b887430a2e1dc40009154809b124c14c4023804601321c8c0231029018e0118062870b008c9e9437f804615821bec023207d0dd60118ace86d7008c56b436980462eda1b0c02316d50d7e0118a9486bb008c554434b804615721a1c02318750cd60118c448653008c5cf432780462e2218ec02317050c4e0118af08623008c62542fd8046318217cc02316110bae0118b0685c3008c57d42df80462f5216ec02317b90b5e0118b5685a7008c51d42c980462882160c02317e10aee0118bae845b008c550422b969a023c629404380864edc18c8385045619944b591c9057508ae02193b706320e14154822b057a08b41e8824305820ebc14042c18486109413583870cd60aee149839a84570c64460413b94ae2c741048b9a8087010c055c425080e0a2c0df88f506324edc12183af12860daa021c24300860aec18c865700d60ebc13c406b80fe4e92021c65700fe0c64145813b00d60b0c02180aa80d71a74355802b00d504ee18c93b70cae090c145807f07464ecc86693a5027608ac8ac864904f90aa614593c720190a965cc829d80462a6463181f703e22bd45a682998b7e402c13242958f821f0c02442918fae1a4a08fc7ef023e0a262169210823f102c97340cf879e479a04fc0230b11016e1ff8325073e0efc823913b10ca033c1ec83db00b608a477d86fd06c23fac144811f24f21e749b0926d013e2572146c023180507d60118c8e80b749e406790470846219489d839f064a006c14681f5060e0a5435f829100b60a7414c874b1d310a76011801b073e033c146904708460a5443287e3077e0c9414093970ce62e7426d82dd17590a661df866d20aa017494281b10afa1d6a02dc05b21ca377425c8e1f01ca39b202dc3bf00b601643d492848523008c00d839f019e0a3493c81f5208e108c14a8865060e1f8c20483bf064a01dc5ce84db052247a434e926f0ba22eb214ac023175e07c45b64291a4f2006c1cf81f500da033c146832521ca008c183934f1d210a360118b2e85134054872879d00b5006e07980350772006c09481ad066a4494485809b0da2217c03681b0850b11d45ce426d806a06b42b9826d04ca18344c48aad154a1de422a8ab084db008c55b8265806a)) (q (ReplayFast.packedGroup 6 0x113e0ba8022888f083c552440584d247321f9ca2f04622ce21aec6c714b50d5e2ce860282d305a459240e1a5c603821aac1f9040a28a215ac2b5218d016e02d81a4860302e41244287850e0c04909422384520cda0f5c5bf223e3f9495f805303d5046e0fa822305d6069496f82070236027a1a8c81107910246118809105bd088e111833d840e083c0d2422384460924014817921ee0692111c1f5067a4f7c111433d867a088e0bc81db04450cf63fc81f4865f0cbc37e8830862b113c435870686230af401142d782fe062c75f42d3827a144c91c42bd827a1bba15bc751067a05ba151c20f05d507b601a883f03590246048835d01260b4a048c091011a0b5a0b4c29702d2297c0468b5083a700b40accab9001b2a643f38aba8003007c0e993110bbe131c0ac800d00020f3c1ec88030c4646740f6856b249a25cc8a0878b034e4e0c09e84aa847b29ac1028a2c83db48ac4918d4e83a7007c2b581d283c705ec76b41d383a6007c00081e31006188c7eb859324ca25d425541d3803e000438481e302b210841e7803d008248ac0e985411fae164c93287e307e6183c4cc41d38ad6007a0acc159003e177c263848f0f610566000801f03c60a7c282856b1fad000600089630002177c0f684c6812f08c4151808d1689002e26b84d31669000600f8311001641140e0801f00020f5c2ef81e922ae12cc11e84ed0e12111c401862302b2074c15b876f0c2e025a15bc01f0e120fca0e9c02300520ff41ff813d0c3a185c0e9820316a9074e057863714be39820acc1d30382007c00083d70bbe07a48ab84b3047a13b422383d31006188c0ac802907fa0ffc30b8d8109da185c09e8023056e4f9c0248689127e266215bc7fb038a1e3c18a41598bbe07a40ac8803003e188c38482ef00164afc88f84ba82b3002c0e0801f00020f5c2ef81e922ae12cc11e87091006188c0ac81c50d8626643cc835682b3070400f800107ae177c0f49157096608f40ac879d13310566985800b208a074c82a81c1003e00041eb85df03d2455c259823d09da0f4c1e886230bf616b49f3853902b2012434d89990c2e0adc15e87ab04f10566244815883a7070400f800107ae177c0f49157096608f42768709208a111c00588030c460d5444f85ad06a214e43fd895d012e1a0c33881d30f69025e01183f3080a1dbc40d832d012e452425e8e1d032e3dda25ecc7118d61a7c5e94097a23e151c04b80b1097a043c63644bd9bda065c76343558382007c00083d70bbe07a48ab84b3047a227c223801f0c4618540e0800107ae177c0f49157096608f41e9880300461d1c16583550629111e00083d7003e07041d9915709661902000c01f0002455a1c0cc2b0216111a0b5c16b1ca21bb472a416b8dce1bd472b41698462297a000c01f070248640008623100603140b5816927aa12ee0118429885612ea1f0ca93040a28e20b4c1c1003e0fa425983b30c4603140b58165053e15ac0b4880307c10fce5528c4d04122d521f0c7fb09d2188c1f087fb09d2188c01182ef257e12ac13883f3085212ee54c84af840a28fa255c315004510ae107820316990f861f08067004610ac37784898f562662215c13d13321e743d59382885303a47af818f1d890fce72d818f1ce90ece2dd90e287030c4400f435f928e31621a9c307061e2fba000c0011d6a007c274802d0b2e10aa000c01f0c46455c2ef81e9018a05ac00081c107da0d4c2ca90dd0bf608f422481c507660e021a9c01f0c46455c2ef81e9018a05ac00087fb06a3007c2ef81c1139d05ae2df876f1a9d000600f8311003e455c2ef81e902d61c24993930b208a07041f688030c46008c29184b3047a0d7c29d81c50b4e0c541a8835322921ed433486b31f6a3e1c0ca8e0f032a3854725866300010d7e0e0801f0bbe07a48ab84b3047a05ac38493271006188c29c85ad0bf6019c1abc023062a452430886b31f0e10e45a6820315310c5618a818d031e3e1a18acedb03323b3a0b5c1c102d60fb2188d0dd25f508f62fb853483a7007c2ef81c104c2097c2388999096617dc299416b803e177c0f4856b27ce0eec0b541c5a2ea180a0c3c1871e1e3e1c0c28e30830f071478081871c4507160c4819b1bf906be26784db18f905ae0b5894e803f06941888029100612ac00f83110bbe070424485c509ce074c3f181c50b5a06bc28183570e69071618885c50912007c0e285df0b4a417404e80a3047a252c25f41af803e1b2c27383110b8a12242ef81c1035e16b20e9c01f09ce0c442e284890d16177c0e0802d1d1616b436581af8a0606bc4a0401f862200a40d288030bbe07041c887bf085e081c00f81d306be12242e2848b0a6a0c549d580a32125074e1888029034a0e443bd854102d2186c0e285df0a76164c1f9887d03a50fce1888029034a081c401835f841e008a0e2c803034a04cc1af81c5079e0c442ef83f30052079c25588ad0c5d0fce1e793db005208f445684aa838b0c4401481a50bbe0fcc01e81c508521a2c24193e700c61a1c3ff849f131910a60f281c507e600f44cc81c50852069403183110052177c9f388ff072110a60e283f3007a1a344cc41c587e600f41888029034a15bc21487bf03ca0e440e286810d0a0a52214c5df1fee0c4401481a5100612bc2b783f3007a0c4401481a50bbe07040f485350976) (ReplayFast.packedGroup 6 0x144c9ed44d19c5e07b47d1446f88de13422aac7e30bf61e1a2a9c6630cbe3d122a8c4691c69153e0b48c768a972e4c0a48c348a931ebc48445438fce2eca29ec4691c7914e60338e3a8a6f38d40f68fb085970b2c3b242ad855a2ca434f8b5a82172d840858535984a043459d4533879e41ba297c7fb0e91063e0c6818f02f63c12018c783006114b619588708a5711ac7dd452585ca0baa28fc5bd102d146e58682eb0fde113a22ec45d157224dc57942418ec62322008c319002102960118fe9212d00461d786570482090c00880a50e7a1a0c35343f39ec211ac7af430d879e44fa0f0c3f303c228741868ad4884b1094145934481c7140c07185179f563e8c2928f0c8a073aac74485251d4d13d61a38ee889e32d1c0b48b4488e33a9c2358ea888bf010430690cc887b39dc1c8c46b1ce90b6e96880db85b60e440fa830d01b50b6e16d839082371b9408d4391840e0c3c08d433782520e4201ac03503590b0623881fd09e108be8f1824a845300ec01f839e839b117c2684167809a4a740b3404d82ce073417d90451036200c0d6804d117e054492c88c5203a0a7c1e2863a809b41144a4804d04520c1c21e4229a08a07345fa4157860e2fd2026c523208a073440d8167009a0bec92c85d90b060f14160862506ae08a42018337068a16f427a87b70d06192c2ab86950746055c82a822f06f513d69c5922486d32d2c1838b2c858318942de858306ae1b6492c85d9078a0b04461823b0d1e1a0c3c486270c421ac40ab91a103d206dc2a380ce85830f1431285bd0b060d5c36c92590bb21edc3d986830d121d9431386210d62055c8d081e9036a031489c80ce82af055c0a89055098e18ec14f41cda5a2059e82282c102ce016c0e642c185f649dc1468303040d0a36822828c839b07340fa83070581059e0fa8167061a0da2144c7ef051113c61048b1888ef07b470b43f78d1e11f2198cb1303fa28da143c33107ee0a1a09cc4771f0d04ae01e80f700aa0674095813889cf15dc2dd84fd0a3513860128f9511e10be617c81f70575136e274856889b313a427044d787fe48a2242d16309d245e2237c45f090a293a22fc1f108dd0426084820908bd134e22f81fd162513465a38b1503fa28e2267c5d30a7a25d42c98602899b3ed41288fa886af16541ab446f84122e42033c46f00cd11ae235806688b3116403344cb899e019a262c4db00cd11a6234806688cf119c033445788ae019a25fc55300cd12f62a58066895700a412442b58cba0ad2115c22b15310f2e005855a843b0f2c10e41d38f7e074a136c43304d90fbe0bc83ee89431c448e44345802e0d12120c62704810f3629c83cc85c70d0417143e7852a0f9a232c17b031a3c0a216c5bf223e00f446e4315802e220217bc02522050996216806684a3119403341298c5a007c0d282f7062a069409482f704ca0942236cfe9004507b62368066825318b417b8129034a128436685c5040e07f4107802303da0922099c2290c2d04a617b862d025204cc12841298c5a0bdc09484a1862a0692127c24f04f112262ac8066890b28e40f98a92890329040f98a9a88e32d2c0f88b9688bf2e3c0f88b4488ab08240fe8b1a81973f347da8f130a82032a20ac5770bee17c49044413868e30aa1dacef91ebe14947b443939e223ebc2928fbe86ff38c40ca8f8686ef00a4155844502e107162e981c486a31fec2b5854281fb491c0d6835106ee04dc07e86bf1fea20ec05c8ab081fb0d443fd817901fa02e492d8ab886ef0ddc1a881ad0ff60dfc35f925b18550dfe7fa883b01721adc53f437786a206b4198839311b207dc92d89d486a31fec20092ab03ee0d440d687fb14ce20bc35b8a6e86a30bfc930406180c2019a07ec1ad082620dc1728873082a16fc88582e524b60d4407e8c2a86a313cc22f42e59146008a164c2c91761092e172912502521b341a8824b076a115423889bd05fe0b346d783770e421ccc8be437785ca04a430b8385224a0d4412583b508e226f417f82cd1b5e07d412480b91d0a3a8c17d84550fc600d40d688bd0ae608cc75d86bf06fe0dda238c2e5049611543f183510846107c23881b3870a06ca238d2df049511561da844d0656018a125c2e506a2092c1034351806a04cc0d642e5813e0f241da842106a2161409682e4888f03141c44351813e0d440d7c067012202bc30b838509ee06bc73f43f383c22bca1aec35d07e50fbe0df81c106ab2af41aa8a4903de28ca17ec1b90dde008a106c20d00cd0b86266806685b319f403342d58fc6056a005c17900150abe7fb81e90e3a0abc26c86a2855f215c39780a8845b1cbc84d420da5fa3e120f2c485041a019a0e5c48108e2019a0d0c99900cd05a622a806681cf14b42c5852a81b7016c109406780ce036c0738b5502d20b84101822c81b705a43fd844f01ce036a0b4c1e521d613b45ce89af03ca111c93a81ad01ce0f0c90d83ff0b0612842de8169145602d43a0814524b230e42d783ef0e520bec5aa81bb208a0abc4188c73256a01cc0d084190eda17340dc8105039620ac7f9885d10de1f4416c86bf05aa0bf2223c7fb03c90efe1df89150f110a9e27e915c81cf019c0148b9c80cf31345ce80e7100610cc033844703ca0a9c5ce40e7973a079421980e700ce2a9410782a7854e008a073c433035a039c5aa82091549)))) (q (q (q (ReplayFast.packedGroup 6 0x111407a40e581ca17f412640f5835a05c407a89bf0ff6382a07ac325008203d2093c32b010a022c04e811d064a0b940d684bf245a14c4009840100521f8c92b837707822e34093817527c5049e4df8dfb1c020554093816d077e381437a8bb082db4cd45d941558f2e097470483711bf1049e4df8e02823b0aac04240f5a7c6497c33c40eb9c16060471640e58302389204ec0850afe1a84042408ba4d20216195802905b6056c0fa8441064a0c041cb803502c20214262808a810b08bc01a89b7002610040df857100ee14b40aa8fe302be049c30b838510be331c6f480850b4e0fb41fc911481170c941cb822f136e00a418082ff059a0cac00984010116057c30b838509ee3acc7208daf033a3262045c397006a0c94195808b01ca40cc58b91bd013a0474013806d069d039630b838509ee3c62045c32b072e00d40b08029064a0c0425582db05f6004c0ef80e501ea022c81983350c2e0e1427b80eb1f2e096c1b78f4c81cb0bfc19581f505aa20947f98cb70c9a08ca06cc7f10465004e0cf80290492004c01a81f70a49004e0cf80130ae615bc0b64071a3c6016c1254013833e004c0fb84aa802701c405a8013033e017c014850300460dd41d38fe90656036417f40718026067c02f802900e2140c01183751fd20e9c19582ff060203660ad82d503ea1fc417c40718026067c1d382db01b1004e0cf80e503aa004c038816d80c20baa009c0e503aa40cc04e8401115a46f40cf801305d6017c030853d09c624c40f240e5880200a41bc816d01ca0ee46a485931fae446449d8c5481cb05b40cf80e506f2008c03084eb02b6017c1f88197005224ec0c143f1833e008c03084eb02b625d429e41838046100401481bf05fa3f940c1843f0b2e1ad492743b98a8a008a0b6c19f06f2008c01482ff05b60b3429e816d01b10de607285db033e017c2008029037e26dc06d805b0496055496f815b09ee0e1430b8f6306020b6c2208fe3036e049c42f848f06f2075c18b85930b2e02144cd911486f30de40408d030b4e4882072c19f00be00a41f8847301b6016c1c2861708fe15ec1dc82ff06020394166888f1d66439473f447380be008c23f806087e3017c96f802322e2018216dc32b07e10756819809d080222b402f8472833f017c92385bf0af20b94933803524e217f428182db087e067c01a85bf24e2499c2fa85fd0fc6491c08e92e301e648b420081bf0c1a16046a7802d03a90b6e2bc82e500be00d42df927124ce17f428182db0bea48b4923804101e641ec9718401037e06dc42f80810b0215542d3844104c915e603086bb09d201822a2c05f032f065c40440d9832e03640ca8ea08a7b065c35c4503806a0ea489a436b876a037c28142f9860e0be40fb85d10d7e21b41b5430186020bfa0afd033237a22b404e80f721d2009c0af8034839b0a640e6452d8ae226a2066c9490199134e62987e718fd055e4a4815718c90b86170857b15710b061608ab888ef05a420dcaad06c70424269431381c2206c189433387223a0216cc53d1f5902f60d286c9017909a61d587fb07fa1d8c19987170af209a41b140bd817a2a3416c81a50ff62ab40d28ab109b205a216cc41b05b2071c09e893d034a1fec92b83ff015e18dc30b80931cc1106e23b80bd15190b6605e852d151902f60d287fb0d6e2ac40d287fb017a106c01140bd834a0b645158411017a1fec5408abb105e2acc2b58607084712e400042d985b206943fd841b89b224ca205c3c3034a460492e85830ff6106c13a86f110ca18dc30b853685b3008c0f78a54817b0db40e388bd017a108c52a850b034a420c51587410816151409e812909721cfc46f82d8884702f40d28ab113a6295205ec1a5017a116c55840bd917a108c0d28aad150207bc011925d07864b4c8c083ff1572299405e82fe8aa3200c011426da5c609b2297cf91004612760ca818d030238f477182ef1e2d0d0e8ec914a81272ab451f809314c90ca6194809f06850cf62df916306270fcc7af8313004609dc7a8819303123b141778ef8862703cc2df92890baa180c30b87fb1ec60a6431b40f3a5c603ca151c20709d213940b48c52849b0604713409f813e056c12687ff034a4d4c12687c521a6146a126c1a500520d8410193530a49027e296824d013e0692126c1a5049a0a8c19e83128547069412682a287ab3d4421c8f6a82d7072c2f885f70b5a12c424688270d623c440b586e707a912162428f7f0e1104de09b81a488ef14bc0d241378c2e18dc07ec52b0bfa15f2017c02f034a4b8c0119247026e00a41fe847705561fec92b8a8901fa293a23bc3fd034a4b8c011802f093a11dc0b4449d834a00a452682ab0ff6495c07e8a8688ef1c640d242bb8fe20aea1cbc4ab03ee0baa159c4771c350abe7a887ad0f2a0ed20b2c5511f4d028e2df85d9014621f424e839701ee059415982ae8b0f080c1078b44842301cc10845859cc63a0c0c48e728afb3eec2338fa68a5714ac7d8457b898a132c63e45798aee1ee2289c5d5245a19dc95783df0a2515a615681f10591159e0118195031a38bc76c803d24bd15960f68f8687a728fc52a81f315310bce13a826307a60f3c17984b9061915863758fca8abf0f3c928455b8ab63ed2230c03908c115760f68e3c8ab707b471c455996f207c45964513808213942ea907b015a) (ReplayFast.packedGroup 6 0x15fc01680a125724ac400992e30b2e3f94091856b01c615fc06e40e38026167c1ef88b503d24c9c0b940dd805a1efc0e980d983ee0342050c0130f7e0b9406c4041802615dc009857f002615ac009859703ae00b42cf83df1fca01042fe926721d207a43ed93dd27b606b405082e524ae112422587af1982021419589b915723c4437a8d2c8143004c01687bf014203660118b0d09e625da050ccbd02fe34a2048c013005a1f8c06e408b8c06458c2aa40898c92193c3da401f803e0c84009401f80263f9c05082470486022400f808b01c61e2431388c3080e029c06c809104aa12d2071c013080e16fc0df87bf0bae10243604091802603cc0538023092a090c0b885bf030e09843ca809081b3004c05082450da2022400f831910c203cc20385bf0f2e15fc3cd80790ffa072c08f8fe501f6038a045c013092a028412180f3011205c400f84070b7e168c2ce809d014e008c045934b0eaa094c08f8255030e1e4c07186048117004c34b889311861ac2044c013003e0284123824506322184203828b0ad61dd4044808b01b203b480682c70d4e45a2076c01310c20284122801f0ad6022404580d9048603cc20384950b7e03b49a5825326fa004c07980a7013503b6009856b0d2e221434480628117091c18c82d112be03c400980690ba616fc045828281b3004c2e980f3080e16fc0df85ad0916110c36881d88113004c122886101e6098c03c84850025007e00f809d002615ac2e980a1048a090c0798407092a16fc368850526fa14fa00fc01305120284122824310c243440798495035a05c404480d9003e15fc03c8fe90046038c09381cb0f520b62071c01301e60c6443080a1048a15fc03c8fe900461ff41238295092a090c0b890d1035a101c2df81bf0be217f47f285a10b5a03e424680ed050a038c4d1816b1571007e00980d9092a028412180f302e2007c7f4809b830e008a00fc0d901420914203826304aa1ed4061934b0c9e026c05386b10c4e007c9c940d980261254050824301e605c414490d1080e097c12982610186029c0118063035a1eb4071815901ab26e478b408980260284121824510c2101c14585bf037e168c2d2810107da0bb4873808881574a2c00940a18236055406c80f5030e004c20385bf03ae028405580f30ba6036430180f502aa046c37790e922fe1e4406a40ab9fd2004c24a80ab01e605c40d6815501b203d4011815b002603cc0118495015643440d689b9041e268a0adc53d1c02057425f415581b203d400985bf24ca04fe3d5806281b3004c07a80f3080e16fc0df80d90be2075c7f280a10aee04fc07d80f902aa1ebc18c827d00d216b4258896882ab0c6406a827901da0afc14940d980260c6407985770afe03643ed811d0f521eb413d412782b203440938061029637fa093c57b02b104763ea801281eb004c077857f01e9046e00980f308d903d6009886101de03cc20385bf00f23f94009801710c203cc2bb813e81df004c0798407037e1754077838f10c20c64190811b24be01e417a80170dbe19e4154811d05ce036407a813f2316220c27f84b10aa9047613784a12695046e350801281df004c079886101de015403c84e907ed03be00980ef10c203cc7eb844301b103d63aa86dc81df004c24a80ab01e605c40d6828b0632137c43084070b7e03bc13582770642030c9a580a700460cf407a915911860e4c06d8f7f24bd036e00980db09d212fc1b589b91e1d03d600982f522c6497a077c01310c203cc05580ef0d42497a077c013035a125407981710cf2008c26e8f0081c7083c0fb8b8701a22e6c3918b8081b7038c28b87011571036600984072515035618c828081a32e642a18bb0813f15ec1708aac813b3f9c009409183421984009408b8f2a180a038c21f0027004c0d240638906068202dc2170c8a121c90040138236004a00fc0ef00760d6c0564013803e0bac068806300b6004c038844103e24794124407180b601c404f838280e3024402d801301a20f0c031809d0f5201c40d88283008a022a038c0630ae606b43cf801301a20f0c06d807103560cd41b982551e423a94157409d812203441e1801301b606dc03b83f304c60e92048c0d100c6016c00983c30f2606dc0da803d011720c41c1405b802603441e1805b043a0d8404580350ae60d3c36d809100da240a048c0d106c226f420f802905aa06ca009c0d10786016c06d8071043a027430b838501220d8404580131c3a08040ce82e28123034402d83850c2e036c0e7807105aa07d40dd81c7035e02440578e6b05fe08cc44d807703e2035435f8329050e0b7a04ec0710682034406c8361043a02741468382813b0d84068805b01ea09244d7809d035903d60f88360813b06ec03881f503b6027411987150425036620089b702bd034607a80d080e303641b081bd01ea007c103807105d5036607a801f00c606ec0e381bd040e0bac1e4805b04260fec06c80f5040e007c175805b1fda0bfc4d781ad04260ff416a81f50b9a0cbc22840f5803e018c21987ff066e1f1428d803504120d8204ec249013e0cd200fc20306c203d404e81f704060d8407a802902b6007c0d682d5064e0aec014854d0e462e94525831c81eb083c068c0d103e9007e00f90d6813b0e9c042c08501160b940fb809d010a022c172811d248e48b40098029024e)) (q (ReplayFast.packedGroup 6 0x4de09b83b28043200c0d5808b004104de09d81fd03e22d3a072c3031f11012614c823304da29e2010c02101da012409b801b01ca053c03b83b881cb06ac072413780ee053c0e6836b053204da0e6c1ab00ee053c1e280af039a141c109c32d10360fca0e6c1ab00ee01b4039885f004e06d409083b8829f06f4154815f03be0aec079814e838b18dc0f882ac829f01dc0d592df135e0c9430b852b021315a431b404984ea01dc0d5868d03be0124401808b0626106c0b4846f04261e740d34049809209d40ef826304de01dc0de81ab0422053c0d381c508de11640e68f671f6a10d428781091dbe03cc0ce892702a907360bc850d0a223cac76d91fb033a0afa0e2c26304ee09d40368073035603d41b586db0f22009c2a0819d03ae3f9403f830c809309d40ef868d04ee06ac02482111f0e3d440a781a71f1a143423781cd0036082c549414f8f1a1e740e240498d121a0c14a827503be1a34094827704de05840de81ab0a4605e49f38f871e4e360c7a8804910360a3c14b88030b5610c442188a70696142c286850f1f1a0b2c767413382b210dc05b838502d2134a010c2470356200c0a781330642074c12c83d300420d8a19dc33b09e90c0e2358f868587057c3db42bf8e623c3a0a0c63f02810a9e15382511f490ad62358fc084ab11ac76e41c3869230220a0c6f5056902de1a98bfb00cb0c0c1c2402180ee12440998259016e09d413781690042157c1629305274a020416183ff08dd008603b82590266124426580b704ea09bc0b48f290356148c0bc80af004201941cd85aa816f01dc09981ab06e602dc2358020816f01dc0e181ab09960dcc401825902660afc0b080b68173115415240b7892202bc14b8077099601cc0b4846b174a3abc05b80b902823d2c32e823f1096211c2d58f2904ce037c7b641419faa4e949d9825f04b6475c12a8f93074a3db43698f2902821be42098ee486e701dc2658fa4857f124415f41c380ee04cc12c81ab037a0dcc03b84cb092204cc12c81ab274a070a1b9c4cb0922123c26182bf80d6070e010846b03850a9e235838283cb06f40f2422f89fa0d5a0f2c19f054d04ce12c81d3026606ac117837303ca067440182bf01e6091c4aa83b988ee11ba1d9c48114ad0dce0d5815d0f220afc88a433182d22ac2099c1ab02ba04cc3ce83c5233208bc0798259048e0ecc0e9846f06e604240b4820906610ece12c81d3233211bc11780f3155a0dcc0b4413387660f140d5822f01e605741b3819702650ece0d581bd02ba0afc1d987910a75042623784f102d204221d9c1d3045e03cc0d5815d032e182412383c5233209641d9846f0706143426643b3835611f21d2c0af01023faa1cbcf651ec61ba47b5438598b205a463e43839f46119c7d740e58d5e13f40ce83568027039400941cd839a004a189c313002509a6134801284db09b400940a38146004a1bcc51300250dde2aa80128423084400940fd81fa004a1bac8f700250dce26d801286df139c009436ba4ce004a1b0c4cf00250d6e22f801286af46e40094351a29a004a1a7c4d900250d3628f8012867b113c009433791e6004a19ac6f100250aae1558012865f0ddc009432b86a2004a194c42d00250c9e20a8012864346cc009431d86ae004a0e2c1c500250c0686f801281c30384009425984b2004a169c2d300250be685c801285db0ecc00941eb83d6004a175d15300250b964e9801285c3116c00942df8822004a16dd2a500250b5622280128033006400942d188c6004a166c9db00250b1e24b8012857f124c009414f829e004a15dd2730025047e08f801285330a6400942918522004a157c4ef00250aa63dd8012852719dc009428d9126004a145c47b00250a263ac8012850f194c00942858a8e004a141c76f00250a0633c801284fb17fc0094279895a004a130c4a3002505d60ba801284a718c4009424d8d86004a0d3c1a70025092e8b180128493470c0094247a1d6004a122c58f002508ce9718012845f49c4009421fa5a6004a10ed22d0025085e9268012842716340094207a476004a100d2a7002507d6932801283bf497400941d9a306004a0ebd11f00250756441801283a7190400941cfa0b6004a0e3d03b002506f62e98012837717c400941b38ac6004a0d8c577002506be2ba8012835715b400941a58ad6004a0d0c5d50025067e2dd8012832f1fdc00941838bb2004a0b9c4f3002505b6274801282d7139400941638fde004a0afc7fb00250576303801282b7181400941558c06004a093c6010025048e2fe8012823717ec00941018bee004a07cc5f5002503d62df801281e716f400940e38b06004a06ec371129902864bb851a811718340094069802616942cb859f07d616a4005808a80830ab410186368017004c2fe80f100160284079400b802603d407180410b0615dc09e80f1005a17f403483e907be4f5406e84f30046256c1a6800b19ae08c42c340f5802601042c180f10bfa0f7c07a80f927aa00b406ec7bf01b903e600980f501c601042c18577027a03c42fe83df09e6058c01180611946002e107800a81eb004c2fe8597221a004c07885fd01e70f7c9ea81d281e315fc00940ed89da004a071c013008217f41ef92b90026160c2bf802d0f7e02840e980dd88562672050c0130bfa165c8864041802617f41ef804125c6) (ReplayFast.packedGroup 6 0x8740858220805f057c071852502ea1134060823d037e0214017832506f108f60af80e30a4a05d49f78239817a07dc1018b1a817b02f451f422182be113407880e3064a06c41a180e327de4b6c292816b0c2e063c02d8ed4832704040dd91f50c16009415483cd0441043e76781951be1042e29a8341021e042a021c023013e064c02142258eda30fa03ac07516c504fe09f8ed88443070480284b3011107c67c284671f1106d613783668087010c712419383160654768416582ca064c29b80e30a6e38d40da81ef82d6008a0dac1950f5e3e2a0d1c02302e602820c9cfbb00ce38d20c7c02303023afa09fc4671db904be7df812f08ce3eaa097c13f1f6e063c7df8179024618e47e8812f1f1e09c412f826b1ed23d1c79786ff08762a7c755925f0076064c73c412f83020634097419381d208848f9418f8a723efa09fc13f031311ac7df416185da0cc20a8cfb7027f04fc0f68e3a827f09dc7c78189032604be78a82ef1dc104860c681811db6296478740fb82be0572062c265018a008407d40c5818a021a07dc5370dd60afa06dc39701b63f1c3798fc281b71bec2b040d3853633fa065c1bd033e13f404440459fae451493d8eb723b2011412740c58de60afa04ecfc100ce38f2044c3770b5a0554005c3d70015021e2ae8fb880eb2d743b68b3c80b70b240f782ac808706346f94021832e0082016c025213500ae13a826c804300b402d80f9024600840158043038246742598377233a03141e28073036a03ec1c6406d8c2e09bc13a8556808700b402d8123004200ac30b801b023603e4918895d02be058c02181370582106c03681ad0f1205a423780870f3a128413a851d00ea146403988ed076a04843b682a11f921afc04d40878c2e006c20d816908de0e4c2358d9b078a45740da85150f6901d60af86170056006c016805b0246008420d806d035a25740b1923100861e2422b81790f561e741378139019647ec33a406d82be185c015801b00b6048c010841b01f249ec1aa4043805600841d8802d00861e44131838a808700ac0b081ad0c2e006c0b1815f12ba00b402d80f9024600841d881b5023648c434e87e300da010c87c807509660d8c83e837709f2142428a87b50ece04dc160808711d2203c04f8089013a026c235870e813b04dc35f846b0e090226160808711ce20342e68526810f17348f887cd25422de203ac41b0bd223b4358931706a900ae010805b0236048c07c802d2462257430b815f02c6008c015808900ea0ebc02180870bd21ac432483030c524afc00b82e68113057c2a0897512561e4418182e70c5101d60b1861712ba48c4016805b0042008c015811b024603e40af81ad0f120c0c3148285057217a41da82cf01b619241c9402b824603e40f4919d079e0f6c213805324be108c4b38789229206b413884bf0272063c33d4021805a25740b180550042068c03c83af001e1cbc981904521f20002010c02d00aa0bbc02d812301f2027c918861702be058c34e87e3004206b40158023257e01e425f809d001e1cbc012919b2762070425983770a1214743ce833300ea0bec04480b504722ae4063d09d041e2d2a05ac23d0406083c5964089942608141078a4080eb0fcc0748ab9047a0c1454c402b804200b402d812301f248c44ae816300560544801878901121ac42f48073053d00ae010802d05de016c09180f924621a7403a86490f3a09d428e86b100561a5c191837680eb058c016805b02460084177811b2462257430b80750f12244c3da83450a02182203ac15f0c2e006c1608163005a01cc0d68055028a016c07c809f12ba1a743f181530086009c87c848f098e02d403a80c714aa2de41048b0e818f29d40fe855880eb04dc2e691f108a623ac41a8a54804300b401080748137026c5228a2d03e629aa04dc30f0ab101d601682ef06de015402d812312ba185c0af8163257e01e404e803f00ea034c04d860904c61ed487d9225208a0c0a04dc02d00aa4afc03c803f0c2e058c0af895d013a01d41cf800f04f6155c3c884a1079e00041c3930280eb0c6487c80010605016e30b809f005a0c0407181b1034a1eb43d4802300b6452c03c8349001e466c2b38f8480b7005c02a834926be0b9c194402d805a048c3d481ca805b07c407c813f013e185c0af81630d3a1f8c04d8145025e0a0c00d81370582106c1a580b500b2018c33986490f221e743588691018e00b417d870f118e20cc38f8a5516fa226c0478b1a805b1f8c08d82fd01ee01642ad80c71ae2006c1ad9089096612e420d80f9005a099480a8075034e06b40bb836d06e6018c22b864300b6095c71d85530e860afc70986bf10a5016e71d8e0d1c461dac02d40c78036106c17e80c7044a0d521b9c565086a0a921b1c02b06324c6a1aac16908dd0d2e03185e919d90a0e30b8303050617a446d8062825f04fc17e816312ba48c407c809b01ee070482290f900c6000432481ad0d621a5c2f48377053e14240978023097e0dfa04dc1b701350d262328ed8860309442508300854f06f40cf896484a30a9c1c141f189a209440f88e3086430714020855105910c4e10782a486070d5484b42cb81a21f9c14e42bf857e3eca05cc0b907a50afe0f68e368553495c20e8ff0851f08245af426d82aa1eac17e41f188d213420e6c30f060a291209dc2551dd5))) (q (q (ReplayFast.packedGroup 6 0x1f7430b82bf02ca1ba405882ad05ba31f45f08c850f7a10643528c46821f043c0ef815f057609d4079807506560aac43286170642059208ec15f0809043e0a781ab00c5041607680888083185c02083c6820310748c740c5848a008a059c491015e08c46ed405f81da017c0808ab90d124564059800b018902ce076805f0202185c3449159004209cc18c8325001603b455c8a7501662aec0ac86bf1fc2066c7d040b3953205e4005812904f202cc0d6817113722a3425f83951e09040608280ed02ca06840858a990c6e1a2434182950016192c080828d019a0992080c0ed02ca040431b410b8016057c14980bc820303b454c8205147e007c53a80cd0201041607681650c6e1a24341829502f2002c17d827306320c9453a8101058e04a413c842f02e2061a080ca99081a03b455686731572132455d81590d7e19643868a55118e07047f991f10f962acc3b3914102c1024e0f5803d05de497c8ce408d81260404118808d16b50406049823117ad03c60c1925f00f2079c00b919a80d30f5c03440eb83660a9a071c0f302a903762698c7c81a706bc12540d1930a28ca03ac0ed00e903061188e78814706247db40a1856a3ee203ac00b00e9027611786af05de018a044c00b02b901d60cb815c80a3002c175404384b200d2017c08b0017002c01787ad0f5e03c407180510142010c19e8067820a05ec09f4051801600bc3d781ca8017040401780f101c6002c05083c100a20c0c49c81d702d64f8a028c02f01e2038c00583c1014207ac0b584ba8017034c06e8101037600bc3d687a70f361ebc07881a501c606c404e800b1272075c05580c107a20144068802520f6022485d82b700b20a049c04051879e06ec01781a501c607ec99383af01460dd2005c02f0f5e1eb4078809d01c60304069802f0f4e1e6c3d780f1034a038c0d8812f00160c0c02883af00ea03ac76e80671be103ae0c585111c7101d61f0820300e9002e01787af01e2034c00581010376069407183ab01d6034616b80d102f637c2075c171200a108420b40dd805e069407181c1037e0c0c29283ab02e23292069c02f0f5a1ebc07880e30362027406080d3037e0fbc1db813c81a700bc3d787ad01e2038c04e81a5035a06c41dd83af078204f43ed81a320d203440bf814d1c66034c4a6820f1519034e00580f1034a05cc7f48c470dea059424d8915064d034678880671bf9028601780f101c606c41dd80a0818314940d14043805e03c40d283af0c1500be017816b008502b624e8f90808700bc02187a902e902863ed914a8087072c021802f00a60a02021c0e301e24afc01780f3212500fe11a8c4102922e9a017c0f1007e010c05680a10f523c5c7808439023a1e5c01781b10d1a098c04f838b1e36037477a40a1834a028407881b10a9e3202050c0d1015a03c40718023008602841068185021638ba050c0ad01c6008c0a680c10f46010c07881b104de1a341a1809f036a3ca40508c0e81a3038c011814b007e207c07881b106c9030605687a90086038c01180f1034a06c414481ad02960d92056c0430396038c01f80f103e2034c01e802303023c340568197013d02b60e582d124be0be2021c03f01c6008c07881230086030429780d1015a3c04069c023031a063a056c0f101c600bc01183ef01da002c09181a503624f741a1803d002a005c3ed8053233a0ca4056822305ce08dc193848d0962034c06cc0d902b1034678081951bf9030602180e3004603b401f80d11e02048c0178195018203aa068c7a3005e038c01183ef024603c40d8826f04ea03440c6818f27ba0d0c01e810f002a005c3ed83290d5a02b2068cf0b1dee10ec1c286fb0de63c1c2508f088087038c011817f030205ec0768123007e00bc078852f1d9e388c0d281ad02964f740218053233a09e40684043834a06b40a6814b27ba014c8ce8b8c807f03c40718023036200fc1078934807f00fc0178042821f002c0d2864924621ac434b8326818310e4021c1b10546316a01fc0e3004603c40d2804300aa47d430582ef257e00fc012842703ae03040be87a30f2e09d4346810f04c6027c1c38f2902b608a419d835d1cb905f60c6813e82b7038c0c68022818303c4071802f036207c476787a904ea1a3408780c109520f2a021c0f103961ea416c820d0d1a038c011802f01e206940d8804302b609e40ac842b08720a741448b9882b71cbc0b88289210d043e3cb87a30a9226ec12b853282171a3404f40a186763e6204ac51b0fce2c2a042c0a102960342017c10b010a4fbc01780e3034a149407881b103961e5c0d6810f023a137416a8094823b3c342348dfc821f08340878ebf032237f2087c18502fa37c2085c1d9005e057c08e80f101c609d40d88343010a00bc071852501e204fc0f8817d020b3c342338f1081830e04262893c810b00bc0af80e3034a03c404280c103064014226815b25b603cc04f82750ace07c2060c02523e90216071832f005e057c07881a503624b6c060813d008603cc0ad818302e2495c1ff84e1039d00be071802f065e06c4060813d034a03c40af80850a4a043c0c6818b1c4503060af81a501c60b7c3a48170810b113412d8192805f057c22680e301e205d40178267064a4f8c10e8221010a04141fe821b07b24af2042c15f0362038c078852502ea00bc226832527c6) (ReplayFast.packedGroup 6 0x914011815100c212fc00b8e4d040e03740b480b7044a047c6434027837a0f043d5800b004e055407a8428804f1eac0918022803b1a343d58ab9003a002c122805f02b9007613b87ab0016005c00e81ad097e091472686fb0de605942508e48803b1eac3d281a7024624d200bc2730565005600e80151e2e05e4013801702f63b8a00bc03d2292005c00480eb22ed007600a8f170066007413b818103c5007600e8015017207ba019c015018200cc011816b003900ce00a8277004f3c5c0c08f90803b005405c833d002a02b413b80b900ce002413e82db01ea042200ac00b010d00460588524801f0f140f74007800e002413b827503b1001e004826f04ea00b40d68007001e008c18183b503c2117420380a70185003e003800900461e441224007805a00241318277035a12fc003827907163c3c3c880851f71001e0d684bf001209d40b88f0f035a12fc0038f5e8013002c001c0030359001e0a5814d170e00fc18789b8800b0c3c0874003800a000c09780ed000e003c0048254801f001c0028003025e03b476d8009801e002429281e10046117400880a48013000c0978035006e000c03183c501ca10d409780ed016200d49a982c10172054c02a836d000a0bec5248a33120a072421e803b004e01ec03f808108e2204c40d809b074202ec53c810702220022007c007000a018c001812f01da003c0588035078a02e40728435002a244c4e4801d01fe0d5c2378037146600cc0e48345015210f201bc06301be03a4238843d02d601aa019ca33022629e200ac00300c604bc0768007001e0f140728435017200d40588183009a2a0c51981c9087a00ec108838900fe020c80e84c7153646543b680a2801f14940f0822d08ba0f8c0524007800a018c0bc8139097e039476d817b1e1e015403c800f109204e41d780e4800b018c00182fb025e03b4060914905de005c02b805308e200140d684bf000e024c787814b01be2ae44dc83a71492073418584251485001e03180c1007a001c078815f0605001e03180c1229247641208314800b0304076852503c21174011901701de4e32001c12f01fa002c03181ad04e2039400180c12292014c1338005097e04ca002c0630182452402b82ef04e203947d78f0f000a431c7a040059096211c031827101ca3ebc0609149002a00f40028391198214ac31a80630182452402b803d1b363d047958141007216ac90082271f720a5c7da834127c641ec3ed8515055d001642588472072214403180c12292014c2388057008e01f47a08f2b0c7200cc10c8227100e0d040a387db05d2008a001c00b006e3ebc0058037027603f409f81ad097a018c0278f2d068e191c3c2883d10862114410882910f6418c08c800308c2001400384910eae10f41428471073a08240f980be809f099c031403788d604fc090800b00c603f40978edb029e3cac8478347107a210442188471ffe2074414887b116e0564787805502b63d0432e8149006e3ee41c892bf006a422c295812f023603e46cd839903ba0db41b88fb31f6e19ac3c587d309621e2432a862707cd00de01b80ed03921d5c08a8169000a001c11f804f0131056e00580fd04b6018a0accfff00c6431c12d8f40829f002c031826701f9052621c90aa827f002c03180fd04e204e407241218016018c07e80b10a4a09c40728121027306640c68eda8243002c07e8063016209c4072852505de4fbc0cc812082670a04011412f80160942091c0f3042d04764d1854a821f0e0458540fb801603ea084d1d92291037604487e301da040c08480dd0b32106a084c0b10046002c55687e30342080c0e3815480631c5c20e833f04ba00c2081c00b0fc6033e0d0829281131f8c044407780ee033c07ec00b07e503de03a895c819f030476283c51ea205e41318f3504de3c841a38785108621ec1cc839d06e20f543c88f688183067405c40bd8342081a05cc077017a02e43c8800b0a8200d406740b9817a002c0458021018203f40588075017208cc10a801b0c6d033e05880b9018300bc8ce818303d20f3c06080f500363522060d19d00d601dc05e80750162060c44c81e90042200c0d680c1065a099c23a40c1817a00840c1889903d2033c03a80b11036002c06087910769030600580b100ea084a05ec0bd07c602240b6808902d6030206dc0b100ea0b2a060c1a101620dac10383b8817b002c0fa80bd00e601dc058836b0b26067c07980db07724d4c45f837b118631441e2823b0cce09d413780c081b701dc079819f0b22164c05e8073016206b41b583b9117e07a41bd83d9020606a409c80db076a09d43db40db816203cc0cf8075086a04cc62d84bd1f71030607980b106d601d43c4862124624c4406d806b05822ae463e82c502ce08c473240bd83561da415d40b18016091c0b680b1011602f2058c1df04ea02c205ec10f006a02f4046832503bd02f6087803503be10f419280ae8163018c058884d021e01d40af824703be00d419a8087064a022c057861702ca02f416e81c50592401425c82bf0dd21f1c0608c7c8163077c0878035016210749a983a9037206dc07b815f0f1a087c3a484d704921cac798831f1ae2022c087803500ea102c30b8109062d02c60878247006a01d40af83c30d121e3412481b9036e03dc19a811d010e219417f875b02ee4014210834d0972)) (q (ReplayFast.packedGroup 6 0x4c63380530549004e006800101ea004c10481fd1636003400080f30026083c011830f0412200c0d685cd26a6200c3e28001033e03d436b8b3f16c2239c3b6835909f6203459d83bd00720514294801b0979004e00080f3002600840114013801a080c0094021801a0a9482287c50002067c0798c5302ce200c9a9804509aa06b4009808f17ea47c4472882d0b72306c1de80390042006e0b6804d088e45e2009c0f5169900060088013054a004c0088001169a003403a90450036004c0178071013e000c01e80110406008c01c880326a606b46328021828a319c5fa8c3723e21db41be88e7101a11ac073401b80ea0034009802f00220004152904502ce0da410180228027003403a802f000208240fe820f0046004c18781671631004e038802f002600f4000801b001a07f41048b1b001a083c0118803035a4d4c1048b3f06b22cec098816916c1006e4da800c80270004017800d0022314c1048b5a8003068400d80d3000205ac1434001801a00c4011800101260044010800d0046083c5cc4001803600040d0800d00ea00c401181ad097e018404f80331496002c008820700061bbc7138013041e04d40928e0106261d7c14f9007096e109c404805d27020ac470a8e0f04fe1e440a8879d06e2070c2ad4001801a00c401181bf03a6013c258800100220c4a00dc02f00360034018802300422e94014820f18b5006e0d0800b0036049a010c1f70019006e00680310016022c0118011041e0a8a006c011153201d402c8ab1005e0084011803510062acc27d81db00aa006c1fa800b08662ae48228053019a003455d8359081e25142e6876d15020e3c473803900ae20340a28529097a05b40ea405980ea00bc0108023006a076c02a8433157204c41708a81001a2aec4019045156603341ac40578072002c22383e500e60bf2029d01d059a12e4028401b81ea006c0374035805e0084011802b147e07cc52a402180ea015c0bc802f1562002c0cf8035151a081451f81f914aa093419b8637004100d6257803500ae2ac402c807506da016c55d81bf02f200bc5258a810e4606b437b805310f218dc075816480b705e4094816305222acc0b880d4806b068402b80351561015e1028057147d01660fc8a5480af03d40178aad00e205a2010c0710042024c0b2405583fe2952029c1b303c9013e06581d2809b002c096404980ea0252023c3bb044501160588c5a808701d45f04041801606e201fc0b118a500f600582008073002c01e403380d20242018c0b1053100ae05880e100ea0dac005808b053203d403880330182075c02186370c2e14ac05582f30092000c0d0802b0076206c171402d80161eca012c00b0f6d005604b80d1155900460088335000500460d0815f040e0cd40d080110016057c14980b10062042409e91d907fa0b7c0af80250162414400584c1002a06b425f84dd1e1d00560d0815f004a02c4828801500160a4c0228325048a0684005815f0526037401f802c8063002c0af803100221bbc13a844c806300240189005084603ea018c0310342002c0af8011052608e2018c1a10016057c071402582be002c05880c5004a1e0c130803102be00943c1800b058609d4131810080630684058800b02be0a4c0128031057900960af800b048a057c01c8105004900e60d0800b02be0a4c9f680ae804b057c9f68024805b06840854025834200b401280110016057c1498617011a016c2c2402d8342004420e800b02be0a4c05881c1200a03ec01c82e505be0c74224807500d20c4416983ff100a02340204025805a009201fc061016500b6005815f02da0d44005815f016201640b7907d0636009418f88cf0d1e090c9c88116804b02c4016800b00221bbc0d080b1004a002c0af829305ee09a4843403d817206da00bc16d02b9003e058807520860dac0b6800b015e206c19680771cd207b46eb40038016005c1288017001603b4001803f078a09c41e083bb04be00f425f8489035a03ac1f98047001d00f600b8003007e0f14135827107820eec12f803d01da008c005800907e606f49f3867108ba078435384a6807b03b4005803d009a2c2c00483f3013a0784077810904aa24f418783ca809b002c01e8047897e06b4075848901da002c1f9804718b603ac1878ab0808f12fc0d680eb0912316410580ef02120e0412a403d81da12e4140802300120fcc244809d001f003c1af8ab8801f0d4c5378305152500165a6847916dd000e00b800b00c6003c00b800b078a09c41e083bb075e001401e925f2232000a01ec00f078a097c138830d0016005c1dd800907e611c401e807900aa0d8201ec009013a00f401d8edb087a074406b893c800b03b412980930192452476d800907e6027449e8005079500e6005815f0699003e01f800f01da005c0058271078205ac01c8ab900120fcc04e80648073002c00483f3013a0c1c18284a4801f003c1e0804700721f8c00b82170011011e00b800b008e046c05040478016005c01f83bb04e209ac076800904260d8405a812b1271000e1b08002807f005c0058062807303d405a4037840e1d9201ac7e3040d00ce010863702c9007606e81690039009e05880750582036c09b4017878a005a00ecc87190a1f9c62d40178f56002c00b801d0189005e344868d075e0f0413b87ab0f32002c01381ad0342) (ReplayFast.packedGroup 5 0x10fc602f400180010fc6001c1a7800300021f8c0058245000e00ac006804f001200f400780050051003e0058245005602bc008828d001e004c00d8e6680131f8c005824501b9001e00387e30016091400880210039001e00680490fc6002c008828d0026006c00b8129035a002c25f80450012001c70d400d8fc6002c00b80110fc6002c122800d093200fa006c7e300160914008800d035a008c25f8045003202bc00a8ddf09e2042472f810d18b500660118045002206b425f87e30016093400f801904f20164026401f8016001a00cc011003900363f1800d0022316c005824502d20372006c16d0031000e0008003001a1f8c05e87e300160914008801d001304a416688010ee6127c3448008801b0084000400380021f8c005801700021f8c00180330086003400f802b004e00ac01286830d1200b4094827905161b5424f83ad008e00e419c8040805300ac013401f80161f8c1228023001a0044001818700b2015a006c7e30086000c012827500861f8c02d8011005200d4005824500060094341826f04c6192c162803b005e007c1d193b312b601ac025807705e2003200fc407003e25b4018402f848a033c9d2806b091e00ba01ac7e30086000c01680250d12002c12280f700a2148401a8403006d00d63f1800b048a1a2401a8055050a00ba014c7e3000600b4012800b048a00441e783dd07be014c02e80f700a2148402a803b0572098c02f80f5005600a492f88ec80bf256c035807705ea003202ec7e30006009413782750abd016e00180250016091497a828b00a709bc1e783db094229f2021c7e3001609140818053008604a4146877300121a2414d82c7093e12340a183cf005e4d2402a405382061f8c00582450022018c344805b051a1dcc14d849f091a00bc9a4822b00a5016e081804280a7376c0f68e74809b0474700403380021f8c0058033019e013201cc01100720c0a021c02700220c0a019c00100a60012010c16d0111001600887e30016093401080048027004c019804280b304a413c8170806f068401b401d80ea007202bc07501b1001e03a800680ab01d4036405180ea48c2006c07502ae0032027c075013d013622a800c808b0184006403d8462003201ac07522b1001603a800480670c24006403180ea1b8a017c1a1098d00a60d085ac80430824006401b80ea0cb2009c30f0019000600880130002008400d800d00ea03d407980c70045008603a800d033e03d41478c58803701d40798c7d114a05a2009c00d0002067c07a80f30026006c1048b7300a601440b683b88037))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29975 : (runProg 6 (evenMask 217) (s29975,get4 s29975 0) p29975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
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
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 27] [12] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 27] [12] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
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
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  intro h16 h34 h35 h62 h72 h80 h84 h98 h99 h103 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s29975 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3319,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 Z787 16),Z4694,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1529 93),Z5577,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2483 u80 80),Z6772,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z226 65),Z3594,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1040 84),(R (R (R Z4836 u62 62) u72 72) u126 126),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R (R Z1867 u98 98) u99 99),(R (R Z5841 u62 62) u126 126),(R (R Z1867 u98 98) u99 99),(R (R Z1867 u98 98) u99 99)⟩,⟨(R u124 Z2659 124),Z7016,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u65 Z452 65),(R Z3998 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1205,(R (R Z5040 u62 62) u126 126),Z1205,Z1205⟩,⟨(R u109 Z2116 109),(R (R Z6136 u35 35) u99 99),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2859,(R (R Z7344 u35 35) u99 99),Z2859,Z2859⟩⟩,⟨⟨(R u16 Z571 16),Z4328,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1402,Z5236,Z1402,Z1402⟩,⟨Z2286,Z6490,Z2286,Z2286⟩,⟨(R u124 Z3034 124),Z7686,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3382,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4746 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1582 93),Z5610,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2512 113),Z6828,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z290,Z3719,Z290,Z290⟩,⟨Z1114,(R Z4863 u72 72),Z1114,Z1114⟩,⟨Z1965,Z5962,Z1965,Z1965⟩,⟨Z2757,Z7121,Z2757,Z2757⟩⟩,⟨⟨Z489,(R Z4048 u72 72),Z489,Z489⟩,⟨(R u84 Z1234 84),Z5090,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R Z2188 u98 98),Z6244,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2875,(R (R Z7503 u35 35) u99 99),Z2875,Z2875⟩⟩,⟨⟨Z595,Z4422,Z595,Z595⟩,⟨(R u84 Z1441 84),(R (R Z5283 u62 62) u126 126),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2321 109),(R (R Z6580 u35 35) u99 99),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3091 124),Z7729,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3491,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z960 u20 20),(R Z4767 u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1641,Z5694,Z1641,Z1641⟩,⟨(R u49 Z2529 49),Z6858,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3813,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1142,Z4908,Z1142,Z1142⟩,⟨(R u103 (R Z2026 u99 99) 103),Z6002,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2802,Z7181,Z2802,Z2802⟩⟩,⟨⟨Z510,Z4122,Z510,Z510⟩,⟨Z1307,Z5137,Z1307,Z1307⟩,⟨(R Z2239 u99 99),Z6384,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z2893,(R (R Z7598 u35 35) u99 99),Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4516,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5438,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2360 109),Z6624,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7786 u35 35) u99 99),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z159,Z3539,Z159,Z159⟩,⟨(R u84 Z1024 84),(R Z4806 u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5743,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u49 Z2588 49),Z6912,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 Z362 16),Z3880,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1173,(R (R Z4977 u62 62) u126 126),Z1173,Z1173⟩,⟨(R Z2053 u39 39),Z6056,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u103 Z2833 103),(R (R Z7263 u35 35) u99 99),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z548,Z4196,Z548,Z548⟩,⟨Z1354,(R (R Z5176 u62 62) u126 126),Z1354,Z1354⟩,⟨(R Z2268 u60 60),Z6444,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z2987 124),(R (R Z7654 u35 35) u99 99),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z750,Z4574,Z750,Z750⟩,⟨(R u93 Z1493 93),(R (R Z5504 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6726,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3263,Z7829,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3326,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u16 Z791 16),(R (R Z4714 u62 62) u126 126),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1553,Z5587,Z1553,Z1553⟩,⟨(R Z2487 u80 80),Z6777,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z244,Z3614,Z244,Z244⟩,⟨(R u29 Z1057 29),(R Z4842 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5855 u62 62) u126 126),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z7059 u35 35) u99 99),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z466,(R Z4008 u72 72),Z466,Z466⟩,⟨Z1215,Z5050,Z1215,Z1215⟩,⟨Z2133,Z6170,Z2133,Z2133⟩,⟨Z2863,Z7349,Z2863,Z2863⟩⟩,⟨⟨Z575,Z4354,Z575,Z575⟩,⟨Z1409,Z5253,Z1409,Z1409⟩,⟨(R u45 Z2300 45),Z6508,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3051,(R (R Z7699 u35 35) u99 99),Z3051,Z3051⟩⟩⟩,⟨⟨⟨Z35,Z3417,Z35,Z35⟩,⟨(R u84 Z920 84),(R Z4751 u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1592 93),(R (R Z5645 u62 62) u126 126),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2516 113),Z6834,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3756,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1122,(R Z4871 u72 72),Z1122,Z1122⟩,⟨(R Z1973 u98 98),Z5974,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2772,(R (R Z7139 u35 35) u99 99),Z2772,Z2772⟩⟩,⟨⟨Z497,Z4064,Z497,Z497⟩,⟨Z1242,(R (R Z5100 u62 62) u126 126),Z1242,Z1242⟩,⟨Z2212,(R (R Z6260 u35 35) u99 99),Z2212,Z2212⟩,⟨Z2880,(R (R Z7531 u35 35) u99 99),Z2880,Z2880⟩⟩,⟨⟨Z605,(R (R Z4462 u62 62) u126 126),Z605,Z605⟩,⟨Z1445,(R (R Z5301 u62 62) u126 126),Z1445,Z1445⟩,⟨(R u109 Z2325 109),(R (R Z6588 u35 35) u99 99),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3095 124),(R (R Z7773 u35 35) u99 99),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3498,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z970 84),(R Z4773 u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1655 u80 80),(R (R Z5707 u62 62) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2549 113),Z6865,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z343,Z3827,Z343,Z343⟩,⟨Z1146,(R (R Z4919 u62 62) u126 126),Z1146,Z1146⟩,⟨Z2030,Z6014,Z2030,Z2030⟩,⟨Z2817,Z7233,Z2817,Z2817⟩⟩,⟨⟨Z518,Z4140,Z518,Z518⟩,⟨Z1322,Z5143,Z1322,Z1322⟩,⟨Z2243,Z6402,Z2243,Z2243⟩,⟨(R u113 Z2928 113),(R (R Z7604 u35 35) u99 99),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z682 16),Z4534,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1474 29),Z5459,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2385 45),Z6644,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3232,(R (R Z7792 u35 35) u99 99),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3546,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1028 84),(R Z4814 u72 72),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u34 Z1831 34),Z5757,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u113 Z2605 113),Z6975,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3884,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1186,(R (R Z4989 u62 62) u126 126),Z1186,Z1186⟩,⟨(R u103 Z2061 103),Z6074,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2842,Z7269,Z2842,Z2842⟩⟩,⟨⟨Z556,Z4220,Z556,Z556⟩,⟨Z1358,Z5183,Z1358,Z1358⟩,⟨Z2273,(R (R Z6458 u35 35) u99 99),Z2273,Z2273⟩,⟨Z3012,(R (R Z7658 u35 35) u99 99),Z3012,Z3012⟩⟩,⟨⟨(R Z773 u80 80),Z4608,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1497 93),Z5527,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u16 Z2453 16),Z6743,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3339,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u16 Z795 16),(R (R Z4732 u62 62) u126 126),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u29 Z1564 29),Z5598,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2499 49),Z6801,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z263,Z3620,Z263,Z263⟩,⟨(R u93 Z1082 93),(R Z4850 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,(R (R Z5868 u62 62) u126 126),Z1924,Z1924⟩,⟨Z2681,(R (R Z7109 u35 35) u99 99),Z2681,Z2681⟩⟩,⟨⟨Z476,(R Z4024 u72 72),Z476,Z476⟩,⟨(R Z1223 u20 20),Z5062,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u34 Z2156 34),Z6192,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2867,(R (R Z7364 u35 35) u99 99),Z2867,Z2867⟩⟩,⟨⟨Z579,Z4376,Z579,Z579⟩,⟨Z1414,Z5261,Z1414,Z1414⟩,⟨(R u109 Z2313 109),Z6526,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3083 124),(R (R Z7704 u35 35) u99 99),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3456,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z924 84),(R Z4756 u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1604,Z5654,Z1604,Z1604⟩,⟨(R u113 Z2520 113),(R (R Z6849 u35 35) u99 99),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z298,Z3767,Z298,Z298⟩,⟨Z1133,(R (R (R Z4887 u62 62) u72 72) u126 126),Z1133,Z1133⟩,⟨(R u103 Z2006 103),Z5982,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2781 u126 126),Z7146,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z501,Z4084,Z501,Z501⟩,⟨(R u29 Z1255 29),Z5111,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2218,Z6352,Z2218,Z2218⟩,⟨Z2885,(R (R Z7538 u35 35) u99 99),Z2885,Z2885⟩⟩,⟨⟨(R Z612 u80 80),Z4476,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u124 Z1449 124),(R (R Z5308 u62 62) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2330 45),(R (R Z6596 u35 35) u99 99),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3100 124),(R (R Z7777 u35 35) u99 99),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3505,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1016 84),(R Z4779 u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5720,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),Z6874,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3848,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1155,Z4933,Z1155,Z1155⟩,⟨Z2044,Z6024,Z2044,Z2044⟩,⟨Z2822,Z7240,Z2822,Z2822⟩⟩,⟨⟨Z539,Z4152,Z539,Z539⟩,⟨Z1341,Z5148,Z1341,Z1341⟩,⟨Z2249,(R (R Z6416 u35 35) u99 99),Z2249,Z2249⟩,⟨Z2942,(R (R Z7634 u35 35) u99 99),Z2942,Z2942⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4546 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1485 93),Z5469,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2398 45),Z6660,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3237,(R (R Z7796 u35 35) u99 99),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3574,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1032 84),(R Z4820 u72 72),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1835,(R (R Z5784 u62 62) u126 126),Z1835,Z1835⟩,⟨(R Z2626 u99 99),Z6984,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z372,(R Z3976 u72 72),Z372,Z372⟩,⟨Z1195,Z5007,Z1195,Z1195⟩,⟨Z2068,Z6088,Z2068,Z2068⟩,⟨Z2847,Z7318,Z2847,Z2847⟩⟩,⟨⟨Z561,Z4236,Z561,Z561⟩,⟨Z1369,Z5189,Z1369,Z1369⟩,⟨Z2277,Z6470,Z2277,Z2277⟩,⟨(R Z3023 u60 60),Z7662,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 Z779 16),Z4656,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u29 Z1501 29),Z5537,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2466,(R (R Z6755 u35 35) u99 99),Z2466,Z2466⟩,(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3359,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4737 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1568 29),Z5604,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2508 113),Z6821,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z272,Z3641,Z272,Z272⟩,⟨Z1102,(R (R (R Z4857 u62 62) u72 72) u126 126),Z1102,Z1102⟩,⟨Z1948,Z5954,Z1948,Z1948⟩,⟨(R u113 Z2720 113),Z7114,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z483,(R Z4034 u72 72),Z483,Z483⟩,⟨(R u84 Z1228 84),Z5069,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z2183 u98 98),Z6216,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2871,Z7372,Z2871,Z2871⟩⟩,⟨⟨(R u16 Z584 16),Z4388,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5266 u62 62) u126 126),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2317 109),(R (R Z6572 u35 35) u99 99),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3087 124),Z7709,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3464,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z934,(R Z4761 u72 72),Z934,Z934⟩,⟨(R u16 Z1625 16),(R (R Z5670 u62 62) u126 126),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 (R u34 Z2525 34) 49),(R (R Z6853 u35 35) u99 99),(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩⟩,⟨⟨Z308,Z3795,Z308,Z308⟩,⟨Z1137,(R (R (R Z4899 u62 62) u72 72) u126 126),Z1137,Z1137⟩,⟨(R u103 Z2013 103),Z5988,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2785 u126 126),Z7151,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z506,Z4108,Z506,Z506⟩,⟨(R u93 Z1292 93),Z5118,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2231,(R (R Z6368 u35 35) u99 99),Z2231,Z2231⟩,⟨Z2889,Z7573,Z2889,Z2889⟩⟩,⟨⟨(R Z617 u80 80),Z4500,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u84 Z1453 84),Z5427,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2336 45),Z6608,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3104 124),(R (R Z7781 u35 35) u99 99),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3531,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1020 84),(R Z4799 u72 72),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u34 Z1727 34),Z5734,(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨(R u49 Z2576 49),Z6896,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3861,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1169,Z4962,Z1169,Z1169⟩,⟨Z2048,Z6046,Z2048,Z2048⟩,⟨(R u103 Z2829 103),(R (R Z7257 u35 35) u99 99),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z544,Z4172,Z544,Z544⟩,⟨Z1348,Z5161,Z1348,Z1348⟩,⟨Z2257,Z6432,Z2257,Z2257⟩,⟨(R (R Z2972 u60 60) u62 62),Z7641,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z722,Z4556,Z722,Z722⟩,⟨(R u93 Z1489 93),Z5490,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2412 109),Z6720,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3258,Z7803,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3582,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u84 Z1036 84),(R Z4827 u72 72),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1861,Z5807,Z1861,Z1861⟩,⟨(R Z2651 u20 20),(R (R Z7007 u35 35) u99 99),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3984 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1200,Z5015,Z1200,Z1200⟩,⟨Z2083,Z6120,Z2083,Z2083⟩,⟨Z2853,(R (R Z7334 u35 35) u99 99),Z2853,Z2853⟩⟩,⟨⟨Z565,Z4252,Z565,Z565⟩,⟨Z1383,Z5224,Z1383,Z1383⟩,⟨Z2281,Z6476,Z2281,Z2281⟩,⟨(R u124 Z3030 124),Z7672,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u16 Z783 16),Z4676,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1506 29),(R (R Z5557 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2473,Z6766,Z2473,Z2473⟩,(R u124 Z3308 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3320,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u16 Z788 16),Z4696,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u93 Z1531 93),(R (R Z5579 u62 62) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2484 u80 80),Z6773,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u65 Z227 65),Z3595,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1041 84),(R Z4838 u72 72),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R (R Z1868 u98 98) u99 99),(R (R Z5845 u62 62) u126 126),(R (R Z1868 u98 98) u99 99),(R (R Z1868 u98 98) u99 99)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7017,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z455,(R Z4002 u72 72),Z455,Z455⟩,⟨Z1209,(R (R Z5045 u62 62) u126 126),Z1209,Z1209⟩,⟨(R u109 Z2121 109),Z6152,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2860,Z7345,Z2860,Z2860⟩⟩,⟨⟨(R u16 Z572 16),Z4332,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1406,Z5242,Z1406,Z1406⟩,⟨(R u124 Z2287 124),(R (R Z6498 u35 35) u99 99),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3035 124),Z7687,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3385,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z883,(R Z4747 u72 72),Z883,Z883⟩,⟨(R u93 Z1583 93),(R (R Z5623 u62 62) u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2513 113),(R (R Z6830 u35 35) u99 99),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z291,Z3722,Z291,Z291⟩,⟨Z1116,(R Z4864 u72 72),Z1116,Z1116⟩,⟨Z1966,Z5964,Z1966,Z1966⟩,⟨Z2763,Z7123,Z2763,Z2763⟩⟩,⟨⟨Z491,Z4052,Z491,Z491⟩,⟨Z1236,Z5091,Z1236,Z1236⟩,⟨Z2189,Z6248,Z2189,Z2189⟩,⟨Z2876,Z7507,Z2876,Z2876⟩⟩,⟨⟨Z599,Z4428,Z599,Z599⟩,⟨Z1442,Z5294,Z1442,Z1442⟩,⟨(R u109 Z2322 109),(R (R Z6582 u35 35) u99 99),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3092 124),(R (R Z7769 u35 35) u99 99),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3493,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z967 84),(R Z4769 u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1650,(R (R Z5696 u62 62) u126 126),Z1650,Z1650⟩,⟨(R u49 (R u34 Z2530 34) 49),Z6862,(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩⟩,⟨⟨Z340,Z3818,Z340,Z340⟩,⟨Z1143,Z4910,Z1143,Z1143⟩,⟨(R u103 Z2027 103),Z6004,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2810 u39 39),Z7227,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z511,Z4124,Z511,Z511⟩,⟨Z1309,Z5138,Z1309,Z1309⟩,⟨(R Z2240 u99 99),Z6388,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u49 Z2895 49),(R (R Z7599 u35 35) u99 99),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4520,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 Z1458 124),(R (R Z5441 u62 62) u126 126),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2362 109),Z6632,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7787 u35 35) u99 99),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3540,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1025 84),(R Z4809 u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1818,(R (R Z5745 u62 62) u126 126),Z1818,Z1818⟩,⟨(R u49 Z2590 49),Z6927,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z363,Z3881,Z363,Z363⟩,⟨Z1180,Z4979,Z1180,Z1180⟩,⟨(R u103 Z2057 103),Z6057,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2835,(R (R Z7264 u35 35) u99 99),Z2835,Z2835⟩⟩,⟨⟨Z550,Z4200,Z550,Z550⟩,⟨Z1355,Z5177,Z1355,Z1355⟩,⟨Z2269,Z6449,Z2269,Z2269⟩,⟨(R u124 Z2988 124),(R (R Z7655 u35 35) u99 99),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z767,Z4576,Z767,Z767⟩,⟨(R u93 Z1494 93),(R (R Z5508 u62 62) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6739 u35 35) u99 99),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3328,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u16 Z792 16),(R (R Z4716 u62 62) u126 126),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u29 Z1554 29),Z5588,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),Z6778,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z247,Z3615,Z247,Z247⟩,⟨(R u93 Z1070 93),(R Z4843 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1906 109),(R (R Z5858 u62 62) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z2671 124),Z7095,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z471,(R Z4010 u72 72),Z471,Z471⟩,⟨Z1216,(R (R Z5052 u62 62) u126 126),Z1216,Z1216⟩,⟨Z2136,Z6180,Z2136,Z2136⟩,⟨Z2864,Z7352,Z2864,Z2864⟩⟩,⟨⟨(R u16 Z576 16),Z4356,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1410,Z5254,Z1410,Z1410⟩,⟨(R u45 Z2302 45),Z6516,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3079 124),(R (R Z7700 u35 35) u99 99),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3451,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z921 84),(R Z4753 u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1593 93),(R (R Z5648 u62 62) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2517 113),Z6835,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3758,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1124,(R Z4872 u72 72),Z1124,Z1124⟩,⟨Z1974,Z5976,Z1974,Z1974⟩,⟨Z2773,(R (R Z7143 u35 35) u99 99),Z2773,Z2773⟩⟩,⟨⟨Z498,Z4068,Z498,Z498⟩,⟨(R u84 Z1245 84),Z5103,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R Z2213 u35 35),Z6266,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z2881,(R (R Z7532 u35 35) u99 99),Z2881,Z2881⟩⟩,⟨⟨Z606,(R (R Z4464 u62 62) u126 126),Z606,Z606⟩,⟨(R u124 Z1446 124),Z5303,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2326 109),(R (R Z6590 u35 35) u99 99),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3096 124),(R (R Z7774 u35 35) u99 99),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3500,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z979,(R Z4774 u72 72),Z979,Z979⟩,⟨(R Z1656 u80 80),Z5712,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2550 113),Z6867,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3829,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1147,Z4922,Z1147,Z1147⟩,⟨Z2041,Z6016,Z2041,Z2041⟩,⟨(R u103 Z2819 103),Z7235,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z519,Z4142,Z519,Z519⟩,⟨Z1323,Z5144,Z1323,Z1323⟩,⟨Z2244,Z6404,Z2244,Z2244⟩,⟨(R u113 Z2933 113),Z7605,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z696,Z4536,Z696,Z696⟩,⟨(R u29 Z1477 29),Z5460,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2386 45),Z6648,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3233,(R (R Z7793 u35 35) u99 99),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3547,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z1029 84),(R Z4815 u72 72),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u34 Z1832 34),(R (R Z5759 u62 62) u126 126),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u113 Z2612 113),Z6977,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3885,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1190,(R (R Z5000 u62 62) u126 126),Z1190,Z1190⟩,⟨(R u103 Z2062 103),Z6076,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2844,Z7272,Z2844,Z2844⟩⟩,⟨⟨Z557,Z4228,Z557,Z557⟩,⟨Z1359,(R (R Z5185 u62 62) u126 126),Z1359,Z1359⟩,⟨(R u124 Z2274 124),(R (R Z6460 u35 35) u99 99),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3016,(R (R Z7659 u35 35) u99 99),Z3016,Z3016⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4616 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1498 93),(R (R Z5530 u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u16 Z2454 16),Z6748,(R u16 Z2454 16),(R u16 Z2454 16)⟩,Z3284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3351,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u16 Z796 16),(R Z4733 u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1565 29),Z5599,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 (R Z2505 u33 33) 49),(R (R Z6809 u35 35) u99 99),(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩⟩,⟨⟨Z267,Z3633,Z267,Z267⟩,⟨(R u93 Z1083 93),(R Z4852 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u34 Z1936 34),(R (R Z5871 u62 62) u126 126),(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u49 Z2682 49),Z7111,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z478,(R Z4028 u72 72),Z478,Z478⟩,⟨(R Z1224 u20 20),Z5064,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2166,(R (R Z6198 u35 35) u99 99),Z2166,Z2166⟩,⟨Z2868,(R (R Z7367 u35 35) u99 99),Z2868,Z2868⟩⟩,⟨⟨Z581,Z4378,Z581,Z581⟩,⟨Z1416,Z5262,Z1416,Z1416⟩,⟨(R u109 Z2314 109),Z6528,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3084 124),Z7705,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3460,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u84 Z925 84),(R Z4757 u72 72),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1606,Z5656,Z1606,Z1606⟩,⟨(R u113 Z2521 113),(R (R Z6850 u35 35) u99 99),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3774,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1134,(R (R (R Z4892 u62 62) u72 72) u126 126),Z1134,Z1134⟩,⟨(R u103 Z2007 103),Z5984,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2782 u126 126),Z7147,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z502,Z4088,Z502,Z502⟩,⟨(R u93 Z1281 93),(R (R Z5113 u62 62) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2219,Z6356,Z2219,Z2219⟩,⟨Z2886,Z7567,Z2886,Z2886⟩⟩,⟨⟨(R Z613 u80 80),Z4488,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u84 Z1450 84),(R (R Z5312 u62 62) u126 126),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2331 45),(R (R Z6598 u35 35) u99 99),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3101 124),(R (R Z7778 u35 35) u99 99),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3506,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1017 84),(R Z4780 u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5723 u62 62) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2557 113),Z6875,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z354,Z3850,Z354,Z354⟩,⟨Z1158,(R (R Z4935 u62 62) u126 126),Z1158,Z1158⟩,⟨Z2045,Z6026,Z2045,Z2045⟩,⟨(R u103 Z2823 103),Z7241,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z541,Z4156,Z541,Z541⟩,⟨Z1343,Z5150,Z1343,Z1343⟩,⟨Z2251,Z6420,Z2251,Z2251⟩,⟨Z2946,Z7635,Z2946,Z2946⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4548 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1486 93),(R (R Z5471 u62 62) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),Z6680,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3242,Z7797,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3575,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1033 84),(R Z4822 u72 72),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1836,(R (R Z5788 u62 62) u126 126),Z1836,Z1836⟩,⟨Z2628,Z6987,Z2628,Z2628⟩⟩,⟨⟨(R u16 Z373 16),(R Z3978 u72 72),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1196,Z5008,Z1196,Z1196⟩,⟨Z2070,Z6092,Z2070,Z2070⟩,⟨Z2849,Z7320,Z2849,Z2849⟩⟩,⟨⟨Z562,Z4240,Z562,Z562⟩,⟨Z1370,(R (R Z5192 u62 62) u126 126),Z1370,Z1370⟩,⟨(R u124 Z2278 124),Z6472,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3026 124),Z7665,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u16 Z780 16),Z4660,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1502 29),Z5538,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2467,Z6756,Z2467,Z2467⟩,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3373,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4738 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1569 29),(R (R Z5606 u62 62) u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2509 113),Z6822,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z281,Z3672,Z281,Z281⟩,⟨Z1107,(R Z4858 u72 72),Z1107,Z1107⟩,⟨Z1953,Z5956,Z1953,Z1953⟩,⟨Z2731,Z7116,Z2731,Z2731⟩⟩,⟨⟨Z485,(R Z4036 u72 72),Z485,Z485⟩,⟨Z1229,(R (R Z5071 u62 62) u126 126),Z1229,Z1229⟩,⟨(R Z2184 u98 98),Z6224,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2872,Z7375,Z2872,Z2872⟩⟩,⟨⟨Z585,Z4402,Z585,Z585⟩,⟨(R (R Z1438 u20 20) u60 60),Z5267,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2318 109),(R (R Z6574 u35 35) u99 99),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3088 124),Z7711,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3465,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,(R Z4763 u72 72),Z936,Z936⟩,⟨(R u16 Z1626 16),Z5675,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2526 49),(R (R Z6854 u35 35) u99 99),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z317,Z3797,Z317,Z317⟩,⟨Z1138,(R (R (R Z4903 u62 62) u72 72) u126 126),Z1138,Z1138⟩,⟨(R u103 Z2019 103),(R (R Z5994 u35 35) u99 99),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2786 u126 126),Z7153,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z507,(R (R Z4114 u62 62) u126 126),Z507,Z507⟩,⟨(R u93 Z1293 93),(R (R Z5125 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2236 u99 99),Z6376,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2890,Z7576,Z2890,Z2890⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4506 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z5429 u62 62) u126 126),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2356 109),Z6612,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3105,(R (R Z7782 u35 35) u99 99),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3533,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1021 84),(R Z4800 u72 72),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u34 (R Z1733 u33 33) 34),(R (R Z5736 u62 62) u126 126),(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u49 Z2577 49),(R (R Z6908 u35 35) u99 99),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z359,Z3866,Z359,Z359⟩,⟨Z1170,(R (R Z4964 u62 62) u126 126),Z1170,Z1170⟩,⟨Z2049,Z6048,Z2049,Z2049⟩,⟨(R u103 Z2830 103),(R (R Z7258 u35 35) u99 99),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z545,Z4176,Z545,Z545⟩,⟨Z1350,(R (R Z5163 u62 62) u126 126),Z1350,Z1350⟩,⟨Z2260,Z6434,Z2260,Z2260⟩,⟨(R u124 Z2975 124),Z7642,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z724,Z4564,Z724,Z724⟩,⟨(R u93 Z1490 93),(R (R Z5497 u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6722 u35 35) u99 99),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3259,Z7809,Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z194,Z3585,Z194,Z194⟩,⟨(R u84 Z1037 84),(R Z4828 u72 72),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1862,(R (R Z5809 u62 62) u126 126),Z1862,Z1862⟩,⟨(R (R Z2652 u20 20) u60 60),Z7009,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3990 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1201,Z5016,Z1201,Z1201⟩,⟨(R u45 Z2084 45),Z6122,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2855,Z7335,Z2855,Z2855⟩⟩,⟨⟨(R u16 Z566 16),Z4314,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1386,Z5230,Z1386,Z1386⟩,⟨Z2283,Z6480,Z2283,Z2283⟩,⟨(R u124 Z3031 124),Z7679,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u16 Z784 16),Z4680,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u29 Z1508 29),Z5568,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2475,Z6768,Z2475,Z2475⟩,(R u124 Z3309 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3323,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u16 Z789 16),(R (R Z4702 u62 62) u126 126),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1532 93),(R (R Z5582 u62 62) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2485 u80 80),Z6774,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z232 65),Z3596,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1042,(R Z4839 u72 72),Z1042,Z1042⟩,⟨(R Z1869 u99 99),(R (R Z5848 u62 62) u126 126),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u124 Z2665 124),Z7048,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z459,(R Z4005 u72 72),Z459,Z459⟩,⟨Z1210,Z5047,Z1210,Z1210⟩,⟨(R u109 Z2122 109),Z6154,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2861,Z7346,Z2861,Z2861⟩⟩,⟨⟨Z573,Z4334,Z573,Z573⟩,⟨Z1407,(R (R Z5245 u62 62) u126 126),Z1407,Z1407⟩,⟨(R u124 Z2288 124),(R (R Z6500 u35 35) u99 99),(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3037,(R (R Z7697 u35 35) u99 99),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3392,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z906 u20 20),(R (R (R Z4749 u62 62) u72 72) u126 126),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1590 93),(R (R Z5636 u62 62) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),Z6831,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z292,Z3726,Z292,Z292⟩,⟨Z1117,(R (R (R Z4866 u62 62) u72 72) u126 126),Z1117,Z1117⟩,⟨(R Z1971 u98 98),Z5966,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2764,Z7127,Z2764,Z2764⟩⟩,⟨⟨Z492,Z4054,Z492,Z492⟩,⟨(R u84 Z1238 84),Z5092,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2199,Z6252,Z2199,Z2199⟩,⟨Z2877,Z7511,Z2877,Z2877⟩⟩,⟨⟨Z600,Z4430,Z600,Z600⟩,⟨(R u124 Z1443 124),(R (R Z5296 u62 62) u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2323 109),(R (R Z6584 u35 35) u99 99),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3093 124),(R (R Z7770 u35 35) u99 99),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z968 84),(R Z4770 u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1653 u80 80),(R (R Z5700 u62 62) u126 126),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2531 49),Z6863,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3823,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1144,Z4911,Z1144,Z1144⟩,⟨(R u103 (R Z2028 u99 99) 103),Z6008,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨(R Z2813 u39 39),(R (R Z7229 u35 35) u99 99),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z512,Z4134,Z512,Z512⟩,⟨Z1315,Z5139,Z1315,Z1315⟩,⟨(R Z2241 u99 99),Z6392,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u113 Z2921 113),(R (R Z7601 u35 35) u99 99),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4528,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z5452 u62 62) u126 126),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2364 109),Z6636,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3211,(R (R Z7789 u35 35) u99 99),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3542,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1026 84),(R (R (R Z4811 u62 62) u72 72) u126 126),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u34 Z1829 34),(R (R Z5748 u62 62) u126 126),(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u113 Z2602 113),(R (R Z6973 u35 35) u99 99),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3882,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1181,Z4980,Z1181,Z1181⟩,⟨(R u103 Z2058 103),(R (R Z6066 u35 35) u99 99),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2840,Z7265,Z2840,Z2840⟩⟩,⟨⟨Z551,Z4210,Z551,Z551⟩,⟨Z1356,Z5179,Z1356,Z1356⟩,⟨(R u124 Z2271 124),Z6451,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R Z2997 u126 126),(R (R Z7656 u35 35) u99 99),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4584 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1495 93),Z5514,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2424 109),Z6740,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3333,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u16 Z793 16),Z4720,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1555 29),Z5591,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2492 49),(R (R Z6797 u35 35) u99 99),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z261,Z3617,Z261,Z261⟩,⟨(R u93 Z1076 93),(R (R (R Z4847 u62 62) u72 72) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5862 u62 62) u126 126),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 (R u84 Z2672 84) 124),Z7099,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z472,(R Z4012 u72 72),Z472,Z472⟩,⟨Z1217,(R (R Z5056 u62 62) u126 126),Z1217,Z1217⟩,⟨(R u34 Z2150 34),Z6184,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z2865,(R (R Z7362 u35 35) u99 99),Z2865,Z2865⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4362 u62 62) u126 126),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1411,(R (R Z5256 u62 62) u126 126),Z1411,Z1411⟩,⟨(R u45 Z2303 45),Z6524,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3080 124),(R (R Z7702 u35 35) u99 99),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3452,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z922 84),(R Z4754 u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1594 93),(R (R Z5652 u62 62) u126 126),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2518 113),Z6838,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3762,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1127,(R (R (R Z4874 u62 62) u72 72) u126 126),Z1127,Z1127⟩,⟨(R Z1975 u98 98),Z5978,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2776,(R (R Z7144 u35 35) u99 99),Z2776,Z2776⟩⟩,⟨⟨Z499,Z4078,Z499,Z499⟩,⟨(R Z1251 u72 72),Z5104,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2214 u35 35),Z6276,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z2882,(R (R Z7533 u35 35) u99 99),Z2882,Z2882⟩⟩,⟨⟨Z607,Z4472,Z607,Z607⟩,⟨(R u84 Z1447 84),(R (R Z5305 u62 62) u126 126),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2328 109),(R (R Z6592 u35 35) u99 99),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3097 124),(R (R Z7775 u35 35) u99 99),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3501,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z980,(R Z4775 u72 72),Z980,Z980⟩,⟨(R Z1657 u80 80),(R (R Z5715 u62 62) u126 126),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2552 113),Z6868,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3830,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1148,Z4926,Z1148,Z1148⟩,⟨Z2042,Z6018,Z2042,Z2042⟩,⟨Z2820,Z7237,Z2820,Z2820⟩⟩,⟨⟨Z522,Z4146,Z522,Z522⟩,⟨Z1327,(R (R Z5146 u62 62) u126 126),Z1327,Z1327⟩,⟨Z2246,Z6408,Z2246,Z2246⟩,⟨(R u113 Z2934 113),Z7607,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z714,Z4538,Z714,Z714⟩,⟨(R u29 Z1483 29),(R (R Z5462 u62 62) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2394 45),Z6656,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3234,(R (R Z7794 u35 35) u99 99),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3564,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1030 84),(R Z4816 u72 72),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u34 Z1833 34),(R (R Z5772 u62 62) u126 126),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u113 Z2614 113),Z6978,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3886,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1191,Z5002,Z1191,Z1191⟩,⟨(R u103 Z2064 103),Z6078,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2845,Z7291,Z2845,Z2845⟩⟩,⟨⟨Z559,Z4232,Z559,Z559⟩,⟨Z1360,Z5186,Z1360,Z1360⟩,⟨Z2275,Z6464,Z2275,Z2275⟩,⟨Z3018,Z7660,Z3018,Z3018⟩⟩,⟨⟨Z776,Z4620,Z776,Z776⟩,⟨(R u93 Z1499 93),Z5532,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u16 Z2455 16),Z6752,(R u16 Z2455 16),(R u16 Z2455 16)⟩,(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3352,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u16 Z797 16),(R Z4734 u72 72),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u29 Z1566 29),Z5601,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2506 113),Z6811,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z268,Z3635,Z268,Z268⟩,⟨Z1091,(R Z4854 u72 72),Z1091,Z1091⟩,⟨(R u34 Z1937 34),Z5938,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u113 Z2708 113),Z7112,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z480,(R Z4030 u72 72),Z480,Z480⟩,⟨(R Z1226 u20 20),Z5066,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2172,(R (R Z6200 u35 35) u99 99),Z2172,Z2172⟩,⟨Z2869,(R (R Z7368 u35 35) u99 99),Z2869,Z2869⟩⟩,⟨⟨(R u16 Z582 16),Z4380,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1419,Z5263,Z1419,Z1419⟩,⟨(R u109 Z2315 109),Z6530,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3085 124),Z7706,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3462,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z926,(R Z4758 u72 72),Z926,Z926⟩,⟨(R u16 Z1623 16),Z5657,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2523 49),(R (R Z6851 u35 35) u99 99),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z300,Z3793,Z300,Z300⟩,⟨Z1135,(R Z4894 u72 72),Z1135,Z1135⟩,⟨(R u103 Z2011 103),Z5985,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2783,Z7148,Z2783,Z2783⟩⟩,⟨⟨Z503,Z4096,Z503,Z503⟩,⟨(R u93 Z1286 93),Z5116,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2222,Z6360,Z2222,Z2222⟩,⟨Z2887,(R (R Z7569 u35 35) u99 99),Z2887,Z2887⟩⟩,⟨⟨(R Z614 u80 80),Z4494,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1451,Z5420,Z1451,Z1451⟩,⟨(R u45 Z2333 45),(R (R Z6600 u35 35) u99 99),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3102 124),(R (R Z7779 u35 35) u99 99),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3527,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1018 84),(R (R (R Z4782 u62 62) u72 72) u126 126),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u34 Z1723 34),Z5724,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R Z2574 u98 98),Z6877,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨(R u16 Z355 16),Z3854,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1161,Z4955,Z1161,Z1161⟩,⟨Z2046,Z6028,Z2046,Z2046⟩,⟨(R u103 Z2827 103),Z7243,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z542,Z4164,Z542,Z542⟩,⟨Z1346,(R (R Z5155 u62 62) u126 126),Z1346,Z1346⟩,⟨Z2253,Z6424,Z2253,Z2253⟩,⟨(R (R Z2969 u60 60) u62 62),Z7638,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R Z720 u80 80),Z4552,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1487 93),Z5476,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6704,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3245,Z7798,Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z182,Z3578,Z182,Z182⟩,⟨(R u84 Z1034 84),(R (R (R Z4824 u62 62) u72 72) u126 126),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1837,(R (R Z5800 u62 62) u126 126),Z1837,Z1837⟩,⟨(R Z2649 u60 60),(R (R Z7002 u35 35) u99 99),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z376,(R Z3980 u72 72),Z376,Z376⟩,⟨Z1197,(R (R Z5010 u62 62) u126 126),Z1197,Z1197⟩,⟨Z2073,Z6106,Z2073,Z2073⟩,⟨Z2851,Z7324,Z2851,Z2851⟩⟩,⟨⟨Z563,(R (R Z4246 u62 62) u126 126),Z563,Z563⟩,⟨Z1375,Z5218,Z1375,Z1375⟩,⟨Z2279,Z6473,Z2279,Z2279⟩,⟨(R u124 Z3028 124),Z7666,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4666 u62 62) u126 126),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1503 29),(R (R Z5540 u62 62) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2469,Z6757,Z2469,Z2469⟩,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3375,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4740 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1580 93),Z5607,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2510 113),Z6824,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z282,Z3677,Z282,Z282⟩,⟨Z1108,(R Z4859 u72 72),Z1108,Z1108⟩,⟨Z1954,Z5958,Z1954,Z1954⟩,⟨Z2734,Z7117,Z2734,Z2734⟩⟩,⟨⟨Z486,(R (R (R Z4042 u62 62) u72 72) u126 126),Z486,Z486⟩,⟨Z1231,Z5072,Z1231,Z1231⟩,⟨(R Z2186 u98 98),Z6240,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2873,Z7376,Z2873,Z2873⟩⟩,⟨⟨Z593,Z4408,Z593,Z593⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5275 u62 62) u126 126),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2319 109),(R (R Z6576 u35 35) u99 99),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3089 124),Z7714,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3488,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z958 u20 20),(R Z4764 u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1628,(R (R Z5678 u62 62) u126 126),Z1628,Z1628⟩,⟨(R u49 Z2527 49),(R (R Z6855 u35 35) u99 99),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z321,Z3799,Z321,Z321⟩,⟨Z1139,Z4904,Z1139,Z1139⟩,⟨(R u103 (R Z2024 u99 99) 103),(R (R Z5996 u35 35) u99 99),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2787,Z7177,Z2787,Z2787⟩⟩,⟨⟨Z508,(R (R Z4116 u62 62) u126 126),Z508,Z508⟩,⟨(R u93 Z1299 93),Z5131,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2237 u99 99),Z6378,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2891,Z7577,Z2891,Z2891⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4508 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u124 Z1455 124),Z5432,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2357 109),Z6616,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7784 u35 35) u99 99),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3536,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1022 84),(R Z4802 u72 72),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u34 (R Z1735 u33 33) 34),(R (R Z5741 u62 62) u126 126),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u49 Z2579 49),Z6909,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z360,Z3868,Z360,Z360⟩,⟨Z1171,Z4968,Z1171,Z1171⟩,⟨Z2050,Z6050,Z2050,Z2050⟩,⟨Z2831,(R (R Z7259 u35 35) u99 99),Z2831,Z2831⟩⟩,⟨⟨Z546,(R (R Z4182 u62 62) u126 126),Z546,Z546⟩,⟨Z1352,Z5172,Z1352,Z1352⟩,⟨(R Z2265 u60 60),Z6436,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u124 Z2976 124),(R (R Z7652 u35 35) u99 99),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u16 Z729 16),Z4568,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1491 93),Z5499,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2420 109),Z6723,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3260,Z7811,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3589,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1038 84),(R Z4829 u72 72),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R (R Z1865 u98 98) u99 99),(R (R Z5812 u62 62) u126 126),(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩,⟨(R (R Z2653 u20 20) u60 60),Z7010,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3992 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1203,(R (R Z5019 u62 62) u126 126),Z1203,Z1203⟩,⟨(R u109 Z2110 109),Z6125,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2856,Z7341,Z2856,Z2856⟩⟩,⟨⟨Z568,Z4316,Z568,Z568⟩,⟨Z1394,(R (R Z5233 u62 62) u126 126),Z1394,Z1394⟩,⟨(R u124 Z2284 124),Z6484,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u124 Z3032 124),Z7681,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z4686 u62 62) u126 126),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1527 93),(R (R Z5570 u62 62) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2478,(R (R Z6770 u35 35) u99 99),Z2478,Z2478⟩,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3325,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u16 Z790 16),(R (R Z4704 u62 62) u126 126),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1534 93),(R (R Z5586 u62 62) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2486 u80 80),Z6775,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u65 Z233 65),Z3613,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1044 29),(R Z4840 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1870 u98 98),(R (R Z5852 u62 62) u126 126),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u124 Z2668 124),Z7056,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z465,(R Z4006 u72 72),Z465,Z465⟩,⟨Z1211,(R (R Z5049 u62 62) u126 126),Z1211,Z1211⟩,⟨(R u109 Z2128 109),Z6156,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2862,Z7348,Z2862,Z2862⟩⟩,⟨⟨Z574,Z4352,Z574,Z574⟩,⟨Z1408,Z5247,Z1408,Z1408⟩,⟨(R u45 Z2297 45),Z6501,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3038,(R (R Z7698 u35 35) u99 99),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3395,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z907 u20 20),(R Z4750 u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1591 93),(R (R Z5641 u62 62) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2515 113),Z6832,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z293,Z3729,Z293,Z293⟩,⟨Z1119,(R Z4867 u72 72),Z1119,Z1119⟩,⟨(R Z1972 u98 98),Z5968,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2770,(R (R Z7138 u35 35) u99 99),Z2770,Z2770⟩⟩,⟨⟨Z496,Z4056,Z496,Z496⟩,⟨(R u84 Z1240 84),Z5098,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R Z2210 u35 35),(R (R Z6258 u35 35) u99 99),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2878,(R (R Z7513 u35 35) u99 99),Z2878,Z2878⟩⟩,⟨⟨Z601,Z4450,Z601,Z601⟩,⟨(R u84 Z1444 84),Z5299,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2324 109),(R (R Z6586 u35 35) u99 99),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3094 124),(R (R Z7771 u35 35) u99 99),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨Z88,Z3496,Z88,Z88⟩,⟨(R u84 Z969 84),(R Z4772 u72 72),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1654,(R (R Z5703 u62 62) u126 126),Z1654,Z1654⟩,⟨(R u49 (R u34 Z2532 34) 49),Z6864,(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3826,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1145,Z4916,Z1145,Z1145⟩,⟨(R u103 (R Z2029 u99 99) 103),Z6012,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u103 Z2816 103),Z7231,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z516,Z4136,Z516,Z516⟩,⟨Z1321,Z5141,Z1321,Z1321⟩,⟨Z2242,Z6396,Z2242,Z2242⟩,⟨(R u113 Z2927 113),(R (R Z7603 u35 35) u99 99),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z671,Z4532,Z671,Z671⟩,⟨(R u29 Z1468 29),Z5455,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2383 45),Z6640,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3216,(R (R Z7790 u35 35) u99 99),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3545,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1027 84),(R Z4813 u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u34 Z1830 34),(R (R Z5752 u62 62) u126 126),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u113 Z2603 113),Z6974,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z365,Z3883,Z365,Z365⟩,⟨Z1184,Z4981,Z1184,Z1184⟩,⟨(R u103 Z2059 103),(R (R Z6068 u35 35) u99 99),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2841,Z7267,Z2841,Z2841⟩⟩,⟨⟨Z555,Z4212,Z555,Z555⟩,⟨Z1357,(R (R Z5181 u62 62) u126 126),Z1357,Z1357⟩,⟨Z2272,Z6452,Z2272,Z2272⟩,⟨Z2999,(R (R Z7657 u35 35) u99 99),Z2999,Z2999⟩⟩,⟨⟨(R Z772 u80 80),Z4596,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z5519 u62 62) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2435,Z6741,Z2435,Z2435⟩,Z3273⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3335,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u16 Z794 16),(R (R Z4730 u62 62) u126 126),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u29 Z1557 29),(R (R Z5596 u62 62) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2496 49),Z6799,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z262,Z3619,Z262,Z262⟩,⟨(R u93 Z1077 93),(R Z4849 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5864 u62 62) u126 126),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z7107,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z475,(R Z4016 u72 72),Z475,Z475⟩,⟨Z1221,Z5059,Z1221,Z1221⟩,⟨(R u34 Z2151 34),Z6188,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z2866,(R (R Z7363 u35 35) u99 99),Z2866,Z2866⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4364 u62 62) u126 126),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1413,Z5259,Z1413,Z1413⟩,⟨(R u45 Z2305 45),Z6525,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3082 124),(R (R Z7703 u35 35) u99 99),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3455,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u84 Z923 84),(R Z4755 u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1595 93),Z5653,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2519 113),(R (R Z6848 u35 35) u99 99),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3763,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1132,(R Z4885 u72 72),Z1132,Z1132⟩,⟨(R Z1976 u98 98),Z5980,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2779,Z7145,Z2779,Z2779⟩⟩,⟨⟨Z500,Z4080,Z500,Z500⟩,⟨Z1254,Z5110,Z1254,Z1254⟩,⟨(R Z2215 u35 35),Z6284,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z2883,(R (R Z7537 u35 35) u99 99),Z2883,Z2883⟩⟩,⟨⟨Z611,Z4474,Z611,Z611⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5306,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2329,(R (R Z6594 u35 35) u99 99),Z2329,Z2329⟩,⟨(R u124 Z3098 124),(R (R Z7776 u35 35) u99 99),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3503,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z988,(R Z4777 u72 72),Z988,Z988⟩,⟨(R Z1658 u80 80),Z5718,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2553 113),Z6869,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3847,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1154,Z4932,Z1154,Z1154⟩,⟨Z2043,Z6020,Z2043,Z2043⟩,⟨(R u103 Z2821 103),(R (R Z7239 u35 35) u99 99),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z531,Z4148,Z531,Z531⟩,⟨Z1330,Z5147,Z1330,Z1330⟩,⟨Z2247,(R (R Z6414 u35 35) u99 99),Z2247,Z2247⟩,⟨(R u113 Z2939 113),Z7611,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z715,Z4540,Z715,Z715⟩,⟨(R u93 Z1484 93),Z5464,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),Z6658,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3235,(R (R Z7795 u35 35) u99 99),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z176,Z3572,Z176,Z176⟩,⟨(R u84 Z1031 84),(R Z4819 u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u34 Z1834 34),(R (R Z5781 u62 62) u126 126),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u113 Z2616 113),Z6981,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3922,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1193,Z5005,Z1193,Z1193⟩,⟨Z2067,Z6084,Z2067,Z2067⟩,⟨Z2846,(R (R Z7311 u35 35) u99 99),Z2846,Z2846⟩⟩,⟨⟨Z560,Z4234,Z560,Z560⟩,⟨Z1368,(R (R Z5188 u62 62) u126 126),Z1368,Z1368⟩,⟨(R u124 Z2276 124),Z6468,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3021 u60 60),Z7661,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u16 Z778 16),Z4652,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1500,Z5535,Z1500,Z1500⟩,⟨Z2456,Z6753,Z2456,Z2456⟩,(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3357,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4736 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),Z5602,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),(R (R Z6820 u35 35) u99 99),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z270,Z3639,Z270,Z270⟩,⟨Z1095,(R Z4855 u72 72),Z1095,Z1095⟩,⟨(R u34 Z1943 34),Z5946,(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u113 Z2713 113),Z7113,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z482,(R Z4032 u72 72),Z482,Z482⟩,⟨(R Z1227 u20 20),Z5068,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2175,Z6208,Z2175,Z2175⟩,⟨Z2870,(R (R Z7369 u35 35) u99 99),Z2870,Z2870⟩⟩,⟨⟨(R u16 Z583 16),Z4386,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5264,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2316 109),(R (R Z6570 u35 35) u99 99),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3086 124),Z7707,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3463,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z927,(R Z4759 u72 72),Z927,Z927⟩,⟨Z1624,(R (R Z5661 u62 62) u126 126),Z1624,Z1624⟩,⟨(R u49 Z2524 49),(R (R Z6852 u35 35) u99 99),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z305,Z3794,Z305,Z305⟩,⟨Z1136,(R (R (R Z4896 u62 62) u72 72) u126 126),Z1136,Z1136⟩,⟨(R u103 Z2012 103),Z5986,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R Z2784 u126 126),Z7150,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z504,Z4102,Z504,Z504⟩,⟨(R u93 Z1287 93),Z5117,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2225,(R (R Z6366 u35 35) u99 99),Z2225,Z2225⟩,⟨Z2888,Z7570,Z2888,Z2888⟩⟩,⟨⟨(R Z616 u80 80),Z4498,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u124 Z1452 124),Z5426,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2334 45),Z6604,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3103 124),(R (R Z7780 u35 35) u99 99),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3528,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1019 84),(R Z4783 u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u34 Z1725 34),Z5733,(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨Z2575,Z6880,Z2575,Z2575⟩⟩,⟨⟨Z356,Z3855,Z356,Z356⟩,⟨Z1167,Z4961,Z1167,Z1167⟩,⟨Z2047,Z6036,Z2047,Z2047⟩,⟨Z2828,Z7247,Z2828,Z2828⟩⟩,⟨⟨Z543,Z4170,Z543,Z543⟩,⟨Z1347,Z5160,Z1347,Z1347⟩,⟨Z2255,Z6426,Z2255,Z2255⟩,⟨(R Z2970 u60 60),Z7640,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z721 u80 80),Z4554,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1488 93),(R (R Z5479 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2411 109),Z6719,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3255,Z7802,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3581,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1035 84),(R Z4826 u72 72),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1838,(R (R Z5805 u62 62) u126 126),Z1838,Z1838⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z7003 u35 35) u99 99),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3982 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1199,Z5014,Z1199,Z1199⟩,⟨(R Z2082 u72 72),Z6118,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2852,Z7332,Z2852,Z2852⟩⟩,⟨⟨Z564,(R (R Z4248 u62 62) u126 126),Z564,Z564⟩,⟨Z1380,(R (R Z5220 u62 62) u126 126),Z1380,Z1380⟩,⟨(R u124 Z2280 124),Z6475,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3029 124),Z7668,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4668 u62 62) u126 126),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u29 Z1505 29),(R (R Z5549 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2472,Z6759,Z2472,Z2472⟩,(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3378,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4741 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),Z5608,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),Z6825,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z283,Z3691,Z283,Z283⟩,⟨Z1111,(R Z4862 u72 72),Z1111,Z1111⟩,⟨Z1964,Z5960,Z1964,Z1964⟩,⟨Z2750,Z7120,Z2750,Z2750⟩⟩,⟨⟨Z488,(R (R (R Z4044 u62 62) u72 72) u126 126),Z488,Z488⟩,⟨(R u84 Z1232 84),Z5089,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z2187 u98 98),Z6242,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2874,Z7501,Z2874,Z2874⟩⟩,⟨⟨Z594,(R (R Z4414 u62 62) u126 126),Z594,Z594⟩,⟨Z1440,Z5280,Z1440,Z1440⟩,⟨(R u109 Z2320 109),(R (R Z6578 u35 35) u99 99),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3090 124),Z7724,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3489,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z959 u20 20),(R (R (R Z4766 u62 62) u72 72) u126 126),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1639,(R (R Z5691 u62 62) u126 126),Z1639,Z1639⟩,⟨(R u49 (R u34 Z2528 34) 49),Z6857,(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3800,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1140,Z4906,Z1140,Z1140⟩,⟨(R u103 (R Z2025 u99 99) 103),Z6000,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2796,(R (R Z7179 u35 35) u99 99),Z2796,Z2796⟩⟩,⟨⟨Z509,Z4120,Z509,Z509⟩,⟨Z1304,(R (R Z5136 u62 62) u126 126),Z1304,Z1304⟩,⟨Z2238,Z6380,Z2238,Z2238⟩,⟨Z2892,(R (R Z7597 u35 35) u99 99),Z2892,Z2892⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4514,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u84 Z1456 84),Z5434,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2359 109),Z6620,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7785 u35 35) u99 99),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z141,Z3538,Z141,Z141⟩,⟨(R u84 Z1023 84),(R Z4803 u72 72),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5742,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u49 Z2586 49),Z6910,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3875,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1172,Z4975,Z1172,Z1172⟩,⟨(R Z2051 u39 39),Z6052,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2832 103),(R (R Z7262 u35 35) u99 99),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z547,(R (R Z4184 u62 62) u126 126),Z547,Z547⟩,⟨Z1353,Z5174,Z1353,Z1353⟩,⟨(R Z2267 u60 60),Z6440,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z2986 124),(R (R Z7653 u35 35) u99 99),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u16 Z731 16),Z4570,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u93 Z1492 93),(R (R Z5501 u62 62) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2421 109),Z6724,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3261,Z7817,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3591,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1039 84),(R Z4831 u72 72),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R (R Z1866 u98 98) u99 99),(R (R Z5816 u62 62) u126 126),(R (R Z1866 u98 98) u99 99),(R (R Z1866 u98 98) u99 99)⟩,⟨(R (R Z2654 u20 20) u60 60),Z7011,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3996 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1204,(R (R Z5027 u62 62) u126 126),Z1204,Z1204⟩,⟨(R u109 Z2115 109),(R (R Z6134 u35 35) u99 99),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2858,Z7342,Z2858,Z2858⟩⟩,⟨⟨(R u16 Z570 16),Z4326,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1396,Z5235,Z1396,Z1396⟩,⟨(R u124 Z2285 124),Z6488,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3033 124),Z7684,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4688 u62 62) u126 126),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1528 93),(R (R Z5575 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2482,Z6771,Z2482,Z2482⟩,(R Z3314 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29975 ok29975)
