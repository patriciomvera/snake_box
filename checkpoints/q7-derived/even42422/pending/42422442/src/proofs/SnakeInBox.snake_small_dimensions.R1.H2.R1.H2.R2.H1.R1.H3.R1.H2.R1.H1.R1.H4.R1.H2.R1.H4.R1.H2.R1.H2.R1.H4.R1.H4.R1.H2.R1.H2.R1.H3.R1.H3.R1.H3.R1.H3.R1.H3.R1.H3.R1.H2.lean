import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s11572 : Store4 := (node (node (node (node (node (lf 1161938600137375748) (lf 4228309023) (lf 3162467) (lf 7305703376888051138596)) (node (lf 5436219407) (lf 16309199059) (lf 138550008840236) (lf 5436219407)) (node (lf 1368229) (lf 17114587351) (lf 1062934734277804054) (lf 1368229)) (node (lf 31339638464533) (lf 2023543) (lf 6789194529629104635916) (lf 31339638464533))) (node (node (lf 13221601413) (lf 5704884293) (lf 94568469331996) (lf 9002893910262034235440)) (node (lf 1237015) (lf 65426780905495) (lf 139650057355316) (lf 1237015)) (node (lf 1053937981860438154) (lf 7986798631) (lf 5239505895649074839560) (lf 1053937981860438154)) (node (lf 9076653869361651925158) (lf 1139548161054703836) (lf 1062926485121859596) (lf 9076653869361651925158))) (node (node (lf 13356032135) (lf 5973352517) (lf 138548935098396) (lf 891813887195267128)) (node (lf 237595) (lf 1827019) (lf 1736788) (lf 237595)) (node (lf 61026184060967) (lf 1648378493627318318) (lf 7231916385199915925512) (lf 61026184060967)) (node (lf 1564861) (lf 3375377) (lf 7674674275065304383502) (lf 1564861))) (node (node (lf 112711552835717) (lf 130306155323589) (lf 138549069316126) (lf 9002947965552190685254)) (node (lf 1581215) (lf 15101305037) (lf 738675560435449868) (lf 1581215)) (node (lf 1450159) (lf 7986913395) (lf 8707800026287440527368) (lf 1450159)) (node (lf 4362575901) (lf 3457325) (lf 7674521155976508391444) (lf 4362575901)))) (node (node (node (lf 1138823) (lf 17114341567) (lf 3342703) (lf 7674674287159932289060)) (node (lf 5436219401) (lf 64327135043605) (lf 105564793733166) (lf 5436219401)) (node (lf 1351817) (lf 12986944728738600517712) (lf 828759098861748272) (lf 1351817)) (node (lf 9002857885867424759972) (lf 140204310421687) (lf 9002803818478277361676) (lf 9002857885867424759972))) (node (node (lf 1105927) (lf 13691822212) (lf 100066027552796) (lf 9002902917461288992816)) (node (lf 12282224791) (lf 1108007568553951382) (lf 1490998) (lf 12282224791)) (node (lf 59926672416781) (lf 16040943819) (lf 7305541231908302716936) (lf 59926672416781)) (node (lf 35737953558581) (lf 8523800687) (lf 7674521152677973508110) (lf 35737953558581))) (node (node (lf 1122437) (lf 15772262603) (lf 7527046288075924013086) (lf 7674737355146901635140)) (node (lf 1269907) (lf 1728667) (lf 2080894) (lf 1269907)) (node (lf 8781505959783715651750) (lf 139654017663150) (lf 8707655911099364409352) (lf 8781505959783715651750)) (node (lf 2056381) (lf 3375389) (lf 8707745986390446866446) (lf 2056381))) (node (node (lf 918828892453707908) (lf 8707854109071898132676) (lf 98967589650476) (lf 9076897071433748742214)) (node (lf 1843393) (lf 16980353237) (lf 891797947766325260) (lf 1843393)) (node (lf 12953460909) (lf 16577880275) (lf 6493893502061884063756) (lf 12953460909)) (node (lf 8389107741) (lf 3473723) (lf 7674584207470803320854) (lf 8389107741)))) (node (node (node (lf 1089541) (lf 17114325167) (lf 3449251) (lf 8707800041680603316260)) (node (lf 14161191059) (lf 134704470204565) (lf 139649654702126) (lf 14161191059)) (node (lf 828759099600830600) (lf 1594336947366314084) (lf 96767425839152) (lf 828759099600830600)) (node (lf 9002857885867424645268) (lf 139654554599606) (lf 882782498684698636) (lf 9002857885867424645268))) (node (node (lf 9597689991) (lf 14362927238) (lf 7822338307344378200092) (lf 1062946276331159600)) (node (lf 118209782210711) (lf 6510288983) (lf 138551351017536) (lf 118209782210711)) (node (lf 97318390243469) (lf 16980484331) (lf 6493893499862860808200) (lf 97318390243469)) (node (lf 12953526455) (lf 1148555359906676926) (lf 7674584203072756809742) (lf 12953526455))) (node (node (lf 11476787339) (lf 59928820162629) (lf 98966650126366) (lf 936856480538820676)) (node (lf 85837127663780156267462668) (lf 6510321749) (lf 698136016694919176) (lf 85837127663780156267462668)) (node (lf 1450033) (lf 1958097) (lf 882780299661443080) (lf 1450033)) (node (lf 2056383) (lf 3359007) (lf 9076689875064563744782) (lf 2056383))) (node (node (lf 86871016292486) (lf 1712209) (lf 112161729380396) (lf 1108019656671527000)) (node (lf 11611185285) (lf 1826911) (lf 1071941932861472780) (lf 11611185285)) (node (lf 12148170899) (lf 68727329169461) (lf 639588118806249484) (lf 12148170899)) (node (lf 12685058221) (lf 3440961) (lf 7674728322658879438870) (lf 12685058221)))) (node (node (node (lf 11074084997) (lf 11806208975238779568176) (lf 6346391615862070296604) (lf 7674674293757002055728)) (node (lf 12147990677) (lf 1761367) (lf 112162266251316) (lf 12147990677)) (node (lf 15772000427) (lf 7315693605) (lf 1062957274601717828) (lf 15772000427)) (node (lf 93696104730988573316399126) (lf 2089211) (lf 8707754992490189996044) (lf 93696104730988573316399126))) (node (node (lf 10134610055) (lf 4765294601) (lf 1277980) (lf 7674728341350577111096)) (node (lf 1220745) (lf 1810643) (lf 1671244) (lf 1220745)) (node (lf 8707655931444491223180) (lf 16980484269) (lf 639585919782993928) (lf 8707655931444491223180)) (node (lf 1515701) (lf 8389402689) (lf 7231916388498450808846) (lf 1515701))) (node (node (lf 3020136461) (lf 100344237589254090412032012) (lf 112160789856286) (lf 1071964470836396100)) (node (lf 10551960982613777399830) (lf 6241820701) (lf 1130533257969762312) (lf 10551960982613777399830)) (node (lf 4362477613) (lf 15906513073) (lf 891787498916200456) (lf 4362477613)) (node (lf 2056363) (lf 3178789) (lf 9076734911060837531662) (lf 2056363))) (node (node (lf 3288457229) (lf 15101206733) (lf 9371864818334892130348) (lf 3288457229)) (node (lf 12282355879) (lf 6376054815) (lf 792718756500865044) (lf 12282355879)) (node (lf 1089971177462849682) (lf 138554908754132) (lf 675616915825278988) (lf 1089971177462849682)) (node (lf 1564735) (lf 3539285) (lf 9076734915458884042774) (lf 1564735))))) (node (node (node (node (lf 1106053) (lf 4228243487) (lf 3195235) (lf 7674638258362913259556)) (node (lf 3288440841) (lf 16309215443) (lf 139649520484396) (lf 3288440841)) (node (lf 1368201) (lf 14967038111) (lf 792723704772952100) (lf 1368201)) (node (lf 64325255864357) (lf 13798732086116386390102) (lf 7305703363693911605260) (lf 64325255864357))) (node (node (lf 11074183301) (lf 11953940565911115702276) (lf 94568469331996) (lf 7674737344151785357360)) (node (lf 47832447049751) (lf 135804116164759) (lf 116560312827956) (lf 47832447049751)) (node (lf 1417261) (lf 6912794663) (lf 6493884492663606050824) (lf 1417261)) (node (lf 9076653869361651925142) (lf 1139548161054703804) (lf 1107962482066653196) (lf 9076653869361651925142))) (node (node (lf 1122313) (lf 5436383241) (lf 139648446742556) (lf 9002902921859335503928)) (node (lf 253979) (lf 1826971) (lf 1753174) (lf 253979)) (node (lf 61026049777679) (lf 17114718443) (lf 7305703361494888349704) (lf 61026049777679)) (node (lf 1548467) (lf 3408145) (lf 7305793436785970806798) (lf 1548467))) (node (node (lf 774704907278172292) (lf 114912724033677) (lf 139648580960286) (lf 9076734941847163109446)) (node (lf 1843359) (lf 16980386013) (lf 792718755963994124) (lf 1843359)) (node (lf 12953460911) (lf 16577896691) (lf 9002947931467330224136) (lf 12953460911)) (node (lf 4094074925) (lf 3359023) (lf 7674584206371291693076) (lf 4094074925)))) (node (node (node (lf 1204359) (lf 12819292335) (lf 3482023) (lf 7674737337554715590692)) (node (lf 1225023080049508360) (lf 102762974726248130400632852) (lf 112161863598126) (lf 1225023080049508360)) (node (lf 1515697) (lf 15101321425) (lf 882802294390292528) (lf 1515697)) (node (lf 9002857885867424759956) (lf 135805995245751) (lf 7674674273965792755724) (lf 9002857885867424759956))) (node (node (lf 2617319431) (lf 14228693124) (lf 105563585773596) (lf 9076689893756261417008)) (node (lf 14429708439) (lf 1108003719927611542) (lf 112163071557696) (lf 14429708439)) (node (lf 59926403915789) (lf 9224444023324234301610) (lf 7674476113383164837896) (lf 59926403915789)) (node (lf 12416639157) (lf 1148555360443678942) (lf 675618015336906766) (lf 12416639157))) (node (node (lf 1006739467) (lf 13758980235) (lf 94568603549726) (lf 891820484265033796)) (node (lf 1269899) (lf 1663131) (lf 139652204838996) (lf 1269899)) (node (lf 8781442908838841073806) (lf 1958125) (lf 7674674271766769500168) (lf 8781442908838841073806)) (node (lf 1564851) (lf 3391773) (lf 8781532962685419290638) (lf 1564851))) (node (node (lf 1171471) (lf 8117504253868195217548) (lf 100067101294636) (lf 1062963868517204048)) (node (lf 123158188507292) (lf 14832803997) (lf 936833944040112140) (lf 123158188507292)) (node (lf 1581233) (lf 16577880243) (lf 7231763265011608305676) (lf 1581233)) (node (lf 12953559221) (lf 3350935) (lf 7305703369191469744150) (lf 12953559221)))) (node (node (node (lf 1409392645) (lf 17114325151) (lf 3219847) (lf 8781587017975575740452)) (node (lf 7748434236364146507923) (lf 1098999269653364932) (lf 100067638165556) (lf 7748434236364146507923)) (node (lf 3154485291) (lf 1990891) (lf 1062946279485440048) (lf 3154485291)) (node (lf 31339772698647) (lf 135805928128694) (lf 8707745985290935238668) (lf 31339772698647))) (node (node (lf 10134560903) (lf 1630342) (lf 112160655638556) (lf 1098975073886994480)) (node (lf 1237141) (lf 6510288981) (lf 116561118134336) (lf 1237141)) (node (lf 130303739076749) (lf 15906726061) (lf 7231763262812585050120) (lf 130303739076749)) (node (lf 1515703) (lf 8523849825) (lf 738668410120208398) (lf 1515703))) (node (node (lf 13624270987) (lf 44535388872717) (lf 98966650126366) (lf 8707800059272789360708)) (node (lf 14832345229) (lf 6510321741) (lf 792718755695558664) (lf 14832345229)) (node (lf 35737416622125) (lf 1958065) (lf 8707745983091911983112) (lf 35737416622125)) (node (lf 1466539) (lf 3408159) (lf 936826793724870670) (lf 1466539))) (node (node (lf 95668115988618) (lf 663629) (lf 7822338316140471222316) (lf 95668115988618)) (node (lf 12148056197) (lf 6510338135) (lf 936833944174329870) (lf 12148056197)) (node (lf 16308936883) (lf 139104664576213) (lf 9002650696090946486284) (lf 16308936883)) (node (lf 16980091061) (lf 3547567) (lf 7674737329858134196246) (lf 16980091061)))) (node (node (node (lf 13221568645) (lf 12953575609) (lf 7526983236581629083676) (lf 7305793455477668479024)) (node (lf 12147925125) (lf 65426915254343) (lf 116560312827956) (lf 12147925125)) (node (lf 11745452171) (lf 7986864231) (lf 1062958374113345606) (lf 11745452171)) (node (lf 101717107957927) (lf 2056435) (lf 9076689873965052117004) (lf 101717107957927))) (node (node (lf 11208351879) (lf 5973352519) (lf 116558702215196) (lf 882806687940509752)) (node (lf 1515669) (lf 1810635) (lf 116561923440716) (lf 1515669)) (node (lf 8707709976289488486540) (lf 15906480301) (lf 8707502788712033533960) (lf 8707709976289488486540)) (node (lf 1581241) (lf 3187075) (lf 7305703364793423233038) (lf 1581241))) (node (node (lf 5167620109) (lf 114912724082885) (lf 1294366) (lf 1098986069003272260)) (node (lf 10551960982613777399822) (lf 6241755165) (lf 1071941932593037320) (lf 10551960982613777399822)) (node (lf 106114751783085) (lf 1712305) (lf 8707754990291166740488) (lf 106114751783085)) (node (lf 9224227824150015983770) (lf 3260711) (lf 1062927584633487374) (lf 9224227824150015983770))) (node (node (lf 5435940877) (lf 15034097868) (lf 1409068) (lf 5435940877)) (node (lf 100617059360903) (lf 15101321431) (lf 891797948303196180) (lf 100617059360903)) (node (lf 1482805) (lf 138554908754100) (lf 7305649320498383061004) (lf 1482805)) (node (lf 4362592311) (lf 3318163) (lf 1098960780235833366) (lf 4362592311))))) (node (node (node (node (lf 1138821) (lf 12953575607) (lf 3309933) (lf 792723700276658212)) (node (lf 5435924489) (lf 14430134419) (lf 98967723868206) (lf 5435924489)) (node (lf 1450149) (lf 17114587295) (lf 1062939682415673380) (lf 1450149)) (node (lf 64325255864341) (lf 13798700558169410289718) (lf 7674638245168773726220) (lf 64325255864341))) (node (node (lf 13221666949) (lf 14228750533) (lf 95667980976156) (lf 891809489148756016)) (node (lf 10256777044238822162438) (lf 1108007568553951430) (lf 112162400469046) (lf 10256777044238822162438)) (node (lf 26941055082509) (lf 7449976939) (lf 6789032397843495747592) (lf 26941055082509)) (node (lf 9076626847213796245654) (lf 1139548161054572732) (lf 7674512145478718750734) (lf 9076626847213796245654))) (node (node (lf 73733) (lf 5973254153) (lf 6420241643651337650206) (lf 936849883469054008)) (node (lf 1286299) (lf 1728715) (lf 1835104) (lf 1286299)) (node (lf 91277957943850287122169870) (lf 16040943791) (lf 7674638242969750470664) (lf 91277957943850287122169870)) (node (lf 1548459) (lf 3457297) (lf 7674728318260832927758) (lf 1548459))) (node (node (lf 918820095354028164) (lf 121510062301325) (lf 7527055302971760164908) (lf 1062958370959065158)) (node (lf 1581213) (lf 15101304989) (lf 792710508485935116) (lf 1581213)) (node (lf 12953460909) (lf 16443662547) (lf 1062924286098604040) (lf 12953460909)) (node (lf 4094074909) (lf 3424567) (lf 7674737328758622568468) (lf 4094074909)))) (node (node (node (lf 1204363) (lf 12819292319) (lf 3211639) (lf 8707755005684329529380)) (node (lf 1225023082331226124) (lf 134704470319301) (lf 1425454) (lf 1225023082331226124)) (node (lf 1450121) (lf 15101305041) (lf 891809493645049904) (lf 1450121)) (node (lf 9002839869819446395028) (lf 140204310192311) (lf 7305793435686459179020) (lf 9002839869819446395028))) (node (node (lf 2617434119) (lf 116561924366468) (lf 105563585773596) (lf 936845485422542896)) (node (lf 14429642887) (lf 1108007568553853078) (lf 112163071557696) (lf 14429642887)) (node (lf 90671650296583557193433100) (lf 1941613) (lf 630578720528236552) (lf 90671650296583557193433100)) (node (lf 12416639157) (lf 1148555360443678910) (lf 9076473702282449567758) (lf 12416639157))) (node (node (lf 9597722763) (lf 15772246155) (lf 7084333437505344225310) (lf 8707755023276515573828)) (node (lf 10478164998020038606868) (lf 9224371956932425629850) (lf 139652339056726) (lf 10478164998020038606868)) (node (lf 8781505959783715651726) (lf 16040960209) (lf 7305793433487435923464) (lf 8781505959783715651726)) (node (lf 1564843) (lf 3473693) (lf 7674737325460087685134) (lf 1564843))) (node (node (lf 3154370575) (lf 8707854109071898132620) (lf 105564659515436) (lf 1098992666073038928)) (node (lf 1315106069726666756) (lf 16980353229) (lf 85221547114508) (lf 1315106069726666756)) (node (lf 3691421747) (lf 9224480056519836713138) (lf 7305550241306580729868) (lf 3691421747)) (node (lf 12953559213) (lf 3375425) (lf 792716003695263766) (lf 12953559213)))) (node (node (node (lf 9463472261) (lf 1581121) (lf 3416479) (lf 1062939679261392932)) (node (lf 46732801187861) (lf 990909030104334484) (lf 105565196386356) (lf 46732801187861)) (node (lf 11745468587) (lf 1982698) (lf 1062950677531951160) (lf 11745468587)) (node (lf 65424767508519) (lf 139654554370230) (lf 7674737324360576057356) (lf 65424767508519))) (node (node (lf 11208302727) (lf 5436399685) (lf 9298077833243826683932) (lf 1107982273275953200)) (node (lf 1237129) (lf 778315) (lf 138551351017536) (lf 1237129)) (node (lf 6936768500368374268044) (lf 130307900154029) (lf 7305550239107557474312) (lf 6936768500368374268044)) (node (lf 12953526453) (lf 8523849793) (lf 7231871352502177021966) (lf 12953526453))) (node (node (lf 7453250302387237781643) (lf 59928820162573) (lf 105563719991326) (lf 9002947964452679057476)) (node (lf 8117414155484147122316) (lf 8389402717) (lf 882790748243132424) (lf 8117414155484147122316)) (node (lf 3288719405) (lf 1941713) (lf 9002893888271801679880) (lf 3288719405)) (node (lf 1466523) (lf 3440927) (lf 8781587005880947834894) (lf 1466523))) (node (node (lf 95668115988614) (lf 6510223437) (lf 112161729380396) (lf 95668115988614)) (node (lf 1368103) (lf 8523620447) (lf 1062934733740933134) (lf 1368103)) (node (lf 12282388627) (lf 139104664576181) (lf 7305586270103599759372) (lf 12282388627)) (node (lf 16980091053) (lf 3293509) (lf 9002902903167637831702) (lf 16980091053)))) (node (node (node (lf 10000375941) (lf 869299194305118384) (lf 86871887822876) (lf 7674728336952530599984)) (node (lf 14295670933) (lf 48934106488855) (lf 1474612) (lf 14295670933)) (node (lf 15772016811) (lf 7449927751) (lf 1062963871671484496) (lf 15772016811)) (node (lf 135802505322663) (lf 2056427) (lf 936825694213242892) (lf 135802505322663))) (node (node (lf 13355835527) (lf 5436399625) (lf 9298113862040845713436) (lf 9002893914660080746552)) (node (lf 1515657) (lf 1810587) (lf 138552156323916) (lf 1515657)) (node (lf 8707709974640019669132) (lf 139104127393965) (lf 7674584199774221926408) (lf 8707709974640019669132)) (node (lf 417835) (lf 3260675) (lf 7674638246268285353998) (lf 417835))) (node (node (lf 5167751181) (lf 114912724082829) (lf 116558836432926) (lf 936857580050448454)) (node (lf 8191210140077751713934) (lf 8389369885) (lf 698136016963354636) (lf 8191210140077751713934)) (node (lf 11879702701) (lf 130857723101360) (lf 9002902895471056437256) (lf 11879702701)) (node (lf 4362575925) (lf 3326247) (lf 1071934784022446094) (lf 4362575925))) (node (node (lf 3288457225) (lf 5839167571) (lf 116559775957036) (lf 3288457225)) (node (lf 100067236438150) (lf 17114603743) (lf 85222083985428) (lf 100067236438150)) (node (lf 31339638579237) (lf 134706416484532) (lf 738667310608580620) (lf 31339638579237)) (node (lf 4362592303) (lf 3375457) (lf 9076897045045469675542) (lf 4362592303))))) (node (node (node (node (lf 1204357) (lf 12953575599) (lf 3285391) (lf 9002803831672416895012)) (node (lf 5436219405) (lf 48933972254741) (lf 105564793733166) (lf 5436219405)) (node (lf 1515685) (lf 1843297) (lf 1062940781927301158) (lf 1515685)) (node (lf 6936804533563976614036) (lf 140204310421719) (lf 792710506137124876) (lf 6936804533563976614036))) (node (node (lf 13221798021) (lf 116561924366468) (lf 98966515908636) (lf 8707755012281399296048)) (node (lf 14429642899) (lf 999917328870719638) (lf 116560447045686) (lf 14429642899)) (node (lf 59926672416805) (lf 16040960235) (lf 7231754255613330292744) (lf 59926672416805)) (node (lf 9076653869361651826838) (lf 1139548160517701820) (lf 7305586271203111387150) (lf 9076653869361651826838))) (node (node (lf 1122439) (lf 5973352457) (lf 7084324430306089467934) (lf 1098979471933505592)) (node (lf 1302683) (lf 2056403) (lf 2064508) (lf 1302683)) (node (lf 7010555477762724118670) (lf 17114718383) (lf 792708307113869320) (lf 7010555477762724118670)) (node (lf 1548443) (lf 3277079) (lf 882783598196326414) (lf 1548443))) (node (node (lf 918828892453707914) (lf 130305886822541) (lf 7527082324569524437036) (lf 1098987168514900038)) (node (lf 1843357) (lf 14832804045) (lf 882790748511567884) (lf 1843357)) (node (lf 1450157) (lf 16443662515) (lf 1098953083654438920) (lf 1450157)) (node (lf 4094009373) (lf 3359035) (lf 936830092259754004) (lf 4094009373)))) (node (node (node (lf 80273610948740) (lf 17114325175) (lf 3342711) (lf 936838888352776228)) (node (lf 1543675923) (lf 134705007206597) (lf 138550143057966) (lf 1543675923)) (node (lf 1515657) (lf 123709958095056) (lf 936845489918836784) (lf 1515657)) (node (lf 9002857884217955877012) (lf 139654554599638) (lf 7674728317161321299980) (lf 9002857884217955877012))) (node (node (lf 4765048839) (lf 1753287) (lf 112160655638556) (lf 8707800048277673082928)) (node (lf 14429905047) (lf 53332287348821) (lf 1572928) (lf 14429905047)) (node (lf 90673421238059478307651596) (lf 13429720636300764741676) (lf 8707493781512778776584) (lf 90673421238059478307651596)) (node (lf 12953526455) (lf 1148555360443547838) (lf 7305649321597894688782) (lf 12953526455))) (node (node (lf 13624254603) (lf 128656552321162) (lf 95668115193886) (lf 9002902928456405270596)) (node (lf 10478164998020038606860) (lf 1810525) (lf 698134917183275016) (lf 10478164998020038606860)) (node (lf 8781505959783715618958) (lf 16040960177) (lf 7674728314962298044424) (lf 8781505959783715618958)) (node (lf 1564827) (lf 3522845) (lf 891790797451083790) (lf 1564827))) (node (node (lf 783713206178758790) (lf 8707854107422429315212) (lf 105564659515436) (lf 1107999865461997648)) (node (lf 12148121765) (lf 16980353181) (lf 1062934733606715404) (lf 12148121765)) (node (lf 12282405043) (lf 2007157) (lf 7674485122781442850828) (lf 12282405043)) (node (lf 16980123837) (lf 3408193) (lf 9076590800270807924758) (lf 16980123837)))) (node (node (node (lf 10000343173) (lf 4362543153) (lf 3383707) (lf 882796792335859750)) (node (lf 12147925139) (lf 1098999269653364884) (lf 112162266251316) (lf 12147925139)) (node (lf 11611234443) (lf 7315693637) (lf 936856485035114564) (lf 11611234443)) (node (lf 93696104730989123407855638) (lf 2072827) (lf 891789697939456012) (lf 93696104730989123407855638))) (node (node (lf 13355786375) (lf 5973270597) (lf 9371864809538799108124) (lf 7305793459875714990136)) (node (lf 1515671) (lf 1827037) (lf 139650862661696) (lf 1515671)) (node (lf 8707709976289488486564) (lf 16980484301) (lf 7674485120582419595272) (lf 8707709976289488486564)) (node (lf 12953526453) (lf 8523620417) (lf 7674593210272011567118) (lf 12953526453))) (node (node (lf 1155085) (lf 59928551661581) (lf 105563719991326) (lf 1062957271447437380)) (node (lf 1302559) (lf 6510321693) (lf 1062934733338279944) (lf 1302559)) (node (lf 4362477615) (lf 1941681) (lf 7674737322161552801800) (lf 4362477615)) (node (lf 1400987) (lf 3473695) (lf 9002947934765865107470) (lf 1400987))) (node (node (lf 1006739465) (lf 794705) (lf 9298077842039919706156) (lf 1006739465)) (node (lf 1324114369164140550) (lf 6510338079) (lf 747682760227078164) (lf 1324114369164140550)) (node (lf 16308953267) (lf 139104664330421) (lf 7674521151578461880332) (lf 16308953267)) (node (lf 16980091037) (lf 3457357) (lf 936831191771381782) (lf 16980091037)))) (node (node (node (lf 11074117765) (lf 1613893) (lf 7527046286976412385308) (lf 882802289893998640)) (node (lf 7822230220957683957892) (lf 65426915254295) (lf 138550545711156) (lf 7822230220957683957892)) (node (lf 15771984011) (lf 7449927719) (lf 129752774836312) (lf 15771984011)) (node (lf 7010591510958326464662) (lf 8389566573) (lf 8707800028486463782924) (lf 7010591510958326464662))) (node (node (lf 13355901063) (lf 5973270537) (lf 117658213859356) (lf 7674737348549831868472)) (node (lf 101165137297544) (lf 1827027) (lf 139651667968076) (lf 101165137297544)) (node (lf 8707709976289488437388) (lf 1957999) (lf 6789194527430081380360) (lf 8707709976289488437388)) (node (lf 94905178124558540946620442) (lf 3482023) (lf 792711605648752654) (lf 94905178124558540946620442))) (node (node (lf 112711552835723) (lf 112713566560397) (lf 117658348077086) (lf 8707800060372300988486)) (node (lf 1302685) (lf 15101305045) (lf 698139315498287116) (lf 1302685)) (node (lf 12953460911) (lf 1990771) (lf 936823495189987336) (lf 12953460911)) (node (lf 4362575917) (lf 3391789) (lf 1107963581578280974) (lf 4362575917))) (node (node (lf 5435940873) (lf 14430150867) (lf 117659287601196) (lf 5435940873)) (node (lf 11208532105) (lf 15101321375) (lf 1062934734143586324) (lf 11208532105)) (node (lf 31339638579221) (lf 138554908508340) (lf 9002749775282748817420) (lf 31339638579221)) (node (lf 4362592287) (lf 3408225) (lf 7674593222366639472676) (lf 4362592287))))))
set_option maxRecDepth 524288 in
private def p11572 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x138a011c01b09a60d54042850e802319e400880230a16006c2698511047e0b0a011c01109c6144c33c80230256140c00c84d3048a1442011c2bd0596087c137801109c6144c12b8679038e075c09d8319004613e410f82bd0592069c2884319857a0b2c10f826f0022138c28982570cf2071c0eb813b0446134c11c82c384661432111c503002e13e41118181017a1422111c1c703aa0c72076c2370a3d004600884ef00f21a3427a40118cf2071c0eb813b002203b418c82c9057a006c00b8295059609bc00c822302520b0c12b8473064213f411b823309f50c86062841f038e075404a831d88ce02f40c342c380360d4416143198cf2004407681c703ae04ec111868d00f21342161c0870a2d088e16582bd099e006c00c801704de14141a886af09be139c15e82c909da069e14a828708e503b604183f08023075c0e780110d1a0532008c01107ea032c063807901da01bc26840ed810600461fa8679034e088c28282bd05860b2c1648321099e0c942708319002203b41ec831d07760d7c18a431d863a13a40c8867287eb012433c422389e2020c02484da834f19e400c81a709e2020c26d41a7857a0b2c06580c90d4a09bc33c81c703ae04ec011801901960324352801101e6184c0d3808309a9069e09480c504ae0c5c0d38465083e119c202814107ea088c04a810109ed19ce03e84dc8a0b141433984ee8a0b049409485048d5f1abc12a825109cd1abe27582570a2d19e606480cb001d19ce09384e08c27006426783f18196031c03e807109b9036e17481f301b50f961f283f08c230e74307c3290599182e19883148c130dd418a45b185ae054e0f38059019d053e17785b0825f077c0a9812e8297053c0e6814a825f044c097460381f206922ffc34704221a72049c285012517a60f7868e8bc70ae415445b386021aba2d8c1f70d1d16be07d84108a7b0ccc18a43f983ea0fe2136c2c104d90f561f283d487f30b8c20743b187620fe220bc27f054d103e19c868e881709fc1494409839a04da1fbc24f05990fce02e806d02aa030c35983eb87560f5a1b3c213060a0e320bcc1db06ce05e2113c021044d009e013822c87d30c4c1be4291804a0a4209cc02102710f7601f8232814f092419540a5814e024a047c1cd027500060478001014906fe1f081be879f05dc1d3411d823a0c521e3c20f03b50f16171832e877b0b7c14a4383803608a2118c02b077a08c41c143bd805608c4040810d0c0a08ec30042bf857e0c3a148c291045508c601b8230870716bc11d85b284970c1406e405584960152000c38300010dde0f3867886430e743394195832a0c8206dc39706ed033606080cc8187030c06d40cf8182033a068c0c101a101d60d4807481b3030c06c43b187e60f3a1d7c40b07ed0eae20583c4837f0fa40df4001877a00021d3c39b0d7d0e9606383b087470e5c1d340938192024a1b6c39b06d90e861cc83aa871b0e641d740d5818a0352195c39d06550d861cb83a486830e5c1d1432f872e0e8206ec0c701b90c8e107838c80d30e64034413f808203f209cc2630451042e09c81c5027d0246125826c805f0244166402b805e00ac07b853c805700ac0858603005e0cbc01e807d0b6100b601683c6805700bc01580f7806e08ca015c6090a7a00bc197803f0bd20c8c2ff8193007a16c4015811106a60d5c3098611063e050c192834101ed0c86015832106c10cbe119802e8647100c017c60b0646182c304860f047e14f4081802f0bfd0c8e307823f021e14f20d3c129062e095c197402f8d960c8c017829d078e069a1a0c34107ba0fac20443e7882e0f9c0df438586c60e3a1b0c5e306c20e1420783dc8d9b0b1416082a48d9702d42f446b980421ae2197c325065d1ae61338228881f0fac20745e386421ae2209c3cb07a5103601280be880f0b0413442ad86260d22155c2ab057e0ab2201c04104650f6e13f82a8834f02e42f141a5834a072c0d343c7811e064c07b80a507b60e0e20383c6832300f4119418d8322070c0c6431186220e0c201841308190f8620583e08d93044c0a246c7809a018a362c36306f51046105819e87cb10441f246c3809a0192360c0cb018a019235fc28106d91af602680708d77045c00746b9832a03da35bc1c705991ad615e82cb04d50dde1bb83a4876302ac18180dc80d30c1410983b080cf019c00280688d6709d4046438d87320c041c683ae8d630dcc18a46af873208241d843a785da0e9a356c397074a1aae1b18314851f083c1d6428d851a0a3c16646a982ee076a33ac67508661a9e02e84228d4b009c00746a384fe0b321fdc02704510fd61fd83f480ab032c02a46a180a601c234dc1630d351a7e0b181bb0d37081c10e43d18d360f4234ec39907611a5e0f681650d2d1a6e20b83fc8d3304540a646978376087234ac36306f11a4e170826a8d230b8c0f9868f872e0e9a20ac3cb07fd0f7e20a83de82bf057c0f68688875b0e641d6468d818e032c038468b822a0522344c11502751a1e12582cc880307140a4407583f601d21dfc3bf078a02321e5c415079501d60b6819680e701cc004807487770eec200831087c7105c1f1468584fe0a5a341c03100e11a061f6867f882e0f4233ec1f1026d19ee17b845a8cf3030402c80cf0cef02341e58415078519d602c805b08e919ce19581d70599) (ReplayFast.packedGroup 6 0xcc617e85fe833f07040cf40d18352034216cc33105b21a7415b82c10d1e071419542d98382073434782bb06550a3e164828e80f701ec1f383e50a6e020c2b740658012000c032416f82de16ba145c16f035a062a12bc3870629095617b820283c70c041d0409585b2025414541878726078c1c7403383a607140c3401180660042129c4bf076e12b2128c25304aa1674128859084ab095412b865084a719ac2d082530cad139e09581250c5d138e0f7869e89c30c840614419883203321e8c3d10611137e33f820289bb0cdc0a7440f83ea0ce41a043b183ea103a145c0cd07620a2a26dc2e903ef0ce42f440d583ee035226bc2a10bf513561748294889b113431244d385f60a9a268c6270c0204ac2c144cf85c6133617d830e8997168c150857888e704942d044678c3e08e43124465848208dc2ab43c7835a0f1a22fc2fd0421113631a82a10bd9111e1148294888b0e6c1cc8390873b0e741cd8314887b049c2be41d583aa073c0cf44318a8208dc2a1441b85f6105a173c2e705250fd60f683f488331054184440785c2101c187441185be1a121f6c1ef07450eee0dc83ba814b025c052420380da080a1f3c07b00fa01e4040852a87cb0224043852087c30f8431643d587da099e1ea8539010615c2113c267044d047e08f832a83f707ec1f080890a710f860fd85d287ab01e403e852c8313072c0e08188814b0a1405243c7815e0fca1d3c127024a167a169c2d705a60b44218438988ba0abc22f43278a4a14fc043854a85f3133415784ca85ab14ac2b082570a9d05c602d8418814b05c4052421985aa0b5c1698434841f072c1d3420d85aa0b5c168843c801b083c1c4800c840b017402c841a83c70e640b783c6837f06fc0f141fb80fa02042af41e3888e055422641a781de069a0dfc15902ae11120cdc58702561812005c00b0006027a0bec1db0336051a096c1f7064d01d60fd80748243005436140f1800a000c03840d982420b32068c16d04020362060c0c102fa04b4068406181e201820dec1a9059501d60d4807480a7014c12741a18d8a0a5a030c061026900360bb81a0800f00340038064807f07d401f41af866e0cba014c1c5005102a60548034830306ec208417f840a06bc10e40b1841a02c2096c18102fe06fc096417d83c605f20cbc363072105f61e483cd07ce0f840de817d025901d603a83e5043103360f282d9012a03320c7c201031d036605182f9032e0f5406c44058ba6167403b855e87e307ec10c414d8292052c08d8682805305340148148806300c435e42dd87360b7203fc2e70d4501ee03d83f100ee01fc2c2432785de053c202832700d10eee04d83ba883f008436340dd82d61042058c30301620372208c20904391016356836688030ce41fac409043907a60f4803c87e705bc0cf43f18a6215a404285bc80f714c4291807b0a8906661ea819887db161c2a380770b7d0f660f983a2877f03bc0b3810a877703cc0c643ad80b619da1d1c337074507860f0803c868b02d401a80ea867b0adc136417382e6061a190c3bf07ad080e10180c2858701b410182c2863b074c0e28188863305cc1b642dd82e6076a165c681043104861b4831480a3014409042c987120c52053c119014d0b0e17c80c2850f0464195418f81460be406c40c583e203bc0b380c5031d09a61628268828b05141f183ec84df0d1418a426184060fca103c2ed04c103b610380ec809707a40254261872e098412d86b70d1d092e1fd86b90269088e07c841084230b8413c830e83bf077c0ac821883270b640a9403d85b600f20b1c34700d103b60b18401043903160e981c301de04da025c2dd019d01160e681c102ce0cec09d4041853616aa01fc33d074500f602d80ce806f08441a383ac806b084c12540338192032c009402980761af2011c0030465004e00f800e8003031400084f5007a00c41114001818a00042808033007e088a000c00101da1464011851d008a09bc26b84ef00260a1a000c0c50586135c01b851b006a141c07685190052008c28e826f09de012c05e80b90a3e145427f829d0326000201ac0c5008200d411142c381da1464011851d04de01dc277422389ae088c28d4287817213fa076c0ed09ae091428f40ed818a00dc076851a84df008413186c08263007c09b40c582620312111c23f0a3d031606284d70a261a3403e84f48263008c1ad851c818b075c0e380c5019604240868011026e00540314023804609bc28d402381ee135c011828680df005403240238046146c3468031047a135a011c02309de09c409885130446032c063803d02ba01ba098c131004613bc13881d7038e054409b82238596031415e80cb00ce018c01082688263008c27782710596032415e80cb003e088c01184ef058613d409880810a2504c600f80c5019604c2161c02309de007c06280cb0586144c098c13100c50b0e018808909ad0a1e03f84f484df08ec28f42238d4a09a436040238046021426b402380f613d400bc0310d19004600883550446005c346802301021372011c023044713ac00b80790d1a13ca0d3c1b90221008e0438016803302bc05f40178192032c007801106aa069c00880230a22142c00c801709f2071c0eb813509c6031415e82c9050e0a541aa850f0d6a094c11180590861008e008802309c5069e28784d3010a)) (q (ReplayFast.packedGroup 6 0x19bc14e866283b706cc301411d823a0caa0e9c021067907461cd82c28283050421f41cf83d606dc34d41cb88fe0abc23e405d80ba081422441878b6210e2053c187014d062e2fb82a10cb9004e009807900fa14a20bfc1df054d047e261806180c20144246802d08b6098423d4061823e0bdc030848d005a03740e5818b01ca08640e783b3086a080c209817e839f073c21b418b805a0bdc07280db05da062a0e7c2f707d611e20e5c0e5005a0fb417b816507d604620e1c15506ed06d60aa86c8823f014422d40dd83d60372030c4c3038612340da81cb00c20ee407d811f04c2120208fc093023d072e0da81c3091a0184016826108dd047e130811e80c301840498252836b01440e583b7036a024c23141cb80a2115a0e2c27706e9070e1ec8418836b115c1dc846081bb06d406e4187882a16c2028c05101c212ba0a0c2af0875037e15784a280a3127416581f3042a014401680fb05e60edc1d180db01be0504221825305f213b427380a680a30b2c0f98215060e037c1db83a309920d9c034821300ce07cc06382d90126061c304805106820d140d0834d00f5052616b82d1087503b61a380ec801b082c1a3800d023a05220d0c34f00d1067e0128228833302ec0d041958386067a0bec2d908c9028e0518199031d05e616c82f5071a095c1b9820e81370b6423286b102f2182a04bc0970136003a0bcc2c9079d05a616f829681fb182c347401f822a05a40f6839705de07dc19c80fd081e1a6c15e801f000e05f40bc41938806052a030c0610959062e25d8475032610ca0bfc15308ed05c613a837482cb11041d984428283103c16c86088267074c0e2818a823f120c1db846e8233120c1d9848080230e74008405d80ba05c207ec1f5062503ee01684c2814f0b5c184409385b207cc02a860905720d043058257063101861dc84bc80ab07cc3048360808b093408f4011822a0042016c2b303da1a7c15981ed02ca05fc016803f053203840dd80e500e608740e581cd039e07440fc820900c2015419d804507ea12d402b82770126029c099825d04ca098c18a810106be0a0c16682f109d20f8427080c307ae19fc1d583fd011603ec17386c501fa17742ed85c70bbe0c9418b831b07520c4207ec141069103ee10680fb0611024e10480e104ee015c0fc81bb0532076c156837b09d20bdc1f080c307ae0eac0458351092e17642eb8101032a16da02ac0b50172011c0498054805b046415985b3085a03840f6817f01ca06ec183869703f20734276807304f60d7419c824b043213a417b83e1018617542e2867f005a0ff429b8245061100b614c80b50172011c07e85a90b6e0c7c01640fb869201b413e80fb028309140a04349869212420a0c5cb028216d2099c35d026601ea1f0c06d09190d261d9848e83bf1254155418189d6123208cc119056603840394119856607b4216834b03020d241a88119027604dc0728065021209dc1fd823308020f9c1f04181856607b4216818083b70ab41c84177876612f20adc4c90766131a07dc25500da077a009c54300ee160a008c0fb002600440ed401f82b604540f6801e802705dc00944b784fe135224bc5c10c3201f42a5449585060e420d1c1d30232068c1c5831482bf0a0c0af445584ea125a1b6c2b9056e03dc153415f87160db200fc15f003e04da216c16905650f461ee82a4805b17042d2802d0b6d0dd617b83d104a90ace25782b3007e0b2a159c4af05660edc165840f06ea132417ac2d906290ace278841909de0bd419c814f07620ba415942f58832103c1d882e907d20ce40a7830708a90ace24a842d096612dc17a82b289e30edc20c840f07620ba41f48339029e0c1c264845588aa03aa275c06d08b5115612b8366883312bc165c3b9098d0ace16b82b3083107fe0ff815705960952181c30308a90c0618085fe84d30ae4134448584ae078a217c275085d0ca60ab8484860701b424340ab81560c0c0c882a6803f007c361405f86ca0a9202ac05500be003a029c32900a51176275845c896b03bc0b3867c8817125425a837109650d0e1a1832a80ab003c35d805486270ce4205424f849e0c4c1c844ef84ea12aa276c275097113ae1b8845289d3118c1d98460843701cc03d41e5870200da0bcc21b036a05e2067c1e5019d0e8613a83a089cf10540f043eb84060e6e20985b08097016c02542dd87361aa2025c6770095077e1f5808a828b055c0fe8113028a077a0c3c2dd030d004e29e801285df0bbc0fb44df860207040e3869d0c220e32266c30104fe0ba41cb868f0382071c1c6860f0d39119617486b1065d0b661a182d8822f046408b83f68803153c2e2807d0c390e9610983a487e70bec1ed41758452079a009c115038605d409b8013081506260c483f2874f0e9c200437d83e60df20dec1dd0379102e0ae86888803139c2c243e7848a11921f2c16907c90cd616f84cc83cf0b7c20540a7866a029a060c1e7018105f6105817c80eb077403a43e583ea10021c6c30104ae0e321b6c17706d90eb60aa827c837b07fc0de818e8743016c13e435982ae09f2130c2f704c100f60f2803c86430eb40f0427d84aa01b4190413d8bc60c3a09ac13d06b204d204ac27d01290bb626f83c8835f0bb40d740d585de0352095c3a1025604a430343a18afe049c2c4426d85c6084413c833704d9) (ReplayFast.packedGroup 6 0x15aa0a4c08304ce16440c88148829f020c122823f0b19052611c8596828b051403e815107aa051411f80830ad905160a883d5028601e429a82370a65050e2938529046e14b20a0c139027b04f4122823f0466170a09ec5c7047208cc2e7403581d2007a006c00d006904ee078807a825f07c40b9411b82360454031403583b600d4111412d825a091c1208540825b1514122861c825304a42a2823f0c4504a611d82470a8501fe17d807e824f028426940ed88060442068c0ed01a1048e1208564811f057402a808e81db03b426b8670823f0ae407b84d28233179c2f0829d0bc9045e2ca859d053a15da089c59b053e15d207dc0fb0226195411b866c822708ec11a865a81f7199c32782410cc103e616f844681eb066c064823b018103be0f8813a812b0bec04a841681db0a7414d85fc81cb191c31e82370c8502160ec808481c312fc1da84bc81bf13241da84c6812b0b7c17d83f304fe104414a82330006025206ec22500d103661ed827f07a10356347837d065d034e226829d053617ba068c6690cce17d4155829f098502a62f5844d053e18aa029c05301520c9a067c0d300cd033623a81590959031e13f86cd0599030e171801e81831344060857b024e1662060c12502521832054c0890106162a053c2fb04fe0cd410384b68147089411581d30421028615c82be81370bec09e40998c160f1204ac22b0d560a341248228812712742608371098d023e0ae8698804b05d40f380250821023602d86a68037006c2064019835a0062042c1d7022d01d6010822880d7185c32c81430b8d01a603484310a8d01a62338245047e186a030c2a3049e0b3202cc03b00e1015e00d822a80ab070404740538a7e1864042858080a306440c9403f850e0c5201ec45d08c100d61b5838e805b039c00fc01f0989004608a820b05ba09bc0ae811504160b740fa80110a7a04da00fc01f005a00f422d402d805a007e00f806a805b016416c8051005a0ec4207803f09860adc16782e90bfe1234304803500c2037c0b8405180a217fc15b805900a60b6402a4053806a1272028c059003e123412a83d307be01a41ec80db0126047c0298099029e0354196805700a209d4256812f08e901a601a848d04aa0f4c1e5805900d209842d8806109ba109a030c0350931016600f841880a30eb41ac846e803f01641f6801f011a036c01a81cf00a206dc072811f05e601841c4845904ea1074053807508950236070801f006a114200fc05907da007c06d81cf01ca06dc01a848d00c2047c029807581de0f92029c2d300a6055423a81cb02e1007e02c83ed006a01d4091801f076203ec04a848d059e11541ba407581ca01a402c81ef006a109c2d883c90cfe0954046405980b200d404d8075039e01442744075813607ac0db869b091a095433f83fd023e0164072816505ae01d204dc059006a128401a83b3093d01660728058812b037c26d8468811b1a7c246405981ba082401a842700b21a5c034c03508d1016601a803d08a616c41e4867f04aa123418084c3031e01a4249403d806a058c028403580b200f4271803502b500f601e805980b200d4264406b899201661db84ae807b039402c842500b205ac070844f05ee02340f781bb043a07e4035848b007a0f2433f83e101850166046806b00b2136c177840f06de03ec17982d3005a02540708275013600f40a0837508390166046806b01ca07bc0b581bb01c208740fc806700b210cc21182610839016616b805908ea00f41e4867f04aa112a02cc155022601642c084e50181026e1e483cb0cfe0ffc12a83890611025621980950975014e02981d1074211d2046c03506920394070806b006a13a40b2825507a60f2c01e8177097d01ae072806a80eb0bcc13b82b1061101ae1f6803502ca0d2403580e109d101ae16b803504aa0f4c1e58153023203ec16b82b1038900de2ec85d30536173201ac03701c200d2029c42f0cea0eb42114037806a00dc0298069836203e4076403788b600d4029803706020e0426181bb01da03d4254816d0402028a029c45b05ee014c01a82090d2e123410183d30796061c23d405381ca00d62578419006a033403a8419025a00d4054806b0136052419184c300d20cfc0fe81570142014c04681ae814304b4207808d86de10e404a84c0806b01d40b1848d083201d40968035098601a41b383870c1613340a483a501f601ac16c833f03fa055c02986ab035d014e2768675011a0f041e183e3079606d40678422806b01d4034833f06ce0e0420c812d02c60c1c14c839306c606bc207806700a600d42464053860a031c16c839905d205f406c81a1069a014c0f6407580ea130c180848d00ea130c19181dd08b612a40d481fe80eb106403a80a1019b12341a3817a8143106403a809b0cf6116c260820305a20abc1e98375079613b406684dd087101d603a845b095212340f280d080eb055c22d81bd095100d61798035094e11ac2528429055e09d4053403582ae06a40e6807507de02841e5803500d6051423881e1084107d60ae868a801b058407c81b3001907360ee83f0812b0abc04a417b85b20a3a030c29900c1007e1f6801e823f05ec08f41a3839a068a0cdc3a700550326064819b025210f2064c61508e618c204fc221096500a60e08028805f027c064802e83db0d1403d41df8bf2))) (q (q (ReplayFast.packedGroup 6 0x2ac072807700fd02ae10f80c3024501fe2b08245080901de06480d700c900060558077073a00041178233000608ac03f825b016102ae03b80e9015a02aa03bc0ab004608cc0c880770b9102b6061865280ef00b403280770b2502ae2a9802301ae1364000822f0466047c001822b00fe096c0724023804608a2052c0df095d02860538098813f00b40464097821a052a035c18b012d0126019809f0206057c06b80e5028a03bc08f8357069600c42618049029601ac050865d0c4a02042e740a1848206042e6409f81ae09ac16080e480d708d406b8033017a02d405c80d302a604641ca838f070a0da414980fb02b60a240c2849a809300cc261804902be05141ab834b066e040c06b80e5058205ec0778031029600d405a809f00d6037c244409f84760a742f8409b814202e40be40498c92035c01980e5028a0b04077835702f600c430d80810b8500ce0b580e702d600cc2a882350ab100ce0b5823d0486192a00fc31504de0472007c12d0032011c02480b5023e0d541a88233003e05fc00780450909009e01380b10066008c1154033814a06e40b980b1013e00b408f80ad06a6059c08280e5027a0aec06780330656121401780ab04e602340bb8250806700cc18e80b30d2a026a056c0a5004e006404f80ad096a069c08a813e815b0294013839d013e00b408f80ad01e602bc033806304d2032a057c027014a0522056c1b901d9029607b8027831202c404f811f02e6009c07280a1024e0aec15280b70d2a095c0998342804f05cc0c480af014a02c404f811f031e111434a839102fe0a0c05b80b5015a0eec062818d004e003c082816b00d2032c13980cc831f047c05082a4804f047c1518695031a009c06586a4831302cc09340af815e049a065c0d701961a1a0b2c27f02f9027e04f812d816a047c1b680e4813f027c071811f06ae04f40588188813f047c09e80b106960d5c0b98165006a00b404f8333090a00bc139816b07ba100c11980bf034e002a04fc11f027a02c41ab806700a619d409680cd042e09cc04f858e8313089c09d822c82cb05cc05b80bd023e02c404d813d044a1a540dc801d8126059400e85670486196a069c189031e08ec069418f8c7208dc31f418b831608ec120861a8317188c11b861c8313190432282350c75025e312862d046a187a00fc097003d061e348801e824f049c00f40f981f2007a0bec3bd003d01fe03f801e812b025400f417b8d26007a0b4c169003d0286050801e8147028c00f4025804a007a04dc09b003d05ce267801e82df0f1400f415f88be007a0a8c26d003d0516203801e827b084400f412987f2007a08fc2fb003d03fe16f801e81fb0bf400f40ef85fe007a071c0e3003d03a613c801e81cb0c3c00f40e1861a007a06ec30b003d035e170801e81a7090431b40b1866a007a055c27305a9029e0948547047a189204cc62d045e04a204bc28509a500be07084ac803b034c0b240198032007c05382fb0422009200cc0a7003e006406b80e905f6057c10883830132024c05e80f70156029c072801b06b605ca00dc217095d006605880ab061a00b400c81b3015e02fc17d80e3015608cc26982c5058e00bc108835b00360074078814501b9006605880ab014e057c00c809706a20d540228314816302ac17d80e3005a02bc05880bb001605bc0398211044a01940c0835b06aa0f5407786750ad6091429040ef834603ba058c0af016102ae0578035003e0bec093830f01ee02aa073c247047609042a640d3848e09042aa40a7803e02bc17d80ff01ce0f6c20b838b080608cc00180a7017e02740ca80d306f5029e13f82fb015e0f6c16f81ad033202ec05380f881cf06cc07f80af017e039c08f80fd06aa049a07ec40304660694005838b01fa1a5208fc2fb023e100c11981a500161a4434a411f85560a9c1c586950572035207fc2fb015e047c18780f70556106c1c580ff06aa035207fc0af01ee0aac20d869481fb07cc06940d7835a02e4145818d038203fc1e3406d80da022e198801e80db007c073803501ae007c039827904e201b42438303095610ac02d82db038611b41fc84b103d2012c1e483cd02a219fc1d583af0406022c15a804304b2087c122813d00ca0f52036c4b9091a01b40ab83210871034e17180fc8153034c0544177848a163a0b2c1650ca905d60e0840882e718cc31482370c4105c60b881730aaa08dc2ae4173847e091432741718cb6199c11c856682db16fc2dc82370b7505ae0b586510a9e08fc324416b82d6091411c865c82d7155c11b855e82cb158c122866c82c714ec12285da82bb159411e866481d703ac2ad8565046e154a075c0eb0cae08fc32640eb848a08e433240c38486091c32b40ab81860ae416f82eb015603aa061c0c3056e0ae401680af054e08cc00580b1836602fa055c0ab0161056e0d5815582120632061c01f05be0ae405782b70552030c18682e102aa1a5415380c902b6057420183c682bb038c105819d034e019c10d412d825a187c31682430a8d056e05781ad080604140c44155803e02bc08f40c985ca007a060c0c9047e030201fc53d007d053e0a785d280830104040815383be062c14f829b0be501060a98041053e0a842e740418082169a0a9c5d10bbe0a742d6414f8b9a0a742d44149832201ea041c08300fa0524122814f0322) (ReplayFast.packedGroup 5 0x6e123823b0a5100562ce8597047a14b2008c00f0002130c00381110706015c0af80b50172045c00e80110996165a008c23b0225003e000822f0066034c086801b00d5002e0c08036800f002c00a8009001e08ac024800b002a003c0048001005a01940908109046200d4033806f009e001c35d80b9002a08ac086806b021e034c0848129020600841a584b502ea051c0084021802a08ac06981290206025c01f812f00230dfc07d840b03060ca2007c00b001e0e0c04d400f801600040af800f01720072007c00b016a0024005810d0002130c05480010012002c07180310082130a005c00f0002002401986b90986002c0af80210456038c12f803500460044012801d006e060400f828102d20dcc0524025804602cc0a78153072a0e3c1b58223030100460af80e3000200b4026841f0d7a00e40a98395007607540ca801100e5008e05d80b702a6007603b838e8033052c014811b020204da007c001001200cc35c800b02be0084115802d006a029409481af083e018c05286b1008a0d4c05081fb0112020411d8534801701d40194009845e000608f813d005a002400580010032009408f827f01fe021405883fb052203e409c8005026a071c0e484df0046031c03080948017002401a80b104e2038c1a880250016036c007808b00da060423081bf083a012c22c400f8032065c08f80d88017006408f800b032e0362005c1790d8a078a004c2250003003c00e83550122047c00480e100020cbc06a836506c60a92000c0090122047c000869500be0de2000c01d06aa00240008171073e131a004c01d005a03a4119806506aa00d40718009030e0efc074823300ca0d441ad80510322002c0df806d0149002e074802700da01740054027805e0234005c1810ad1002600e80e101c600d401680e904660194004835106b601441ee819106aa0004048811f001602fc083810b073a009c01e832f01aa1a3c1f48365038e0fda01ec0e3005a0dfc09584750842060402d8572804f0d541b7816f007a102c03680de803b02440b9800f006a009c1bf801c8123059404e80ff04fe0a4c00c811f01b21b141b18179072101fe202835b07a901e613984b880ef0a041b1816880b3024402c807a800301dc03c8001047a08fc335400180f2000403b865f048e057203cc0770002156c2b0823b02b901de00080eb000201dc03c813901d20fec1ad80c10216027c23a40798272166411f85a080ef000407180eb027214bc074822906b603c42a480790a750006117811f032208cc000816300ee01fc1ad83d5048a14bc03c854880ff08cc03f802d00c901fe0008191046608bc08f80e900ef)) (q (ReplayFast.packedGroup 4 0x42c1c18001045e00b4138807f001600d4257815908f5002e00580130b75002e11f86750a45002607180350002001c117835b095e00240398181091a055c0b6400981c6001c1ad835106aa00b4074800b001219d40858055020207d2004c00701d20004016835506a20d6c117800901c6002c007808b073a038406e8143021e02d405c80470206005c00686a1029a0e54166801f03820a041b281550d1e024c068400f811e052c33a81030285002e03380650d7a006408a8029026100260008007045e0d6c01680e9008601a4004806501c61af403e81408013010c003835b000208bc0418068800f00041178009017a00cc00380fd02be039407f8224800f002405e80330002130c003822500f2008a003c0090002130c003813d067a0d5c05e80a1002a00cc071807b010e03c4011822a801300d4004800f0002130c003801106ae058405180e301fe01cc07280fd067a067c03c801d00150046003800f00220fec0a8815f0149004600d8011005a001c088802101ea042c04680e308ea035c02c4021800e003c008801b004200ac00080e301320494012833b027608a2012c053042e11ba010c087014d006e008800f0002130c086838300ae057c05a80b9003a054c04380a88023001c00a8109020604340084015802a006c2ca823f0a55) (ReplayFast.packedGroup 0 0x10986001c074800904520014071800300e20d6c1fd83550272))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11572 : (runProg 5 (evenMask 217) (s11572,get4 s11572 0) p11572).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h8 h20 h39 h60 h64 h72 h76 h80 h84 h103 h108 h116 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u120 (R u116 (R u84 Z2661 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2667 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2672 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2673 84) 116) 120)
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z4637 u39 39) u60 60) u103 103) u124 124)
  have u81 := (R (R (R (R Z4638 u39 39) u60 60) u103 103) u124 124)
  have u33 := (R (R (R (R Z4639 u39 39) u60 60) u103 103) u124 124)
  have u97 := (R (R (R (R Z4640 u39 39) u60 60) u103 103) u124 124)
  have u36 := (R (R (R (R (R Z5765 u39 39) u60 60) u100 100) u103 103) u124 124)
  have good : Claims4 f s11572 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u29 Z1565 29),Z3765,Z7503⟩,⟨(R u8 Z363 8),(R u109 Z2115 109),(R (R Z5506 u60 60) u124 124),(R u8 Z363 8)⟩,⟨(R u116 (R u84 Z1019 84) 116),(R u109 Z2420 109),Z6274,(R u116 (R u84 Z1019 84) 116)⟩,⟨Z1321,Z2999,Z6971,Z1321⟩⟩,⟨⟨(R u65 Z68 65),(R u36 Z1723 36),(R (R Z5094 u39 39) u103 103),Z7649⟩,⟨Z512,Z2209,(R (R Z5631 u39 39) u103 103),Z512⟩,⟨(R Z1091 u81 81),(R u49 Z2590 49),Z6713,(R Z1091 u81 81)⟩,⟨Z1408,(R Z3205 u128 128),(R Z7017 u108 108),Z1408⟩⟩,⟨⟨(R u65 Z130 65),(R u36 Z1829 36),(R (R Z5190 u60 60) u124 124),(R Z7698 u108 108)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u109 Z2319 109),(R (R (R (R Z5820 u39 39) u60 60) u103 103) u124 124),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1155,(R (R Z2810 u39 39) u56 56),Z6819,Z1155⟩,⟨(R u93 Z1484 93),Z3392,Z7120,(R u93 Z1484 93)⟩⟩,⟨⟨Z292,Z1962,(R (R Z5310 u60 60) u124 124),Z7773⟩,⟨(R u80 (R u76 Z809 76) 80),(R u109 Z2357 109),Z6046,(R u80 (R u76 Z809 76) 80)⟩,⟨(R u120 (R u84 Z1234 84) 120),(R u49 Z2895 49),Z6858,(R u120 (R u84 Z1234 84) 120)⟩,⟨(R u29 Z1503 29),Z3531,Z7180,(R u29 Z1503 29)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u93 Z1583 93),Z3825,Z7514⟩,⟨(R u8 Z372 8),Z2156,(R (R Z5539 u60 60) u124 124),(R u8 Z372 8)⟩,⟨(R u116 (R u84 Z1031 84) 116),(R Z2457 u16 16),Z6450,(R u116 (R u84 Z1031 84) 116)⟩,⟨Z1355,Z3038,Z6979,Z1355⟩⟩,⟨⟨Z88,(R (R (R Z1761 u97 97) u100 100) u114 114),(R (R Z5130 u39 39) u103 103),Z7657⟩,⟨(R u76 Z544 76),(R Z2238 u108 108),(R (R (R (R Z5684 u39 39) u60 60) u103 103) u124 124),(R u76 Z544 76)⟩,⟨Z1111,(R u113 Z2719 113),Z6722,Z1111⟩,⟨Z1414,(R u64 Z3216 64),Z7060,Z1414⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R u109 Z1905 109),Z5213,Z7733⟩,⟨(R u109 (R u93 Z663 93) 109),(R u109 Z2324 109),(R (R (R (R Z5836 u39 39) u60 60) u103 103) u124 124),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1196,(R (R Z2839 u103 103) u115 115),Z6824,Z1196⟩,⟨(R u93 Z1488 93),Z3451,Z7132,(R u93 Z1488 93)⟩⟩,⟨⟨(R Z299 u72 72),Z1971,(R (R Z5440 u60 60) u124 124),Z7794⟩,⟨(R u80 (R u76 Z822 76) 80),(R u109 Z2361 109),Z6066,(R u80 (R u76 Z822 76) 80)⟩,⟨(R u120 Z1242 120),(R u113 Z2933 113),Z6889,(R u120 Z1242 120)⟩,⟨(R u29 Z1510 29),Z3594,Z7312,(R u29 Z1510 29)⟩⟩⟩,⟨⟨⟨Z35,(R u93 Z1594 93),Z3861,Z7541⟩,⟨(R u65 Z441 65),Z2182,(R (R Z5585 u60 60) u124 124),(R u65 Z441 65)⟩,⟨(R u84 Z1036 84),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z6466 u108 108),(R u84 Z1036 84)⟩,⟨Z1359,(R (R Z3047 u115 115) u124 124),(R Z6994 u108 108),Z1359⟩⟩,⟨⟨(R u65 Z115 65),(R (R (R Z1813 u97 97) u100 100) u103 103),Z5158,(R Z7668 u108 108)⟩,⟨Z557,(R u36 Z2247 36),(R (R Z5730 u39 39) u103 103),Z557⟩,⟨Z1133,(R u120 Z2762 120),Z6736,Z1133⟩,⟨(R u76 Z1445 76),(R Z3261 u128 128),Z7087,(R u76 Z1445 76)⟩⟩,⟨⟨(R u65 Z232 65),Z1936,(R (R Z5239 u39 39) u103 103),(R Z7741 u108 108)⟩,⟨Z696,(R u45 Z2330 45),Z5958,Z696⟩,⟨Z1201,(R u120 (R u116 Z2872 116) 120),(R Z6841 u108 108),Z1201⟩,⟨(R u93 Z1492 93),Z3460,Z7143,(R u93 Z1492 93)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z2030,(R (R Z5473 u39 39) u103 103),(R Z7830 u108 108)⟩,⟨(R u84 Z921 84),Z2382,Z6086,(R u84 Z921 84)⟩,⟨(R u93 Z1286 93),Z2965,(R Z6894 u108 108),(R u93 Z1286 93)⟩,⟨(R u93 Z1531 93),Z3616,Z7354,(R u93 Z1531 93)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1627 u16 16),Z5058,Z7635⟩,⟨(R u76 Z497 76),Z2189,(R (R Z5622 u60 60) u124 124),(R u76 Z497 76)⟩,⟨(R u93 Z1077 93),(R u49 Z2529 49),Z6550,(R u93 Z1077 93)⟩,⟨Z1386,(R u109 (R u93 Z3147 93) 109),Z7004,Z1386⟩⟩,⟨⟨(R u65 Z125 65),(R u36 Z1822 36),(R (R (R (R Z5169 u39 39) u60 60) u103 103) u124 124),Z7689⟩,⟨(R u80 (R u76 Z602 76) 80),(R u109 Z2314 109),(R (R (R (R Z5793 u39 39) u60 60) u103 103) u124 124),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1144,(R u120 Z2775 120),(R Z6741 u108 108),Z1144⟩,⟨(R u84 (R u76 Z1453 76) 84),(R u64 Z3280 64),Z7108,(R u84 (R u76 Z1453 76) 84)⟩⟩,⟨⟨(R u8 Z261 8),Z1946,(R (R Z5282 u60 60) u124 124),(R Z7750 u108 108)⟩,⟨(R Z747 u16 16),(R u45 Z2336 45),Z6012,(R Z747 u16 16)⟩,⟨(R u8 Z1215 8),(R u120 Z2882 120),(R Z6849 u108 108),(R u8 Z1215 8)⟩,⟨(R u93 Z1497 93),Z3488,Z7150,(R u93 Z1497 93)⟩⟩,⟨⟨(R u8 Z356 8),(R u120 Z2070 120),Z5480,(R u8 Z356 8)⟩,⟨(R u84 Z967 84),(R u45 Z2395 45),Z6186,(R u84 Z967 84)⟩,⟨(R Z1304 u81 81),(R (R Z2993 u114 114) u124 124),(R Z6925 u108 108),(R Z1304 u81 81)⟩,⟨Z1553,Z3715,Z7375,Z1553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u29 Z1567 29),Z3767,Z7504⟩,⟨(R u8 Z365 8),(R u109 Z2121 109),(R (R Z5507 u60 60) u124 124),(R u8 Z365 8)⟩,⟨(R u116 (R u84 Z1025 84) 116),(R u109 Z2421 109),Z6354,(R u116 (R u84 Z1025 84) 116)⟩,⟨Z1322,(R Z3020 u60 60),Z6973,Z1322⟩⟩,⟨⟨(R u65 Z69 65),(R Z1737 u33 33),(R (R Z5099 u60 60) u124 124),Z7652⟩,⟨Z531,Z2231,(R (R Z5635 u60 60) u124 124),Z531⟩,⟨Z1095,(R u49 Z2591 49),Z6719,Z1095⟩,⟨Z1409,(R Z3206 u128 128),(R Z7020 u108 108),Z1409⟩⟩,⟨⟨Z141,(R u36 Z1831 36),(R (R Z5191 u60 60) u124 124),Z7702⟩,⟨(R u45 (R u29 Z634 29) 45),(R u109 Z2321 109),(R (R (R (R Z5825 u39 39) u60 60) u103 103) u124 124),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1167,(R u120 Z2815 120),Z6820,Z1167⟩,⟨(R u93 Z1485 93),Z3393,Z7128,(R u93 Z1485 93)⟩⟩,⟨⟨(R Z294 u72 72),Z1963,(R (R Z5311 u60 60) u124 124),Z7774⟩,⟨(R u80 (R u76 Z810 76) 80),(R u109 Z2358 109),Z6054,(R u80 (R u76 Z810 76) 80)⟩,⟨(R u120 Z1236 120),(R u113 Z2921 113),Z6860,(R u120 Z1236 120)⟩,⟨(R u29 Z1505 29),Z3536,Z7207,(R u29 Z1505 29)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u93 Z1590 93),Z3830,Z7531⟩,⟨(R (R u8 Z375 8) u16 16),Z2159,(R (R Z5556 u60 60) u124 124),(R (R u8 Z375 8) u16 16)⟩,⟨(R u116 (R u84 Z1033 84) 116),(R u80 Z2470 80),Z6454,(R u116 (R u84 Z1033 84) 116)⟩,⟨Z1356,Z3041,Z6984,Z1356⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1762 u97 97) u100 100) u114 114),(R (R Z5140 u39 39) u103 103),Z7658⟩,⟨(R u76 Z545 76),(R Z2239 u108 108),(R (R Z5717 u39 39) u103 103),(R u76 Z545 76)⟩,⟨Z1114,Z2731,Z6723,Z1114⟩,⟨(R u84 Z1441 84),(R Z3258 u128 128),(R Z7061 u108 108),(R u84 Z1441 84)⟩⟩,⟨⟨(R u1 Z195 1),(R u109 Z1906 109),(R (R Z5219 u60 60) u124 124),(R Z7734 u108 108)⟩,⟨(R u109 (R u93 Z664 93) 109),(R u109 Z2326 109),(R (R Z5851 u60 60) u124 124),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1197,(R u120 (R u116 Z2867 116) 120),Z6831,Z1197⟩,⟨(R u93 Z1489 93),Z3452,Z7133,(R u93 Z1489 93)⟩⟩,⟨⟨Z300,Z1972,(R (R Z5446 u39 39) u103 103),(R Z7798 u108 108)⟩,⟨(R u80 (R Z827 u72 72) 80),(R u109 Z2362 109),Z6070,(R u80 (R Z827 u72 72) 80)⟩,⟨(R u120 (R u84 Z1245 84) 120),(R u113 Z2934 113),Z6891,(R u120 (R u84 Z1245 84) 120)⟩,⟨(R u93 Z1527 93),Z3613,Z7334,(R u93 Z1527 93)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u93 Z1595 93),Z3868,Z7542⟩,⟨Z455,(R Z2183 u108 108),(R (R Z5595 u60 60) u124 124),Z455⟩,⟨(R u29 Z1044 29),(R u113 Z2515 113),Z6474,(R u29 Z1044 29)⟩,⟨Z1368,(R (R Z3049 u115 115) u124 124),Z6996,Z1368⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R (R Z1814 u97 97) u100 100) u103 103) u115 115),(R (R Z5162 u60 60) u124 124),(R Z7670 u108 108)⟩,⟨(R u80 (R u76 Z592 76) 80),(R u36 Z2253 36),(R (R Z5735 u60 60) u124 124),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1140,(R u120 Z2764 120),Z6738,Z1140⟩,⟨(R u84 (R u76 Z1447 76) 84),(R u64 Z3267 64),(R Z7088 u108 108),(R u84 (R u76 Z1447 76) 84)⟩⟩,⟨⟨(R u65 Z233 65),Z1937,(R (R Z5244 u60 60) u124 124),Z7743⟩,⟨(R u80 Z712 80),(R u45 Z2331 45),Z5982,(R u80 Z712 80)⟩,⟨Z1203,(R u120 (R u116 Z2873 116) 120),Z6843,Z1203⟩,⟨(R u93 Z1493 93),Z3462,(R Z7145 u108 108),(R u93 Z1493 93)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R u36 (R u8 Z2043 8) 36),Z5474,(R (R Z350 u72 72) u103 103)⟩,⟨(R u84 Z923 84),(R u45 Z2383 45),Z6138,(R u84 Z923 84)⟩,⟨(R u93 Z1287 93),Z2978,Z6898,(R u93 Z1287 93)⟩,⟨(R u93 Z1533 93),Z3620,Z7362,(R u93 Z1533 93)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u80 Z1638 80),Z5064,Z7643⟩,⟨(R u76 Z499 76),Z2197,(R (R Z5625 u39 39) u103 103),(R u76 Z499 76)⟩,⟨(R u93 Z1082 93),(R u49 Z2586 49),Z6582,(R u93 Z1082 93)⟩,⟨Z1388,(R u109 (R u93 Z3150 93) 109),Z7007,Z1388⟩⟩,⟨⟨(R u65 Z126 65),(R u36 Z1823 36),(R (R Z5175 u60 60) u124 124),(R Z7690 u108 108)⟩,⟨(R u80 (R u76 Z603 76) 80),(R u109 Z2315 109),(R (R Z5799 u60 60) u124 124),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1145,(R u120 Z2776 120),Z6743,Z1145⟩,⟨(R u84 (R u76 Z1456 76) 84),Z3318,Z7109,(R u84 (R u76 Z1456 76) 84)⟩⟩,⟨⟨(R u8 Z262 8),Z1951,(R (R (R (R Z5289 u39 39) u60 60) u103 103) u124 124),(R Z7751 u108 108)⟩,⟨(R Z748 u16 16),(R u45 Z2338 45),Z6014,(R Z748 u16 16)⟩,⟨Z1229,(R u120 (R u116 Z2885 116) 120),Z6851,Z1229⟩,⟨(R u93 Z1499 93),Z3503,(R Z7153 u108 108),(R u93 Z1499 93)⟩⟩,⟨⟨(R u8 Z357 8),(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R (R Z5485 u39 39) u60 60) u103 103) u124 124),(R u8 Z357 8)⟩,⟨Z979,(R u109 Z2409 109),Z6198,Z979⟩,⟨Z1307,(R (R Z2994 u114 114) u124 124),Z6950,Z1307⟩,⟨(R u29 Z1554 29),Z3756,(R Z7380 u108 108),(R u29 Z1554 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u93 Z1580 93),Z3816,(R Z7505 u108 108)⟩,⟨(R u8 Z366 8),(R u109 Z2122 109),(R (R Z5513 u39 39) u103 103),(R u8 Z366 8)⟩,⟨(R u116 (R u84 Z1028 84) 116),(R u109 Z2424 109),Z6382,(R u116 (R u84 Z1028 84) 116)⟩,⟨Z1323,(R Z3023 u60 60),Z6974,Z1323⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1759 u97 97) u100 100) u114 114),(R (R Z5112 u60 60) u124 124),(R Z7653 u108 108)⟩,⟨(R Z536 u12 12),(R Z2236 u108 108),(R (R Z5672 u39 39) u103 103),(R Z536 u12 12)⟩,⟨Z1107,(R u49 Z2682 49),Z6720,Z1107⟩,⟨Z1410,(R Z3207 u128 128),Z7045,Z1410⟩⟩,⟨⟨(R u36 (R u8 Z154 8) 36),(R u36 Z1833 36),Z5208,(R Z7705 u108 108)⟩,⟨(R u109 (R u93 Z654 93) 109),(R u109 Z2322 109),(R (R (R (R Z5829 u39 39) u60 60) u103 103) u124 124),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1172,(R u120 Z2817 120),Z6821,Z1172⟩,⟨(R u93 Z1486 93),Z3395,Z7129,(R u93 Z1486 93)⟩⟩,⟨⟨(R Z295 u72 72),Z1965,Z5422,(R Z7777 u108 108)⟩,⟨(R u80 (R u76 Z815 76) 80),(R u109 Z2359 109),Z6055,(R u80 (R u76 Z815 76) 80)⟩,⟨(R u84 Z1238 84),(R u113 Z2927 113),(R Z6864 u108 108),(R u84 Z1238 84)⟩,⟨(R u29 Z1506 29),Z3575,Z7257,(R u29 Z1506 29)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u93 Z1591 93),Z3852,Z7534⟩,⟨(R (R u8 Z377 8) u16 16),Z2170,(R (R (R (R Z5563 u39 39) u60 60) u103 103) u124 124),(R (R u8 Z377 8) u16 16)⟩,⟨(R u116 (R u84 Z1034 84) 116),(R u80 Z2476 80),Z6458,(R u116 (R u84 Z1034 84) 116)⟩,⟨Z1357,Z3044,Z6992,Z1357⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1763 u97 97) u114 114),(R (R Z5145 u60 60) u124 124),(R Z7660 u108 108)⟩,⟨(R u76 Z547 76),(R Z2240 u108 108),(R (R Z5722 u60 60) u124 124),(R u76 Z547 76)⟩,⟨Z1116,Z2734,(R Z6724 u108 108),Z1116⟩,⟨(R u76 Z1442 76),(R Z3259 u128 128),Z7066,(R u76 Z1442 76)⟩⟩,⟨⟨(R u65 Z221 65),(R u109 Z1917 109),Z5224,Z7736⟩,⟨(R Z694 u16 16),(R u109 Z2328 109),(R (R Z5861 u60 60) u124 124),(R Z694 u16 16)⟩,⟨Z1198,(R u120 Z2869 120),Z6839,Z1198⟩,⟨(R u93 Z1490 93),Z3455,Z7137,(R u93 Z1490 93)⟩⟩,⟨⟨(R u8 Z308 8),Z1974,(R (R Z5456 u39 39) u103 103),(R Z7800 u108 108)⟩,⟨(R (R Z906 u17 17) u20 20),(R u109 Z2363 109),(R Z6074 u108 108),(R (R Z906 u17 17) u20 20)⟩,⟨(R u29 Z1255 29),Z2942,Z6892,(R u29 Z1255 29)⟩,⟨(R u93 Z1528 93),Z3614,(R Z7336 u108 108),(R u93 Z1528 93)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1606,Z3875,(R Z7547 u108 108)⟩,⟨Z478,(R Z2184 u108 108),(R (R Z5605 u60 60) u124 124),Z478⟩,⟨(R u93 Z1070 93),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),Z6514,(R u93 Z1070 93)⟩,⟨Z1369,(R (R Z3050 u115 115) u124 124),Z7001,Z1369⟩⟩,⟨⟨(R u65 Z117 65),(R u36 Z1819 36),Z5163,(R Z7671 u108 108)⟩,⟨(R u80 (R u76 Z596 76) 80),(R u45 Z2303 45),(R (R Z5750 u60 60) u124 124),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1142,Z2770,Z6739,Z1142⟩,⟨(R u84 Z1450 84),(R u64 Z3268 64),Z7097,(R u84 Z1450 84)⟩⟩,⟨⟨Z244,Z1940,(R (R Z5260 u39 39) u103 103),Z7745⟩,⟨Z722,(R u45 Z2332 45),Z5990,Z722⟩,⟨(R u8 Z1204 8),(R u120 (R u116 Z2878 116) 120),Z6845,(R u8 Z1204 8)⟩,⟨(R u93 Z1494 93),Z3463,Z7148,(R u93 Z1494 93)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R u8 Z2045 8),(R (R Z5478 u60 60) u124 124),(R (R Z351 u72 72) u103 103)⟩,⟨Z936,(R u45 Z2385 45),Z6150,Z936⟩,⟨(R u93 Z1292 93),Z2979,Z6923,(R u93 Z1292 93)⟩,⟨(R u93 Z1535 93),Z3639,Z7367,(R u93 Z1535 93)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1654 u128 128),(R (R Z5070 u60 60) u124 124),Z7644⟩,⟨(R u76 Z501 76),Z2198,(R (R (R (R Z5629 u39 39) u60 60) u103 103) u124 124),(R u76 Z501 76)⟩,⟨(R u93 Z1083 93),(R u49 Z2587 49),Z6610,(R u93 Z1083 93)⟩,⟨Z1404,(R u109 (R u93 Z3151 93) 109),(R Z7009 u108 108),Z1404⟩⟩,⟨⟨(R u65 Z127 65),(R u36 Z1825 36),Z5176,Z7694⟩,⟨(R u80 (R u76 Z608 76) 80),(R u109 Z2317 109),(R (R Z5814 u60 60) u124 124),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1146,Z2780,Z6798,Z1146⟩,⟨(R u29 Z1477 29),Z3323,Z7110,(R u29 Z1477 29)⟩⟩,⟨⟨(R u8 Z263 8),Z1954,(R (R Z5295 u60 60) u124 124),(R Z7769 u108 108)⟩,⟨Z776,(R u45 Z2339 45),Z6030,Z776⟩,⟨(R u120 Z1231 120),(R (R u120 Z2890 120) u128 128),Z6853,(R u120 Z1231 120)⟩,⟨(R u29 Z1501 29),Z3506,(R Z7154 u108 108),(R u29 Z1501 29)⟩⟩,⟨⟨(R u8 Z359 8),(R u45 Z2084 45),(R (R Z5491 u60 60) u124 124),(R u8 Z359 8)⟩,⟨(R (R Z988 u81 81) u115 115),(R u109 Z2411 109),(R Z6206 u108 108),(R (R Z988 u81 81) u115 115)⟩,⟨Z1309,(R (R Z2996 u114 114) u124 124),(R Z6952 u108 108),Z1309⟩,⟨(R u29 Z1555 29),Z3758,Z7395,(R u29 Z1555 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u93 Z1581 93),Z3823,Z7509⟩,⟨(R u8 Z369 8),Z2151,(R (R Z5534 u39 39) u103 103),(R u8 Z369 8)⟩,⟨(R u116 (R u84 Z1030 84) 116),Z2435,Z6430,(R u116 (R u84 Z1030 84) 116)⟩,⟨Z1354,Z3037,(R Z6975 u108 108),Z1354⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1760 u97 97) u100 100),(R (R Z5124 u60 60) u124 124),Z7655⟩,⟨(R u76 Z542 76),(R Z2237 u108 108),(R (R Z5680 u39 39) u103 103),(R u76 Z542 76)⟩,⟨Z1108,(R u113 Z2708 113),Z6721,Z1108⟩,⟨Z1411,(R Z3208 u128 128),Z7059,Z1411⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),(R u36 Z1836 36),Z5211,(R Z7715 u108 108)⟩,⟨(R u109 (R u93 Z660 93) 109),(R u109 Z2323 109),(R (R (R (R Z5835 u39 39) u60 60) u103 103) u124 124),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1195,(R u120 Z2822 120),(R Z6822 u108 108),Z1195⟩,⟨(R u93 Z1487 93),Z3427,(R Z7130 u108 108),(R u93 Z1487 93)⟩⟩,⟨⟨(R Z297 u72 72),Z1969,Z5434,(R Z7779 u108 108)⟩,⟨(R u80 (R u76 Z816 76) 80),(R u109 Z2360 109),Z6062,(R u80 (R u76 Z816 76) 80)⟩,⟨(R u120 (R u84 Z1240 84) 120),(R u113 Z2928 113),(R Z6866 u108 108),(R u120 (R u84 Z1240 84) 120)⟩,⟨(R u29 Z1508 29),Z3589,(R Z7265 u108 108),(R u29 Z1508 29)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u93 Z1592 93),Z3857,(R Z7539 u108 108)⟩,⟨(R u1 Z408 1),Z2179,(R (R Z5584 u60 60) u124 124),(R u1 Z408 1)⟩,⟨(R u116 (R u84 Z1035 84) 116),(R (R Z2482 u108 108) u128 128),Z6462,(R u116 (R u84 Z1035 84) 116)⟩,⟨Z1358,(R (R Z3046 u115 115) u124 124),Z6993,Z1358⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R (R Z1812 u97 97) u100 100) u103 103) u115 115),(R (R Z5157 u39 39) u103 103),Z7662⟩,⟨(R u76 Z548 76),Z2243,(R (R (R (R Z5729 u39 39) u60 60) u103 103) u124 124),(R u76 Z548 76)⟩,⟨Z1119,(R Z2757 u56 56),Z6726,Z1119⟩,⟨(R u84 Z1444 84),(R Z3260 u128 128),Z7086,(R u84 Z1444 84)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1920 u97 97) u103 103),(R (R Z5232 u60 60) u124 124),Z7738⟩,⟨(R Z695 u16 16),Z2329,Z5954,(R Z695 u16 16)⟩,⟨Z1199,(R u120 Z2870 120),Z6840,Z1199⟩,⟨(R u93 Z1491 93),Z3458,(R Z7138 u108 108),(R u93 Z1491 93)⟩⟩,⟨⟨(R Z347 u72 72),Z1975,(R (R Z5461 u60 60) u124 124),(R Z7801 u108 108)⟩,⟨(R u84 Z920 84),(R u109 Z2365 109),Z6082,(R u84 Z920 84)⟩,⟨(R u93 Z1281 93),Z2946,Z6893,(R u93 Z1281 93)⟩,⟨(R u93 Z1530 93),Z3615,Z7341,(R u93 Z1530 93)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 Z1624 64),Z3881,(R Z7590 u108 108)⟩,⟨(R u76 Z488 76),(R Z2185 u108 108),(R (R Z5617 u39 39) u103 103),(R u76 Z488 76)⟩,⟨(R u93 Z1076 93),(R u49 Z2528 49),Z6538,(R u93 Z1076 93)⟩,⟨Z1383,(R u109 (R u93 Z3141 93) 109),(R Z7002 u108 108),Z1383⟩⟩,⟨⟨(R u65 Z118 65),(R u36 Z1820 36),Z5164,Z7688⟩,⟨(R u80 (R u76 Z597 76) 80),(R u109 Z2313 109),(R (R Z5751 u60 60) u124 124),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1143,(R u120 Z2774 120),Z6740,Z1143⟩,⟨(R u76 Z1451 76),(R u64 Z3274 64),Z7099,(R u76 Z1451 76)⟩⟩,⟨⟨Z247,Z1943,(R (R Z5265 u60 60) u124 124),(R Z7749 u108 108)⟩,⟨Z724,(R u45 Z2333 45),Z6010,Z724⟩,⟨(R u8 Z1209 8),(R u120 (R u116 Z2879 116) 120),Z6848,(R u8 Z1209 8)⟩,⟨(R u93 Z1496 93),Z3464,Z7149,(R u93 Z1496 93)⟩⟩,⟨⟨(R u8 Z354 8),(R u36 (R u8 Z2048 8) 36),Z5479,(R u8 Z354 8)⟩,⟨(R (R Z960 u17 17) u20 20),(R u45 Z2386 45),Z6182,(R (R Z960 u17 17) u20 20)⟩,⟨(R u93 Z1293 93),Z2991,Z6924,(R u93 Z1293 93)⟩,⟨(R u93 Z1536 93),Z3675,(R Z7370 u108 108),(R u93 Z1536 93)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1712,Z5093,(R Z7645 u108 108)⟩,⟨Z510,Z2199,(R (R Z5630 u39 39) u103 103),Z510⟩,⟨(R u93 Z1088 93),(R u49 Z2588 49),(R Z6634 u108 108),(R u93 Z1088 93)⟩,⟨Z1407,(R u64 Z3169 64),Z7011,Z1407⟩⟩,⟨⟨(R u65 Z129 65),(R u36 Z1827 36),(R (R Z5180 u60 60) u124 124),Z7697⟩,⟨(R (R u76 Z615 76) u108 108),(R u109 Z2318 109),(R (R Z5815 u60 60) u124 124),(R (R u76 Z615 76) u108 108)⟩,⟨Z1147,Z2787,Z6818,Z1147⟩,⟨(R u29 Z1483 29),Z3335,(R Z7111 u108 108),(R u29 Z1483 29)⟩⟩,⟨⟨Z283,Z1957,(R (R Z5300 u60 60) u124 124),Z7771⟩,⟨(R u80 (R u76 Z804 76) 80),(R u109 Z2356 109),Z6034,(R u80 (R u76 Z804 76) 80)⟩,⟨(R u84 Z1232 84),Z2893,(R Z6856 u108 108),(R u84 Z1232 84)⟩,⟨(R u29 Z1502 29),Z3528,(R Z7156 u108 108),(R u29 Z1502 29)⟩⟩,⟨⟨(R u8 Z360 8),(R u109 Z2110 109),(R (R Z5496 u60 60) u124 124),(R u8 Z360 8)⟩,⟨(R u84 Z1018 84),(R u109 Z2412 109),Z6214,(R u84 Z1018 84)⟩,⟨Z1310,(R (R Z2998 u114 114) u124 124),Z6956,Z1310⟩,⟨(R u29 Z1556 29),Z3759,Z7493,(R u29 Z1556 29)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11572 ok11572)
