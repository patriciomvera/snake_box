import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s34652 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457325) (lf 8560226095687728234544) (lf 57349)) (node (lf 828759099600830600) (lf 1135023665269669972) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 963880284776317062) (lf 9298239982621621616704) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274535) (lf 1130534363923857512) (lf 7047274535) (lf 7047274535))) (node (node (lf 4899020805) (lf 3490135) (lf 4899020805) (lf 4899020805)) (node (lf 1450033) (lf 131953475846196) (lf 1450033) (lf 1450033)) (node (lf 8707854107422429315212) (lf 882790748511567884) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091565) (lf 8707908112678497615880) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46732801187861) (lf 13087653934) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633159703) (lf 7822320292945868685340) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 738675561106538518) (lf 1761367) (lf 1761367)) (node (lf 1085497268139327664) (lf 8707538824106122330132) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12953313437) (lf 918828892922937388) (lf 12953313437) (lf 12953313437)) (node (lf 12685058221) (lf 7084360467899201519662) (lf 12685058221) (lf 12685058221)) (node (lf 6376054863) (lf 1044931880975925296) (lf 6376054863) (lf 6376054863)) (node (lf 1720439936224313406) (lf 7674728322658879438870) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 1597579) (lf 3506487) (lf 9076734934150581715000) (lf 1597579)) (node (lf 33538393350181) (lf 112160655638556) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912455614661) (lf 9298239994716249522262) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 5534689829625983565832) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887652997285959254020) (lf 3342691) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12953460909) (lf 138551351017536) (lf 12953460909) (lf 12953460909)) (node (lf 62127843434573) (lf 1130484879860072462) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449960495) (lf 7305649320498383061004) (lf 7449960495) (lf 7449960495))) (node (node (lf 5838725143) (lf 14362894422) (lf 5838725143) (lf 5838725143)) (node (lf 4362543159) (lf 7084360459103108497438) (lf 4362543159) (lf 4362543159)) (node (lf 1761493) (lf 1130533258909286422) (lf 1761493) (lf 1761493)) (node (lf 13724904574675183108148) (lf 8560081965106489327636) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1351717) (lf 1135014320159031342) (lf 1351717) (lf 1351717)) (node (lf 12953575607) (lf 8855337970971087274030) (lf 12953575607) (lf 12953575607)) (node (lf 876645) (lf 1044936279022436408) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 7305658340891777351716) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 9076843027138708570180) (lf 10000343173)) (node (lf 130304812884109) (lf 123155906297886) (lf 130304812884109) (lf 130304812884109)) (node (lf 15638077641) (lf 1130494775062216712) (lf 15638077641) (lf 15638077641)) (node (lf 1974505) (lf 7305649318299359805448) (lf 1974505) (lf 1974505))) (node (node (lf 43432789794827) (lf 3424627) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339638579237) (lf 15033172046) (lf 31339638579237) (lf 31339638579237)) (node (lf 131955422757064) (lf 1044920335231418382) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856946257) (lf 6051207674188580175886) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1543675913) (lf 864780749122306076) (lf 1543675913) (lf 1543675913)) (node (lf 11584834534455200006170) (lf 7822338308443889827870) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810587) (lf 1044925283906158628) (lf 1810587) (lf 1810587)) (node (lf 7986896983) (lf 9002902902068126203924) (lf 7986896983) (lf 7986896983))) (node (node (lf 10846928735012479320070) (lf 1080971125167358006) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 581699) (lf 9298059832039456702516) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 1062957274601717828) (lf 1892515) (lf 1892515)) (node (lf 3326221) (lf 8560181053094384680996) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617368583) (lf 3457357) (lf 9003056057440805912656) (lf 2617368583)) (node (lf 61027123585063) (lf 109962840309806) (lf 61027123585063) (lf 61027123585063)) (node (lf 100344827939109294114947140) (lf 1130534357481406472) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930605) (lf 8560172030501967134728) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1204243) (lf 3359103) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 7527046286976412385308) (lf 134702322458773) (lf 134702322458773)) (node (lf 51132995510293) (lf 1130504671472320532) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129454063665) (lf 9076626824669780443150) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10478164980977407000588) (lf 918821190502998046) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9224227824150015983770) (lf 8855247897879028072492) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820701) (lf 1130531060959739942) (lf 6241820701) (lf 6241820701)) (node (lf 2007225) (lf 7674584207470803320854) (lf 2007225) (lf 2007225))) (node (node (lf 12416589991) (lf 963880284506996808) (lf 12416589991) (lf 12416589991)) (node (lf 112713432342661) (lf 1135007169977630774) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 1098987171132375110) (lf 7852564517) (lf 7852564517)) (node (lf 3473695) (lf 7674728331454972461094) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 548871) (lf 3506479) (lf 8707908134668730171440) (lf 548871)) (node (lf 1044936280432230536) (lf 1135024762163740739) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1646665) (lf 9298113886230101524552) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 1130538761970434152) (lf 7986798663) (lf 7986798663))) (node (node (lf 109960357789828) (lf 3440987) (lf 109960357789828) (lf 109960357789828)) (node (lf 62126769446957) (lf 112162400469046) (lf 62126769446957) (lf 62126769446957)) (node (lf 61028331806791) (lf 936833944040112140) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127393965) (lf 9076861008551869251592) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117110136283269) (lf 12885450816) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669479) (lf 1080949679992717340) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104422856248672278) (lf 1130500273559961622) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577896691) (lf 7231862348601457147924) (lf 16577896691) (lf 16577896691))) (node (node (lf 12886196380) (lf 1080958479508570156) (lf 12886196380) (lf 12886196380)) (node (lf 16980091053) (lf 7084369475098456277038) (lf 16980091053) (lf 16980091053)) (node (lf 6375989279) (lf 1071953478740197424) (lf 6375989279) (lf 6375989279)) (node (lf 925793) (lf 7674737329858134196246) (lf 925793) (lf 925793)))) (node (node (node (lf 1089541) (lf 3277113) (lf 8560181070686570725444) (lf 1089541)) (node (lf 33538124849165) (lf 123155772080156) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027399367) (lf 137998775836694) (lf 14027399367) (lf 14027399367)) (node (lf 13282160193960349040712) (lf 7305577260705321746440) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112710479093899) (lf 3260777) (lf 112710479093899) (lf 112710479093899)) (node (lf 1080969475564880044) (lf 117661166649416) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53331750395977) (lf 738675560569667598) (lf 53331750395977) (lf 53331750395977)) (node (lf 110620845065368920025317422) (lf 8707745985290935238668) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 47832447049751) (lf 16107462768) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639157) (lf 9297969747952281223198) (lf 12416639157) (lf 12416639157)) (node (lf 1745097) (lf 1107970730551590934) (lf 1745097) (lf 1745097)) (node (lf 16443662517) (lf 7674674278363839266836) (lf 16443662517) (lf 16443662517))) (node (node (lf 10773348927598900822020) (lf 918833285130903604) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819292319) (lf 9298077843139431333934) (lf 12819292319) (lf 12819292319)) (node (lf 843843) (lf 1071957876786708536) (lf 843843) (lf 843843)) (node (lf 3547567) (lf 7231916400593078714404) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 8560226107782356140102) (lf 11074117765)) (node (lf 8707709976289488486540) (lf 98967589650476) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5302231115) (lf 1130504670667014152) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 7231916385199915925512) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961593097067773902854) (lf 3309941) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 64325255864341) (lf 123159530176596) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728595) (lf 1130534357884059662) (lf 1728595) (lf 1728595)) (node (lf 62129856913457) (lf 6125057700878335901710) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 153933104447496) (lf 963859940924637212) (lf 153933104447496) (lf 153933104447496)) (node (lf 1548443) (lf 1134993975838097438) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 1107975678689460260) (lf 2056403) (lf 2056403)) (node (lf 16577880279) (lf 8781587009179482718228) (lf 16577880279) (lf 16577880279))) (node (node (lf 88859811120685952352403462) (lf 105558351282211) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630403) (lf 7896161325630509187124) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 1098986071620747332) (lf 1990851) (lf 1990851)) (node (lf 3522835) (lf 9076689887159191650340) (lf 3522835) (lf 3522835)))) (node (node (node (lf 4765048839) (lf 3178833) (lf 9076861048134287851600) (lf 4765048839)) (node (lf 91277957943849737030778894) (lf 117659421818926) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 112713566560397) (lf 698136016963354636) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016824881924623630630956) (lf 9076680864566774104072) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 82814444134824463330082835) (lf 3506559) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002839869819446395028) (lf 6715425576528734748700) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308438262509879316) (lf 1130512368053829652) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507192107185) (lf 7674737325460087685134) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12684861589) (lf 1080950779504255006) (lf 12684861589) (lf 12684861589)) (node (lf 4362575901) (lf 8855301941074556616748) (lf 4362575901) (lf 4362575901)) (node (lf 15101305037) (lf 1130534359494672422) (lf 15101305037) (lf 15101305037)) (node (lf 2056435) (lf 7305658333195195957270) (lf 2056435) (lf 2056435))) (node (node (lf 15637880999) (lf 112161125417036) (lf 15637880999) (lf 15637880999)) (node (lf 8412670170696942895236) (lf 918839882334961728) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 1044949473161969744) (lf 15638241477) (lf 15638241477)) (node (lf 3195173) (lf 9076689888258703278118) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 8560172056890246201400) (lf 1204357)) (node (lf 11611234443) (lf 1135030264486920288) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874311) (lf 7896161338824648720460) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 1130537662727225452) (lf 16577798375) (lf 16577798375))) (node (node (lf 9597722763) (lf 3318163) (lf 9597722763) (lf 9597722763)) (node (lf 1369155863667154990) (lf 138550679928886) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 43435743043599) (lf 1062934733606715404) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298240007368015970476) (lf 7231790286609372577804) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 954862087049461892) (lf 13691543628) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651925158) (lf 9298113862040845713436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134423) (lf 1130511268676403222) (lf 14430134423) (lf 14430134423)) (node (lf 16309182643) (lf 7305658332095684329492) (lf 16309182643) (lf 16309182643))) (node (node (lf 15033958558) (lf 878307492130979886) (lf 15033958558) (lf 15033958558)) (node (lf 4362592287) (lf 8855256906177794457646) (lf 4362592287) (lf 4362592287)) (node (lf 14967038111) (lf 1107982275759226928) (lf 14967038111) (lf 14967038111)) (node (lf 7584096321) (lf 8707800033984021921814) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 4630585349) (lf 3506491) (lf 8560226106682844512324) (lf 4630585349)) (node (lf 97318390292621) (lf 95668115193886) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490512009) (lf 698136016694919176) (lf 13490512009) (lf 13490512009)) (node (lf 16175145191) (lf 8781316786604770230280) (lf 16175145191) (lf 16175145191))) (node (node (lf 774704907278172292) (lf 3195245) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282405043) (lf 13690847308) (lf 12282405043) (lf 12282405043)) (node (lf 12396716465226540220488) (lf 1130500273023090702) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1080995317913796782) (lf 8781587004781436207116) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118208171532423) (lf 16912449603) (lf 118208171532423) (lf 118208171532423)) (node (lf 1515703) (lf 8855256897381701435422) (lf 1515703) (lf 1515703)) (node (lf 761931) (lf 828752501791981604) (lf 761931) (lf 761931)) (node (lf 16980549845) (lf 7674728321559367811092) (lf 16980549845) (lf 16980549845))) (node (node (lf 15369347237) (lf 1080971125033140276) (lf 15369347237) (lf 15369347237)) (node (lf 4362543153) (lf 7896026217641687826484) (lf 4362543153) (lf 4362543153)) (node (lf 1892581) (lf 1107986673805738040) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 7231952429390097743908) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221798021) (lf 3227975) (lf 9076734941847163109446) (lf 13221798021)) (node (lf 26941189349415) (lf 11543363628) (lf 26941189349415) (lf 26941189349415)) (node (lf 1053954476615417994) (lf 1130512367248523272) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726091) (lf 7231952413996934955016) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938911371) (lf 3277175) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025198314593337364) (lf 131955757547606) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 1130485979774369812) (lf 14430150867) (lf 14430150867)) (node (lf 7584194665) (lf 7305649321597894688782) (lf 7584194665) (lf 7584194665))) (node (node (lf 237595) (lf 1134996726765027356) (lf 237595) (lf 237595)) (node (lf 1564827) (lf 6641611587432091074604) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 1130504672680280102) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16577650871) (lf 9003056024455457079316) (lf 16577650871) (lf 16577650871))) (node (node (lf 15503646887) (lf 963875879145463872) (lf 15503646887) (lf 15503646887)) (node (lf 46734412161093) (lf 7527136373262611120182) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 936857584546742342) (lf 7315726437) (lf 7315726437)) (node (lf 3391773) (lf 9002947946860493013028) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355786375) (lf 3391829) (lf 9076870070726705397868) (lf 13355786375)) (node (lf 131403519221903) (lf 100067638165556) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323533) (lf 1130485979237498892) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091627) (lf 8781541966586139164680) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12013723795) (lf 13087506460) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796967) (lf 7822230220953321111580) (lf 31339772796967) (lf 31339772796967)) (node (lf 117112149942421) (lf 1130531059751780372) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507057856721) (lf 9076861011850404134926) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1302559) (lf 1135014319085289502) (lf 1302559) (lf 1302559)) (node (lf 8389107765) (lf 7822338316140471222316) (lf 8389107765) (lf 8389107765)) (node (lf 14832803997) (lf 828759098861748272) (lf 14832803997) (lf 14832803997)) (node (lf 14020088509751603462204) (lf 7674638250666331865110) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 15637815461) (lf 1080976073842098252) (lf 15637815461) (lf 15637815461)) (node (lf 47833655336967) (lf 954868679756595264) (lf 47833655336967) (lf 47833655336967)) (node (lf 15906676901) (lf 1071971070926241872) (lf 15906676901) (lf 15906676901)) (node (lf 3326245) (lf 9076861025044543668262) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3506485) (lf 9076689898154307928120) (lf 1204359)) (node (lf 8633859947400709554314) (lf 95667980976156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 9298239989218691383372) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 1130537662861443182) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 3539297) (lf 1155085) (lf 1155085)) (node (lf 132503030849709) (lf 116561118134336) (lf 132503030849709) (lf 132503030849709)) (node (lf 100949364644900102929465358) (lf 1098963530625744908) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211047) (lf 8781316788803793485836) (lf 7584211047) (lf 7584211047))) (node (node (lf 2080563219) (lf 1597518) (lf 2080563219) (lf 2080563219)) (node (lf 9076653868811560468630) (lf 7084333437505344225310) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577650839) (lf 1130517865746268182) (lf 16577650839) (lf 16577650839)) (node (lf 64329148440629) (lf 6789194534027151147028) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1351843) (lf 95668451000366) (lf 1351843) (lf 1351843)) (node (lf 516151) (lf 864786791201767470) (lf 516151) (lf 516151)) (node (lf 1843423) (lf 891813891691561016) (lf 1843423) (lf 1843423)) (node (lf 3195139) (lf 9076861016248450646038) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483200005) (lf 3408193) (lf 9076734940747651481668) (lf 2483200005)) (node (lf 103915728511117) (lf 112160789856286) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912455598217) (lf 698140414741495816) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145189) (lf 7305586267904576503816) (lf 16175145189) (lf 16175145189))) (node (node (lf 7527046286980775231620) (lf 3162479) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16308953267) (lf 131955086458956) (lf 16308953267) (lf 16308953267)) (node (lf 132505178579145) (lf 891797947900542990) (lf 132505178579145) (lf 132505178579145)) (node (lf 131407344877742) (lf 5534689832924518449166) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 963870386419851410) (lf 783715955829489692) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1581241) (lf 864777995108745246) (lf 1581241) (lf 1581241)) (node (lf 12765570287955020955674) (lf 1130512369127571492) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 16443416757) (lf 7674737328758622568468) (lf 16443416757) (lf 16443416757))) (node (node (lf 125906229502117) (lf 878307492667850806) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559217) (lf 7822284277342989189172) (lf 12953559217) (lf 12953559217)) (node (lf 1876131) (lf 936856485035114564) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 7305793448880598712356) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1543577607) (lf 3162443) (lf 9076861042636729712710) (lf 1543577607)) (node (lf 61026184060943) (lf 138550008840236) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162629) (lf 1130531058946473992) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 8707691939896383438856) (lf 1941613) (lf 1941613))) (node (node (lf 95667109314694) (lf 3219847) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702591025317) (lf 138554572243056) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309182611) (lf 1130494775867523092) (lf 16309182611) (lf 16309182611)) (node (lf 7584194609) (lf 9002749776382260445198) (lf 7584194609) (lf 7584194609))) (node (node (lf 1302683) (lf 810737553727979550) (lf 1302683) (lf 1302683)) (node (lf 2056371) (lf 6715425585324827770924) (lf 2056371) (lf 2056371)) (node (lf 8389402717) (lf 1130512369261789222) (lf 8389402717) (lf 8389402717)) (node (lf 2023657) (lf 6493992586751244533782) (lf 2023657) (lf 2023657))) (node (node (lf 11879637157) (lf 918844280247222307) (lf 11879637157) (lf 11879637157)) (node (lf 97926090784102505085681668) (lf 7822338321638029361206) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852630117) (lf 1062958374113345606) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 9003056033251550101540) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208417415) (lf 3539285) (lf 11208417415) (lf 11208417415)) (node (lf 8781442908838841073806) (lf 12080234548) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898132676) (lf 792718755963994124) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091621) (lf 8707800026287440527368) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46731190509587) (lf 11544059948) (lf 46731190509587) (lf 46731190509587)) (node (lf 65424767508503) (lf 7822239228152575868956) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443416725) (lf 1130534358286712852) (lf 16443416725) (lf 16443416725)) (node (lf 1085498367919587504) (lf 7231799298206673846292) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12819095703) (lf 810742495423397932) (lf 12819095703) (lf 12819095703)) (node (lf 12953559221) (lf 1080958476085739564) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 891809493645049904) (lf 6510338135) (lf 6510338135)) (node (lf 1139548160517701820) (lf 7674674279463350894614) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12416589961) (lf 131954482479182) (lf 12416589961) (lf 12416589961)) (node (lf 98531217821735768159698950) (lf 8855401031261475225664) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 1130538760359821392) (lf 1892455) (lf 1892455)) (node (lf 3260711) (lf 8560172052492199690288) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 90117) (lf 3522861) (lf 8707800048277673082928) (lf 90117)) (node (lf 1044936280432230564) (lf 1135023662652096579) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1035937878814244998) (lf 918844280381472840) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986864231) (lf 1099005862830047336) (lf 7986864231) (lf 7986864231))) (node (node (lf 1188989884648439812) (lf 3539287) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 35737416622125) (lf 138550545711156) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898083468) (lf 1130511268005314572) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057627309) (lf 8781695088973470040072) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 99516339626131) (lf 12080930868) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855654) (lf 7822338307344378200092) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 47834326425623) (lf 747682760361295894) (lf 47834326425623) (lf 47834326425623)) (node (lf 1990771) (lf 9002686729286012026900) (lf 1990771) (lf 1990771))) (node (node (lf 15100797085) (lf 918841537910636588) (lf 15100797085) (lf 15100797085)) (node (lf 12685058205) (lf 7527082325669036064814) (lf 12685058205) (lf 12685058205)) (node (lf 778327) (lf 1130531061630828592) (lf 778327) (lf 778327)) (node (lf 1024113) (lf 8560172038198548529174) (lf 1024113) (lf 1024113)))) (node (node (node (lf 1335443) (lf 3522871) (lf 8707908139066776682552) (lf 1335443)) (node (lf 26941055082509) (lf 10469621788) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512069) (lf 9298240000213807661152) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266164902) (lf 6124985639985762959368) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887797112474035109892) (lf 3178857) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16174686381) (lf 112163608428616) (lf 16174686381) (lf 16174686381)) (node (lf 53331750412361) (lf 698140415144149006) (lf 53331750412361) (lf 53331750412361)) (node (lf 61030076637231) (lf 7674584201973245181964) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 5838921751) (lf 15033720928) (lf 5838921751) (lf 5838921751)) (node (lf 4362543157) (lf 7527082316872943042590) (lf 4362543157) (lf 4362543157)) (node (lf 1843415) (lf 1071941933532561430) (lf 1843415) (lf 1843415)) (node (lf 13724936101521842143284) (lf 9002803822876323872788) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10773132750418740527108) (lf 819754099167117364) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953575599) (lf 9298059828740921819182) (lf 12953575599) (lf 12953575599)) (node (lf 942181) (lf 1130531062167699512) (lf 942181) (lf 942181)) (node (lf 3449251) (lf 7674593222366639472676) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 8781713136357328388164) (lf 11074084997)) (node (lf 6936768500368374268044) (lf 131951999451166) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027399305) (lf 792718755695558664) (lf 14027399305) (lf 14027399305)) (node (lf 16175145161) (lf 7674584199774221926408) (lf 16175145161) (lf 16175145161))) (node (node (lf 43433863536651) (lf 3178869) (lf 43433863536651) (lf 43433863536651)) (node (lf 64324987412517) (lf 16107044942) (lf 64324987412517) (lf 64324987412517)) (node (lf 131956429430988) (lf 1130531059349127182) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856946225) (lf 6124994650483552600078) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3825393685) (lf 864776894858919964) (lf 3825393685) (lf 3825393685)) (node (lf 1564861) (lf 7896125284738862252062) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 1062939682415673380) (lf 2056415) (lf 2056415)) (node (lf 65428660084791) (lf 9076689878363098628116) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10847144912193109418018) (lf 1135007172595253302) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 614467) (lf 7822338320538517733428) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 1130533261996294212) (lf 1990891) (lf 1990891)) (node (lf 3162383) (lf 8707755005684329529380) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764852231) (lf 3539277) (lf 9076843033735778336848) (lf 4764852231)) (node (lf 61026049777679) (lf 112161863598126) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947084) (lf 1130537656016338952) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722466349) (lf 8707745983091911983112) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1543675923) (lf 3383707) (lf 1543675923) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 9297933718055750565916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135043605) (lf 882790749048438804) (lf 64327135043605) (lf 64327135043605)) (node (lf 7583965233) (lf 7305793436785970806798) (lf 7583965233) (lf 7583965233))) (node (node (lf 10478164998020038606868) (lf 107212987547678) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548349) (lf 9297969755648862617644) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 1062940781927301158) (lf 8389369933) (lf 8389369933)) (node (lf 1908921) (lf 8560027923010472411158) (lf 1908921) (lf 1908921))) (node (node (lf 11879637129) (lf 1080973872671359048) (lf 11879637129) (lf 11879637129)) (node (lf 8412670172896167502018) (lf 9298113876334496874550) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 1130537660177088582) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 8707745999584586399782) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178801) (lf 9076861030542101807152) (lf 77978150488493595035746308)) (node (lf 1044936280432214152) (lf 1135024766928781398) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 44535120453701) (lf 9298122893429356281928) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798631) (lf 1071986464089030764) (lf 7986798631) (lf 7986798631))) (node (node (lf 1138699) (lf 3473755) (lf 1138699) (lf 1138699)) (node (lf 1369129474381430828) (lf 117659958689846) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 44535523106831) (lf 1130517865075179532) (lf 44535523106831) (lf 44535523106831)) (node (lf 9298240007368016167116) (lf 6051171644292049518604) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 810733704834072708) (lf 13087801408) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802505322663) (lf 1134992876326469660) (lf 135802505322663) (lf 135802505322663)) (node (lf 12618104419007622332438) (lf 828747553654112278) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16443662547) (lf 7305649324896429572116) (lf 16443662547) (lf 16443662547))) (node (node (lf 15033680028) (lf 1080971124496269356) (lf 15033680028) (lf 15033680028)) (node (lf 16980091037) (lf 7379517380278345973806) (lf 16980091037) (lf 16980091037)) (node (lf 778271) (lf 1130534360165761072) (lf 778271) (lf 778271)) (node (lf 925761) (lf 8560181045397803286550) (lf 925761) (lf 925761)))) (node (node (node (lf 872488965) (lf 3359035) (lf 8707755023276515573828) (lf 872488965)) (node (lf 59926403915789) (lf 131951865233436) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035271) (lf 138005084799003) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621353597059760200) (lf 7674512142180183867400) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 95118293049477) (lf 3309929) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 123158724870216) (lf 1466419) (lf 1466419)) (node (lf 62127843418185) (lf 747682759824424974) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192090799) (lf 9076689873965052117004) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 100615985488019) (lf 16107044931) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416639157) (lf 7084369466302363254814) (lf 12416639157) (lf 12416639157)) (node (lf 1843401) (lf 1130538756467507222) (lf 1843401) (lf 1843401)) (node (lf 139104664576213) (lf 8560117993903508357140) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 88255274414894044026257412) (lf 954862087988478004) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819226783) (lf 7084369478396991160372) (lf 12819226783) (lf 12819226783)) (node (lf 942187) (lf 1130534360702631992) (lf 942187) (lf 942187)) (node (lf 3178761) (lf 7305703376888051138596) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 8707800060372300988486) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 105564659515436) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302214667) (lf 882790748243132424) (lf 5302214667) (lf 5302214667)) (node (lf 7315742795) (lf 7305703361494888349704) (lf 7315742795) (lf 7315742795))) (node (node (lf 9961593105863866925062) (lf 3342709) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 64324987297813) (lf 131955623329876) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 1107970730014720014) (lf 5839167571) (lf 5839167571)) (node (lf 7584211025) (lf 6493992582353198022670) (lf 7584211025) (lf 7584211025))) (node (node (lf 153935386165268) (lf 963856087936163868) (lf 153935386165268) (lf 153935386165268)) (node (lf 2056381) (lf 8855392005370522796062) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 792724804284579878) (lf 1728667) (lf 1728667)) (node (lf 16577880247) (lf 9002947938064399990804) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282355879) (lf 954868685058244672) (lf 12282355879) (lf 12282355879)) (node (lf 1663171) (lf 9298113875234985246772) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 1130537660042870852) (lf 1990819) (lf 1990819)) (node (lf 3375385) (lf 8560226089090658467876) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9597689991) (lf 3211601) (lf 9076897076931306881104) (lf 9597689991)) (node (lf 97318524510375) (lf 123156980039726) (lf 97318524510375) (lf 97318524510375)) (node (lf 121510062301381) (lf 698139315498287116) (lf 121510062301381) (lf 121510062301381)) (node (lf 110016382146554406048989228) (lf 7674737322161552801800) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10134659219) (lf 3244417) (lf 10134659219) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 7084360458003596869660) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308438262509764628) (lf 936833944576983060) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 132507192074449) (lf 9076689875064563744782) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14832345237) (lf 1080971123556745246) (lf 14832345237) (lf 14832345237)) (node (lf 8389140541) (lf 9298023798844391161900) (lf 8389140541) (lf 8389140541)) (node (lf 16980386013) (lf 1130537658029604902) (lf 16980386013) (lf 16980386013)) (node (lf 2056427) (lf 7674593214670058078230) (lf 2056427) (lf 2056427))) (node (node (lf 15637733513) (lf 112163272900684) (lf 15637733513) (lf 15637733513)) (node (lf 8412670172895966150788) (lf 7822338327135587500096) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 1130531063778312272) (lf 15638241445) (lf 15638241445)) (node (lf 3227941) (lf 8707800042780114944038) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 9076680890955053170744) (lf 1335429)) (node (lf 15772000427) (lf 1135039055815114819) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453641) (lf 8855392030659290234956) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 1108015258624950299) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476770955) (lf 3375457) (lf 11476770955) (lf 11476770955)) (node (lf 1369155863667154988) (lf 109964048269376) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 61029271330887) (lf 1130533258238197772) (lf 61029271330887) (lf 61029271330887)) (node (lf 9298226494919463764140) (lf 7674512144379207122956) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7822230220957683957892) (lf 13690830915) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651925142) (lf 9298239962830412316700) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967038151) (lf 891797948437413910) (lf 14967038151) (lf 14967038151)) (node (lf 9224480056519836713138) (lf 7674593213570546450452) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15033958556) (lf 900827139535339566) (lf 15033958556) (lf 15033958556)) (node (lf 532543) (lf 9297978763947629002798) (lf 532543) (lf 532543)) (node (lf 123160269340830) (lf 1130538758212337712) (lf 123160269340830) (lf 123160269340830)) (node (lf 1729450434148171840) (lf 9002947939163911618582) (lf 1729450434148171840) (lf 1729450434148171840)))) (node (node (node (lf 1409392645) (lf 3522875) (lf 8707800059272789360708) (lf 1409392645)) (node (lf 130303739125901) (lf 100066161770526) (lf 130303739125901) (lf 130303739125901)) (node (lf 128106595147913) (lf 1130481580922486792) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145191) (lf 9076464691784659927048) (lf 16175145191) (lf 16175145191))) (node (node (lf 918820095354028164) (lf 3244397) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12148170899) (lf 116561923440716) (lf 12148170899) (lf 12148170899)) (node (lf 12396716473473078771788) (lf 1130504671069667342) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1080995317913796782) (lf 9002947933666353479692) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118209782210711) (lf 16913031292) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526453) (lf 9297978755151535980574) (lf 12953526453) (lf 12953526453)) (node (lf 778323) (lf 1130504672546062372) (lf 778323) (lf 778323)) (node (lf 16980549813) (lf 8560172037099036901396) (lf 16980549813) (lf 16980549813))) (node (node (lf 12148056197) (lf 1135006073083625524) (lf 12148056197) (lf 12148056197)) (node (lf 11806208975238779568176) (lf 9297978767246163886132) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925349) (lf 1130538758749208632) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 7305739405685070168100) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7231862348606289805445) (lf 3293511) (lf 8707908146763358076998) (lf 7231862348606289805445)) (node (lf 26941189349391) (lf 117659287601196) (lf 26941189349391) (lf 26941189349391)) (node (lf 1679437) (lf 936833943771676680) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 7305739390291907379208) (lf 15906726059) (lf 15906726059))) (node (node (lf 96217938911367) (lf 3342711) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025331) (lf 138552827412566) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309199059) (lf 738675560972320788) (lf 16309199059) (lf 16309199059)) (node (lf 62129722695761) (lf 7674584203072756809742) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 253979) (lf 1135014318951071772) (lf 253979) (lf 253979)) (node (lf 2056383) (lf 7084333445201925619756) (lf 2056383) (lf 2056383)) (node (lf 1810525) (lf 882796796832153638) (lf 1810525) (lf 1810525)) (node (lf 1112522164304265398) (lf 9076861015148939018260) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 15503515783) (lf 1080971125838446656) (lf 15503515783) (lf 15503515783)) (node (lf 55531042086981) (lf 7822284278442500816950) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852597349) (lf 1130517868967493702) (lf 7852597349) (lf 7852597349)) (node (lf 3440925) (lf 9076734923155465437220) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134610055) (lf 3424597) (lf 9076897092324469669996) (lf 10134610055)) (node (lf 131403384938639) (lf 105565196386356) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960629957) (lf 738675560435449868) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873101) (lf 9002902895471056437256) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14161207443) (lf 10940039198) (lf 14161207443) (lf 14161207443)) (node (lf 34638441930791) (lf 7896017197248293535772) (lf 34638441930791) (lf 34638441930791)) (node (lf 16443482325) (lf 1062934734143586324) (lf 16443482325) (lf 16443482325)) (node (lf 132507057660081) (lf 6124994653782087483412) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10551960982613777399830) (lf 783720904101576748) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094009373) (lf 8265060173910305767468) (lf 4094009373) (lf 4094009373)) (node (lf 16980353229) (lf 1130504673351368752) (lf 16980353229) (lf 16980353229)) (node (lf 1139548161054703836) (lf 8560081966206000955414) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12416491657) (lf 1135019269370642508) (lf 12416491657) (lf 12416491657)) (node (lf 98531217821735768226848834) (lf 1080969471202017344) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443547845) (lf 1130534362313244752) (lf 16443547845) (lf 16443547845)) (node (lf 3162407) (lf 7674674293757002055728) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 8560226100085774745656) (lf 1335431)) (node (lf 1417261) (lf 98966515908636) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 1080980466318344270) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 1108016360619688046) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957888523) (lf 3162467) (lf 24740957888523) (lf 24740957888523)) (node (lf 12953460911) (lf 117660629778496) (lf 12953460911) (lf 12953460911)) (node (lf 1712209) (lf 1130537656284774412) (lf 1712209) (lf 1712209)) (node (lf 7584211023) (lf 9076464693983683182604) (lf 7584211023) (lf 7584211023))) (node (node (lf 3691175955) (lf 14228414548) (lf 3691175955) (lf 3691175955)) (node (lf 1515577) (lf 7379481342685233922078) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 1044920335768289302) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329169461) (lf 7231916391796985692180) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1368227) (lf 107214061289518) (lf 1368227) (lf 1368227)) (node (lf 4228243487) (lf 7822284274044454305838) (lf 4228243487) (lf 4228243487)) (node (lf 1843421) (lf 1130512370469748792) (lf 1843421) (lf 1843421)) (node (lf 3219847) (lf 6494001601647080685604) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 8707908145663846449220) (lf 4630683653)) (node (lf 130304007577741) (lf 10603839518) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638012101) (lf 1130485978969063432) (lf 15638012101) (lf 15638012101)) (node (lf 16175145189) (lf 7674521149379438624776) (lf 16175145189) (lf 16175145189))) (node (node (lf 918828892453707908) (lf 3244399) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16308920467) (lf 138552156323916) (lf 16308920467) (lf 16308920467)) (node (lf 132506252353741) (lf 1130512367651176462) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974385) (lf 6051198666989325418510) (lf 1974385) (lf 1974385))) (node (node (lf 963870385950048390) (lf 878297595318222876) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 499755) (lf 7822284265248361283614) (lf 499755) (lf 499755)) (node (lf 1810643) (lf 936838887815544859) (lf 1810643) (lf 1810643)) (node (lf 139104664330421) (lf 8560181044298291658772) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8412526040113556504708) (lf 900827140072210486) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953526449) (lf 8855301945472603127860) (lf 12953526449) (lf 12953526449)) (node (lf 1925351) (lf 1130517868833275972) (lf 1925351) (lf 1925351)) (node (lf 3195149) (lf 7674728330355460833316) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617319431) (lf 3375437) (lf 9076897071433748742214) (lf 2617319431)) (node (lf 25841409253391) (lf 98967723868206) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388872717) (lf 1062934733338279944) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792478797) (lf 9076626821371245559816) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 95668115988618) (lf 3391869) (lf 95668115988618) (lf 95668115988618)) (node (lf 134702591025301) (lf 7084261378811794538524) (lf 134702591025301) (lf 134702591025301)) (node (lf 8929188018558074372242) (lf 792718756500865044) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129722499121) (lf 9076536752677232869390) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1269907) (lf 819744752982736926) (lf 1269907) (lf 1269907)) (node (lf 1400987) (lf 7527082324569524437036) (lf 1400987) (lf 1400987)) (node (lf 6510321693) (lf 936839992360697894) (lf 6510321693) (lf 6510321693)) (node (lf 2023609) (lf 6789140491931134230550) (lf 2023609) (lf 2023609))) (node (node (lf 12416508069) (lf 918844288233209928) (lf 12416508069) (lf 12416508069)) (node (lf 97926681079912863791333380) (lf 7896125297933001785398) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 1130533262130511942) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 9076843009546522525732) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355901063) (lf 3359063) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959783715651726) (lf 116560312827956) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8117504253868195217548) (lf 1130500272888872972) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057823949) (lf 8781587002582412951560) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3557007381) (lf 11543273516) (lf 3557007381) (lf 3557007381)) (node (lf 30239992635415) (lf 7896026204447548293148) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330671253) (lf 1098963531162615828) (lf 121510330671253) (lf 121510330671253)) (node (lf 8892402629997261095088) (lf 7305586274501646270484) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14966579351) (lf 900814494413422636) (lf 14966579351) (lf 14966579351)) (node (lf 12953559213) (lf 1135001672419491884) (lf 12953559213) (lf 12953559213)) (node (lf 6510338127) (lf 1130512369932877872) (lf 6510338127) (lf 6510338127)) (node (lf 9335178535360133824700) (lf 8560117995003019984918) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15637881009) (lf 138551552344142) (lf 15637881009) (lf 15637881009)) (node (lf 127008023060679) (lf 9298122889031309770816) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 1062977065811017832) (lf 7449944167) (lf 7449944167)) (node (lf 3309863) (lf 8781532981377116962864) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 286725) (lf 3359023) (lf 8781587024572645507120) (lf 286725)) (node (lf 1044931881714614408) (lf 1080981565829988419) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8486466154191170060422) (lf 8855355999663247949896) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 1130537662458789992) (lf 7449927751) (lf 7449927751))) (node (node (lf 13490004103) (lf 3359067) (lf 13490004103) (lf 13490004103)) (node (lf 62125695688749) (lf 105565330604086) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535523139655) (lf 891797947766325260) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104127590605) (lf 9003056017858387312648) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 99516339626117) (lf 13087703092) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855638) (lf 8855355975473992138780) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 1130494776001740822) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913395) (lf 6125057704176870785044) (lf 7986913395) (lf 7986913395))) (node (node (lf 15101075615) (lf 94568939372588) (lf 15101075615) (lf 15101075615)) (node (lf 16980091061) (lf 8855247898978539700270) (lf 16980091061) (lf 16980091061)) (node (lf 6376054815) (lf 1062946279485440048) (lf 6376054815) (lf 6376054815)) (node (lf 1024097) (lf 8707745990788493377558) (lf 1024097) (lf 1024097)))) (node (node (node (lf 1597587) (lf 3178809) (lf 9076861034940148318264) (lf 1597587)) (node (lf 59926672416805) (lf 116558702215196) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595147973) (lf 137997836312584) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 6789068426640514777096) (lf 1908841) (lf 1908841))) (node (node (lf 9887797121270128132100) (lf 3211625) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 132504104607917) (lf 13422411848) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843434569) (lf 1130485979371716622) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449927727) (lf 8560027917512914272268) (lf 7449927727) (lf 7449927727))) (node (node (lf 30238650327059) (lf 15033172035) (lf 30238650327059) (lf 30238650327059)) (node (lf 1405158271937331252) (lf 810734799580200990) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1761481) (lf 1130534358420930582) (lf 1761481) (lf 1761481)) (node (lf 16980549875) (lf 7231952420594004721684) (lf 16980549875) (lf 16980549875))) (node (node (lf 10773348927599370608674) (lf 864790095440904244) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953575583) (lf 7822338317239982850094) (lf 12953575583) (lf 12953575583)) (node (lf 827427) (lf 1062950677531951160) (lf 827427) (lf 827427)) (node (lf 3482023) (lf 8560036937906308562980) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 9003074065242245660740) (lf 13221568645)) (node (lf 8707709976289488486564) (lf 138549069316126) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638012041) (lf 1130500272620437512) (lf 15638012041) (lf 15638012041)) (node (lf 1908937) (lf 7305658325498614562824) (lf 1908937) (lf 1908937))) (node (node (lf 43433863667727) (lf 3195253) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339638464533) (lf 16912449614) (lf 31339638464533) (lf 31339638464533)) (node (lf 131956429430984) (lf 1062934733740933134) (lf 131956429430984) (lf 131956429430984)) (node (lf 7584211049) (lf 6789077437138304417806) (lf 7584211049) (lf 7584211049))) (node (node (lf 3825393673) (lf 918820090991370268) (lf 3825393673) (lf 3825393673)) (node (lf 1548467) (lf 9298077834343338311710) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 1071946881670430756) (lf 1826971) (lf 1826971)) (node (lf 7986667575) (lf 8560226080294565445652) (lf 7986667575) (lf 7986667575))) (node (node (lf 10847144907794593103878) (lf 1135014320695902262) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 680003) (lf 8855355988668131672116) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 1071964473856475204) (lf 1925315) (lf 1925315)) (node (lf 3211535) (lf 8781541981979301953572) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2617434119) (lf 3408207) (lf 8781713142954398154832) (lf 2617434119)) (node (lf 91277957943850287122169894) (lf 11677581358) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724082885) (lf 1107970729612066824) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792233005) (lf 8781532959386884407304) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3422724115) (lf 3408255) (lf 3422724115) (lf 3422724115)) (node (lf 9002857885867424759972) (lf 7084333436405832597532) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262509879364) (lf 1130511268542185492) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507192107241) (lf 7674728318260832927758) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10478164998020038606860) (lf 954849988058832926) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575925) (lf 7527136367765052981292) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 1130533259983028262) (lf 6241755165) (lf 6241755165)) (node (lf 135256306679992) (lf 9076536757075279380502) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 15637815463) (lf 1080973874818842696) (lf 15637815463) (lf 15637815463)) (node (lf 7822338331541218279556) (lf 8855401025763917086774) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 1107994370387132486) (lf 15906709733) (lf 15906709733)) (node (lf 3522847) (lf 7674737338654227218470) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 7305793459875714990136) (lf 1106053)) (node (lf 1400875) (lf 1080987066810892384) (lf 1400875) (lf 1400875)) (node (lf 57729259987013) (lf 9298239987019668127816) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 1130534364192292972) (lf 6912794663) (lf 6912794663))) (node (node (lf 1006739467) (lf 3490139) (lf 1006739467) (lf 1006739467)) (node (lf 11216124835161333678124) (lf 123157516910646) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 61028331806735) (lf 1044920335097200652) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298240007368016167084) (lf 5534689831825006821388) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 954848892909928580) (lf 13423108168) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135801968320663) (lf 7896161312436369653788) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104422856248573974) (lf 1130504671606538262) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16443662515) (lf 7674584206371291693076) (lf 16443662515) (lf 16443662515))) (node (node (lf 123158188507292) (lf 1135001672419401772) (lf 123158188507292) (lf 123158188507292)) (node (lf 4362592311) (lf 7527091332868290822190) (lf 4362592311) (lf 4362592311)) (node (lf 15101321431) (lf 1098975076504469552) (lf 15101321431) (lf 15101321431)) (node (lf 794689) (lf 9076689879462610255894) (lf 794689) (lf 794689)))) (node (node (node (lf 1409359877) (lf 3391803) (lf 9002902928456405270596) (lf 1409359877)) (node (lf 90673421238059478307651596) (lf 138548935098396) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912455614601) (lf 698134917183275016) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621357445551800392) (lf 8559955857719852957704) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 112710479093893) (lf 3342697) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691421747) (lf 131954818023496) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192781) (lf 1130494775464869902) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058031) (lf 8560226075896518934540) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118208171532435) (lf 16107724912) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953526455) (lf 7527091324072197799966) (lf 12953526455) (lf 12953526455)) (node (lf 123159665344712) (lf 747687708499165220) (lf 123159665344712) (lf 123159665344712)) (node (lf 134706483601589) (lf 8707691946493453205524) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12148121765) (lf 963869287243235380) (lf 12148121765) (lf 12148121765)) (node (lf 864796144030826654) (lf 7527091336166825705524) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 942115) (lf 1098979474550980664) (lf 942115) (lf 942115)) (node (lf 3211529) (lf 7674638258362913259556) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074183301) (lf 3162439) (lf 8781587036667273412678) (lf 11074183301)) (node (lf 8707709976289488437388) (lf 109962706092076) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 99740291179273090748661770) (lf 1130511267736879112) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13355938164705535279146) (lf 7674638242969750470664) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 9961593105864873598986) (lf 3162487) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 93089501971846011145191444) (lf 138552693194836) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5704933395) (lf 1130538755930636302) (lf 5704933395) (lf 5704933395)) (node (lf 7584210993) (lf 6789140487533087719438) (lf 7584210993) (lf 7584210993))) (node (node (lf 153935386148872) (lf 1080949679992627228) (lf 153935386148872) (lf 153935386148872)) (node (lf 1564851) (lf 8855401012569777553438) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 1130500274633703462) (lf 2056395) (lf 2056395)) (node (lf 16577781975) (lf 9076734914359372414996) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745419399) (lf 954868679756505152) (lf 11745419399) (lf 11745419399)) (node (lf 1728707) (lf 9298239976024551850036) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 1107993270875504708) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424537) (lf 8707800041680603316260) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134560903) (lf 3244369) (lf 8781713156148537688168) (lf 10134560903)) (node (lf 97318524477583) (lf 131953073193006) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323589) (lf 1130484879725854732) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016824881924623630434348) (lf 8560181037701221892104) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 12013707411) (lf 10940022812) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 7379508363183486566428) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916741) (lf 1130517865612050452) (lf 14295916741) (lf 14295916741)) (node (lf 132507192074417) (lf 8707800029585975410702) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 121506572181645) (lf 1134996726899245086) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074925) (lf 900814488709169196) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 1107976778201088038) (lf 15101304989) (lf 15101304989)) (node (lf 2072701) (lf 7231916392896497319958) (lf 2072701) (lf 2072701))) (node (node (lf 12416589989) (lf 954875276826345539) (lf 12416589989) (lf 12416589989)) (node (lf 1630279) (lf 8855355995265201438784) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 1062963871671484496) (lf 16443613413) (lf 16443613413)) (node (lf 3260709) (lf 9076734924254977064998) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 7674737348549831868472) (lf 1597573)) (node (lf 11745452171) (lf 1135039060579942512) (lf 11745452171) (lf 11745452171)) (node (lf 57729259986953) (lf 9298113888429124780108) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 1108015261108060268) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624254603) (lf 3408225) (lf 13624254603) (lf 13624254603)) (node (lf 11879702701) (lf 112163071557696) (lf 11879702701) (lf 11879702701)) (node (lf 52232104501263) (lf 1071941932861472780) (lf 52232104501263) (lf 52232104501263)) (node (lf 9298240007367613317292) (lf 8559955859918876213260) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954862087519248516) (lf 13691805772) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9076626847213796245654) (lf 7084324430306089467934) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577650887) (lf 1130512368188047382) (lf 16577650887) (lf 16577650887)) (node (lf 2007157) (lf 8560036929110215540756) (lf 2007157) (lf 2007157))) (node (node (lf 303139) (lf 918829992434565166) (lf 303139) (lf 303139)) (node (lf 4228309039) (lf 7379562416274619760686) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 882806692436803640) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 9076734915458884042774) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 8781587035567761784900) (lf 2483134469)) (node (lf 97318390243469) (lf 105563719991326) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399365) (lf 698139315229851656) (lf 14027399365) (lf 14027399365)) (node (lf 1908967) (lf 6124994647185017716744) (lf 1908967) (lf 1908967))) (node (node (lf 918828891447050372) (lf 3309933) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308936883) (lf 117661435084876) (lf 16308936883) (lf 16308936883)) (node (lf 12396716473473078771784) (lf 882790748645785614) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 131957436268718) (lf 8707908114877520871436) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 819742003734659206) (lf 711654507528044572) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953526453) (lf 7379562407478526738462) (lf 12953526453) (lf 12953526453)) (node (lf 680011) (lf 882795697320525860) (lf 680011) (lf 680011)) (node (lf 16443547861) (lf 8707745989688981749780) (lf 16443547861) (lf 16443547861))) (node (node (lf 15369412773) (lf 1135006070465912884) (lf 15369412773) (lf 15369412773)) (node (lf 12953575609) (lf 7527136372163099492404) (lf 12953575609) (lf 12953575609)) (node (lf 1990885) (lf 891820488761327684) (lf 1990885) (lf 1990885)) (node (lf 3440907) (lf 7674674287159932289060) (lf 3440907) (lf 3440907)))) (node (node (node (lf 1105927) (lf 3342663) (lf 9003056051943247773766) (lf 1105927)) (node (lf 26941189316623) (lf 123156845821996) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388921925) (lf 1130517864806744072) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943819) (lf 7674674271766769500168) (lf 16040943819) (lf 16040943819))) (node (node (lf 783713206178758790) (lf 3449251) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 99517816152213) (lf 131956428636256) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309215443) (lf 1130493676355878932) (lf 16309215443) (lf 16309215443)) (node (lf 62129722695729) (lf 8560027918612425900046) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 221203) (lf 774708756708950046) (lf 221203) (lf 221203)) (node (lf 1466539) (lf 7527055302971760164908) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 1130511269750145062) (lf 6510321749) (lf 6510321749)) (node (lf 16577896681) (lf 9003083046053221351444) (lf 16577896681) (lf 16577896681))) (node (node (lf 127005875364007) (lf 1135012670153392192) (lf 127005875364007) (lf 127005875364007)) (node (lf 46734412128261) (lf 8855301946572114755638) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047258181) (lf 1044943975603830854) (lf 7047258181) (lf 7047258181)) (node (lf 3473693) (lf 8707908128071660404772) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208351879) (lf 3473749) (lf 11208351879) (lf 11208351879)) (node (lf 7010555477762724118670) (lf 109963242962996) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121509793800333) (lf 747682759690207244) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057873069) (lf 9076689871766028861448) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1220629) (lf 10603749406) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 9297969746852769595420) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443416773) (lf 1130533258775068692) (lf 16443416773) (lf 16443416773)) (node (lf 132506789224625) (lf 6493929535256949604372) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10551960982613777399822) (lf 878297596391964716) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107757) (lf 8855355984270085161004) (lf 8389107757) (lf 8389107757)) (node (lf 14832738461) (lf 882802294390292528) (lf 14832738461) (lf 14832738461)) (node (lf 1139548161054703804) (lf 7231952421693516349462) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 15637880997) (lf 117653516173379) (lf 15637880997) (lf 15637880997)) (node (lf 98531217785703672605851654) (lf 1135012667535769664) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547813) (lf 1098992668690514000) (lf 16443547813) (lf 16443547813)) (node (lf 3211559) (lf 7305793455477668479024) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 8707800052675719594040) (lf 1597575)) (node (lf 26941055131685) (lf 105563585773596) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874249) (lf 1135039055815114830) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781959) (lf 1130538762373087342) (lf 16577781959) (lf 16577781959))) (node (node (lf 42333143932939) (lf 3195235) (lf 42333143932939) (lf 42333143932939)) (node (lf 16174686383) (lf 123158187999296) (lf 16174686383) (lf 16174686383)) (node (lf 44535523156041) (lf 1107970729880502284) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584210991) (lf 6125057699778824273932) (lf 7584210991) (lf 7584210991))) (node (node (lf 2080563207) (lf 14227767363) (lf 2080563207) (lf 2080563207)) (node (lf 35737953558581) (lf 7527055295275178770462) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 1130531059885998102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724936101522781798484) (lf 7305703368091958116372) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1400995) (lf 1080971124630487086) (lf 1400995) (lf 1400995)) (node (lf 516143) (lf 8855301942174068244526) (lf 516143) (lf 516143)) (node (lf 1843409) (lf 936849887965347896) (lf 1843409) (lf 1843409)) (node (lf 3293443) (lf 6789149506826970382372) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 8781695121958818873412) (lf 4630814725)) (node (lf 103915460010125) (lf 116558836432926) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490495625) (lf 738675560167014408) (lf 13490495625) (lf 13490495625)) (node (lf 1908965) (lf 8559964864919107715080) (lf 1908965) (lf 1908965))) (node (node (lf 1171471) (lf 3285391) (lf 1171471) (lf 1171471)) (node (lf 8929043885775664726162) (lf 14227767374) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132506252353737) (lf 936833944174329870) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946281) (lf 7674512145478718750734) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 963870386419851398) (lf 810737553593761820) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 516147) (lf 8855301933377975222302) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 1130517866685792292) (lf 1810635) (lf 1810635)) (node (lf 9298262528114529304756) (lf 8707754996888236507156) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1368103) (lf 963870386754863158) (lf 1368103) (lf 1368103)) (node (lf 869299194305118384) (lf 7527172400960118521908) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990887) (lf 1044942876092203076) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 8560172045895129923620) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764803079) (lf 3391821) (lf 8707908152260916215888) (lf 4764803079)) (node (lf 61026049810471) (lf 100067235512366) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162573) (lf 1130533257969762312) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792478765) (lf 7305793433487435923464) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 95668115988614) (lf 3416479) (lf 95668115988614) (lf 95668115988614)) (node (lf 103915996881045) (lf 9297870667660967264284) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 1130500273425743892) (lf 1744981) (lf 1744981)) (node (lf 7584161873) (lf 6789149494732342476814) (lf 7584161873) (lf 7584161873))) (node (node (lf 1269899) (lf 864780749256523806) (lf 1269899) (lf 1269899)) (node (lf 2056363) (lf 7822230229749414133804) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 1130517866820010022) (lf 6241820749) (lf 6241820749)) (node (lf 2007273) (lf 7231862349700968775702) (lf 2007273) (lf 2007273))) (node (node (lf 11208532105) (lf 109962102161480) (lf 11208532105) (lf 11208532105)) (node (lf 97926681115941660810297348) (lf 9298077847537477845046) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 1071965573368102982) (lf 7315693605) (lf 7315693605)) (node (lf 3408159) (lf 9076861023945032040484) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13356032135) (lf 3408215) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959783715618958) (lf 117659824472116) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707800064226900869260) (lf 828747552983023628) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057823917) (lf 9002947931467330224136) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5704491029) (lf 13087637548) (lf 5704491029) (lf 5704491029)) (node (lf 65424633258023) (lf 7822284264148849655836) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470204565) (lf 1130537656821645332) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367919390896) (lf 7674521155976508391444) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 122606218043535) (lf 900827139401121836) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953559197) (lf 9298239971626505338924) (lf 12953559197) (lf 12953559197)) (node (lf 794719) (lf 936845489918836784) (lf 794719) (lf 794719)) (node (lf 974959) (lf 8707691947592964833302) (lf 974959) (lf 974959))) (node (node (lf 15637815433) (lf 963886874261880899) (lf 15637815433) (lf 15637815433)) (node (lf 127008023044231) (lf 8855446067257749012544) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986815079) (lf 1130533264412213352) (lf 7986815079) (lf 7986815079)) (node (lf 3326247) (lf 7674737344151785357360) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 90119) (lf 3457327) (lf 9076734929752535203888) (lf 90119)) (node (lf 1044936279761125512) (lf 1135024764781297750) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1035945575395639430) (lf 1135017065582280776) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927719) (lf 1108013062084804712) (lf 7449927719) (lf 7449927719))) (node (node (lf 13490004101) (lf 3391835) (lf 13490004101) (lf 13490004101)) (node (lf 62126769446959) (lf 109963377180726) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232238784583) (lf 1130512367516958732) (lf 52232238784583) (lf 52232238784583)) (node (lf 139104127590573) (lf 9076842994153359736840) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117110136348821) (lf 12886237248) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107859607) (lf 9298077833243826683932) (lf 101717107859607) (lf 101717107859607)) (node (lf 12617996332616565440534) (lf 792718756635082774) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13651122103080490516530) (lf 6493992585651732906004) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 15101075613) (lf 107213927071788) (lf 15101075613) (lf 15101075613)) (node (lf 12684992669) (lf 9297969756748374245422) (lf 12684992669) (lf 12684992669)) (node (lf 778319) (lf 1130533260654116912) (lf 778319) (lf 778319)) (node (lf 1024065) (lf 9076680872263355498518) (lf 1024065) (lf 1024065)))) (node (node (node (lf 7158066364012550996100) (lf 3211577) (lf 7674737355146901635140) (lf 7158066364012550996100)) (node (lf 59926672416781) (lf 117658213859356) (lf 59926672416781) (lf 59926672416781)) (node (lf 110514274869385) (lf 137998641618964) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621357445551800420) (lf 7231790284410349322248) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 9887797121271134789636) (lf 3228009) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 16174817457) (lf 116561655005256) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192783) (lf 738668406630473742) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449731119) (lf 7305793435686459179020) (lf 7449731119) (lf 7449731119))) (node (node (lf 47832446984211) (lf 15033983072) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288719541) (lf 8855247890182446678046) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843413) (lf 1130537656955863062) (lf 1843413) (lf 1843413)) (node (lf 16443662549) (lf 7305739396888977145876) (lf 16443662549) (lf 16443662549))) (node (node (lf 10773348923200854310916) (lf 900818892459933748) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12819292335) (lf 8855355985369596788782) (lf 12819292335) (lf 12819292335)) (node (lf 942183) (lf 1130533261190987832) (lf 942183) (lf 942183)) (node (lf 3514795) (lf 6789194542823244169252) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 3260741) (lf 9076861041537218084932) (lf 10000375941)) (node (lf 8707655931444491223180) (lf 95669054717996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8560226109437932765320) (lf 828747552714588168) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925227) (lf 7674593206973476683784) (lf 1925227) (lf 1925227))) (node (node (lf 9961448981879698046982) (lf 3277173) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 64325255864357) (lf 117661971955796) (lf 64325255864357) (lf 64325255864357)) (node (lf 1080987069898653896) (lf 1071941932995690510) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856913489) (lf 9076473702282449567758) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3825377289) (lf 918841536836894748) (lf 3825377289) (lf 3825377289)) (node (lf 1548459) (lf 1080950779504345118) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 1130537657895387172) (lf 1728715) (lf 1728715)) (node (lf 13798700558169410289718) (lf 8707800032884510294036) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10847144912192639614982) (lf 900827140743299136) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1614019) (lf 9298077846437966217268) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 1130534361507938372) (lf 1925283) (lf 1925283)) (node (lf 3244303) (lf 9002902910864219226148) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764917767) (lf 3457359) (lf 9003074071839315427408) (lf 4764917767)) (node (lf 91277957943850287122169870) (lf 116559910174766) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886871749) (lf 1130538755527983112) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016824881924623630630988) (lf 9002893888271801679880) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5570207763) (lf 3473791) (lf 5570207763) (lf 5570207763)) (node (lf 9002857885867424759956) (lf 7379481341585722294300) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544200348022960848916) (lf 891797948303196180) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132507192107217) (lf 8707745986390446866446) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10537312397) (lf 963857187447791646) (lf 10537312397) (lf 10537312397)) (node (lf 4362575917) (lf 864785691690139692) (lf 4362575917) (lf 4362575917)) (node (lf 8389369885) (lf 1071947981182058534) (lf 8389369885) (lf 8389369885)) (node (lf 2072827) (lf 7231871356900223533078) (lf 2072827) (lf 2072827))) (node (node (lf 12416508041) (lf 1135017070347386952) (lf 12416508041) (lf 12416508041)) (node (lf 8412634141899923931268) (lf 9298122883533751631926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 1130538759688732742) (lf 16443580645) (lf 16443580645)) (node (lf 3178789) (lf 8560181054193896308774) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 7674728341350577111096) (lf 1138821)) (node (lf 3154485291) (lf 1080987068958376032) (lf 3154485291) (lf 3154485291)) (node (lf 40136939708425) (lf 1080976068271784012) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 1099008061853302892) (lf 16040927463) (lf 16040927463))) (node (node (lf 80396297311661228071944203) (lf 3539291) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1369155862660497452) (lf 131953610063926) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 61028197556295) (lf 1130531059214909452) (lf 61028197556295) (lf 61028197556295)) (node (lf 8855504637150434525356) (lf 6789068428839538032652) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 954862087519248530) (lf 13423370312) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7010591510958326464662) (lf 8855392004271011168284) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430134471) (lf 882790749182656534) (lf 14430134471) (lf 14430134471)) (node (lf 16577880275) (lf 8560027921910960783380) (lf 16577880275) (lf 16577880275))) (node (node (lf 123158188507292) (lf 1135014320024813612) (lf 123158188507292) (lf 123158188507292)) (node (lf 4362592303) (lf 7822239238048180518958) (lf 4362592303) (lf 4362592303)) (node (lf 15101321375) (lf 1130537658700693552) (lf 15101321375) (lf 15101321375)) (node (lf 8389533761) (lf 8560226081394077073430) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 2483101701) (lf 3473723) (lf 9076689904751377694788) (lf 2483101701)) (node (lf 90673421238057828838834188) (lf 94568603549726) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638012103) (lf 1130480481410842632) (lf 15638012103) (lf 15638012103)) (node (lf 1621357445551784008) (lf 8707529810309797806088) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 112711552966797) (lf 3391851) (lf 112711552966797) (lf 112711552966797)) (node (lf 7717953587) (lf 138551887888456) (lf 7717953587) (lf 7717953587)) (node (lf 62128917192777) (lf 792718756098211854) (lf 62128917192777) (lf 62128917192777)) (node (lf 131957436268774) (lf 8707800028486463782924) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 100615985488007) (lf 16912769148) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953526455) (lf 819741998834958366) (lf 12953526455) (lf 12953526455)) (node (lf 761939) (lf 792723704772952100) (lf 761939) (lf 761939)) (node (lf 16980549861) (lf 7305793440084505690132) (lf 16980549861) (lf 16980549861))) (node (node (lf 11611185285) (lf 1080962874132160564) (lf 11611185285) (lf 11611185285)) (node (lf 1581121) (lf 7822239241346715402292) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 1130537659237564472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227913) (lf 8560081973902582349860) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221666949) (lf 3211591) (lf 9002947965552190685254) (lf 13221666949)) (node (lf 1433647) (lf 112161729380396) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 891797947497889800) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 8781442887394336833544) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961593105864873598982) (lf 3252619) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 93091568025198314593337380) (lf 123159664394326) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7718232147) (lf 698140415546802196) (lf 7718232147) (lf 7718232147)) (node (lf 62129856716849) (lf 7231862345302922264590) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269787) (lf 1080971123422527516) (lf 1269787) (lf 1269787)) (node (lf 1564843) (lf 9298239963929923944478) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 828753601303609382) (lf 1663131) (lf 1663131)) (node (lf 16577781943) (lf 8707908119275567382548) (lf 16577781943) (lf 16577781943))) (node (node (lf 15503581351) (lf 963875884313002048) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 7379562420672666271798) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1130538759554515012) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 8781587017975575740452) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208302727) (lf 3375445) (lf 9076861061328427384936) (lf 11208302727)) (node (lf 131403519221927) (lf 138550143057966) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724033677) (lf 698140415009931276) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016824881924623227781164) (lf 8707754990291166740488) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 14161191059) (lf 10469531676) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 7527082315773431414812) (lf 1499191) (lf 1499191)) (node (lf 16443416787) (lf 1044920335634071572) (lf 16443416787) (lf 16443416787)) (node (lf 132507191877809) (lf 9076734911060837531662) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 8117414155484147122316) (lf 1134993975838007326) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074909) (lf 9298059827641410191404) (lf 4094074909) (lf 4094074909)) (node (lf 16980353237) (lf 1130538757541249062) (lf 16980353237) (lf 16980353237)) (node (lf 8389566573) (lf 7305703369191469744150) (lf 8389566573) (lf 8389566573))) (node (node (lf 11879620745) (lf 963882476215304259) (lf 11879620745) (lf 11879620745)) (node (lf 47834058006599) (lf 9298077853035035983936) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676933) (lf 1130533262801600592) (lf 15906676933) (lf 15906676933)) (node (lf 3309861) (lf 8707908129171172032550) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 8560181064089500958776) (lf 1138823)) (node (lf 15772016811) (lf 94568469331996) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874309) (lf 9298122895628379537484) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 1130538762238869612) (lf 16577847527) (lf 16577847527))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 106114751783085) (lf 12885540928) (lf 106114751783085) (lf 106114751783085)) (node (lf 61028197523471) (lf 1130534357749841932) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 8707529812508821061644) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 1335374) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 7527046288075924013086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430036119) (lf 936833944711200790) (lf 14430036119) (lf 14430036119)) (node (lf 68727329415221) (lf 9002758786880050085908) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 319523) (lf 918841538044854318) (lf 319523) (lf 319523)) (node (lf 4228309023) (lf 7527136368864564609070) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348688) (lf 1130511270958104632) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3187075) (lf 8707908120375079010326) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3375425) (lf 9002947964452679057476) (lf 4630618117)) (node (lf 130304007577765) (lf 109961766567966) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035269) (lf 1130484879457419272) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257865) (lf 7231799291609604079624) (lf 15638257865) (lf 15638257865))) (node (node (lf 918828892453707914) (lf 3342701) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12282388627) (lf 123158993305676) (lf 12282388627) (lf 12282388627)) (node (lf 12396716473473078755400) (lf 1130511268139532302) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 131957436235950) (lf 9076861010750892507148) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 963857191810515078) (lf 774708756574732316) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1515701) (lf 7527136360068471586846) (lf 1515701) (lf 1515701)) (node (lf 679963) (lf 891802896575283236) (lf 679963) (lf 679963)) (node (lf 16443547829) (lf 9076680871163843870740) (lf 16443547829) (lf 16443547829))) (node (node (lf 15369281669) (lf 864791194952532022) (lf 15369281669) (lf 15369281669)) (node (lf 12953575601) (lf 864790089736650804) (lf 12953575601) (lf 12953575601)) (node (lf 1876163) (lf 1130512371275055172) (lf 1876163) (lf 1876163)) (node (lf 3457291) (lf 8560118002699601379364) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1006706695) (lf 3457353) (lf 9076843028238220197958) (lf 1006706695)) (node (lf 61026184060967) (lf 131952938975276) (lf 61026184060967) (lf 61026184060967)) (node (lf 42336231399437) (lf 1044920334828765192) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 8560117987306438590472) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 86871016292486) (lf 3187075) (lf 86871016292486) (lf 86871016292486)) (node (lf 101716973625493) (lf 138553498501216) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 747682760227078164) (lf 14430134419) (lf 14430134419)) (node (lf 7584194641) (lf 8781388847497343172622) (lf 7584194641) (lf 7584194641))) (node (node (lf 1286299) (lf 878296495940796446) (lf 1286299) (lf 1286299)) (node (lf 1466523) (lf 783720898397323308) (lf 1466523) (lf 1466523)) (node (lf 6510321741) (lf 891803996086911014) (lf 6510321741) (lf 6510321741)) (node (lf 2023669) (lf 6125057705276382412822) (lf 2023669) (lf 2023669))) (node (node (lf 8486322024707295297670) (lf 1135014321366990912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115943860034904130) (lf 9298023804341949300790) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258149) (lf 1130531063107223622) (lf 7047258149) (lf 7047258149)) (node (lf 3490077) (lf 8781695104366632828964) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355835527) (lf 3490133) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959783715651750) (lf 112162266251316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886822541) (lf 1130494775330652172) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639757) (lf 8560226073697495678984) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1946329107) (lf 13087522846) (lf 1946329107) (lf 1946329107)) (node (lf 65424767508519) (lf 7084369465202851627036) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295802005) (lf 1071941933398343700) (lf 14295802005) (lf 14295802005)) (node (lf 1085498367919587536) (lf 6789077440436839301140) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10671546511) (lf 810742501865848876) (lf 10671546511) (lf 10671546511)) (node (lf 8389107741) (lf 9298077842039919706156) (lf 8389107741) (lf 8389107741)) (node (lf 16980353181) (lf 1130511270421233712) (lf 16980353181) (lf 16980353181)) (node (lf 1139548161054572732) (lf 7305739397988488773654) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15637717129) (lf 117660831105102) (lf 15637717129) (lf 15637717129)) (node (lf 98531217821732469624815622) (lf 8855392024062220468288) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 1130537660848177232) (lf 15369543845) (lf 15369543845)) (node (lf 3227943) (lf 7674728336952530599984) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 9002947957855609290808) (lf 1204363)) (node (lf 24741897609229) (lf 109961632350236) (lf 24741897609229) (lf 24741897609229)) (node (lf 12101532526851584983048) (lf 9298239993616737894484) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16577781927) (lf 1130538762775740532) (lf 16577781927) (lf 16577781927))) (node (node (lf 42334217805837) (lf 3309923) (lf 42334217805837) (lf 42334217805837)) (node (lf 132504104607919) (lf 131954281152576) (lf 132504104607919) (lf 132504104607919)) (node (lf 53331750412365) (lf 1130538755796418572) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856700463) (lf 7231862344203410636812) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3691241495) (lf 14362001475) (lf 3691241495) (lf 3691241495)) (node (lf 3825655861) (lf 7822203200455068467230) (lf 3825655861) (lf 3825655861)) (node (lf 15101255893) (lf 1062934734277804054) (lf 15101255893) (lf 15101255893)) (node (lf 13724936101522781798452) (lf 7674638249566820237332) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1466531) (lf 1135002771931029550) (lf 1466531) (lf 1466531)) (node (lf 516127) (lf 9298023799943902789678) (lf 516127) (lf 516127)) (node (lf 843877) (lf 1130517868027969592) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 7231871364596804927524) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 9003056050843736145988) (lf 9463472261)) (node (lf 130303739076749) (lf 117658348077086) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595131529) (lf 747682759421771784) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145161) (lf 8707538817509052563464) (lf 16175145161) (lf 16175145161))) (node (node (lf 25840603750411) (lf 3482023) (lf 25840603750411) (lf 25840603750411)) (node (lf 1482805) (lf 14362001486) (lf 1482805) (lf 1482805)) (node (lf 123159329734856) (lf 1130517865209397262) (lf 123159329734856) (lf 123159329734856)) (node (lf 7584211053) (lf 8559955861018387841038) (lf 7584211053) (lf 7584211053))) (node (node (lf 7896026205551422750854) (lf 819744752848519196) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 417835) (lf 9298023791147809767454) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 1044925280483049499) (lf 2056413) (lf 2056413)) (node (lf 2023543) (lf 8781541973183208931348) (lf 2023543) (lf 2023543))) (node (node (lf 30239724199943) (lf 963877534855512118) (lf 30239724199943) (lf 30239724199943)) (node (lf 565315) (lf 7822320306140008218676) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 1130531062973005892) (lf 1892547) (lf 1892547)) (node (lf 3293453) (lf 7674737337554715590692) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1543626759) (lf 3440973) (lf 8781695128555888640080) (lf 1543626759)) (node (lf 34637770711055) (lf 105564793733166) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551661581) (lf 1071941932593037320) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 7674728314962298044424) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 783713206178758790) (lf 3539325) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702859460773) (lf 6641602571436743295004) (lf 134702859460773) (lf 134702859460773)) (node (lf 46734814781461) (lf 828747553519894548) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584161841) (lf 9076545759876487626766) (lf 7584161841) (lf 7584161841))) (node (node (lf 1286173) (lf 864777994370547742) (lf 1286173) (lf 1286173)) (node (lf 2056347) (lf 8264952087519248678956) (lf 2056347) (lf 2056347)) (node (lf 8389369941) (lf 1044926383417786406) (lf 8389369941) (lf 8389369941)) (node (lf 16443580601) (lf 7305649325995941199894) (lf 16443580601) (lf 16443580601))) (node (node (lf 15637733541) (lf 109964249645128) (lf 15637733541) (lf 15637733541)) (node (lf 97926681115943859833552900) (lf 1080963973643878454) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 1130534361642156102) (lf 7852564549) (lf 7852564549)) (node (lf 3440927) (lf 7305793449980110340134) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1122313) (lf 3424599) (lf 1122313) (lf 1122313)) (node (lf 8781505959233624260750) (lf 123157382692916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132620) (lf 1130504670935449612) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091597) (lf 9076734907762302648328) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5704687637) (lf 11678277678) (lf 5704687637) (lf 5704687637)) (node (lf 34638307581975) (lf 7527172387765978988572) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002017000365523092) (lf 1130538756333289492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367650955440) (lf 8559964871516177481748) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 8191210140077751713934) (lf 918828887084204067) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980123837) (lf 6715425586424339398702) (lf 16980123837) (lf 16980123837)) (node (lf 6510338079) (lf 1130517867491098672) (lf 6510338079) (lf 6510338079)) (node (lf 974911) (lf 7305793441184017317910) (lf 974911) (lf 974911))) (node (node (lf 15637880969) (lf 1080980466318344259) (lf 15637880969) (lf 15637880969)) (node (lf 1035945575462789314) (lf 9298167925027583557696) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274567) (lf 1071984265065775208) (lf 7047274567) (lf 7047274567)) (node (lf 3375405) (lf 9076689893756261417008) (lf 3375405) (lf 3375405)))))))
set_option maxRecDepth 524288 in
private def p34652 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f4c8be8f6103d23ed43ae8fd10e0a1dbc38e871f09ba0afc1648f0d03ca03ac7d6811107621b6402391b10525471626e84f707ba3eea184c05d237a020c3d8889110221d0c7d191c51ec2471c18481451f69472646e88950b2d471e30a819b03ae07940f4824f1f5a470c7da51c58c2a066c0f4830d1f6a075c0f2824f1f5a470e36c91c187620a423a1c05d237a020c3ac8742a37b00a4018802d23791d0e7e9860d032e0f043d687b30f62236441a8891113a21543fd83f7038e07143a1824f0b5e191c3248fcf0c1e1ae28dfc083028200a401891bd9e1a3eec27b83c70bd246ee21d83e8a37307ec7d651b784aa07128dac24f01bd46ce429919b038946c61138ea2a35f059c02380baa2ab3e8c0cb9155235a07e47d682550daa460c0e251ada2aa3e8c7b08fb505ea459c3689183a3061ff28d5c4f507d146a60b391a7801a006427b810c847308e41188360a34b048c1fb51a39102213a8d0c41b00620efc8b188a5028a051c46c8f611e1a210c0b383dd09ba02ea8cfc1451ec14676006801909f20b6c088519b91221fea8ccc5d10c55465e30b8753232b170c35c51938c5644ec8c8d1111145463e12b81c4a31b3b4c8c5c1770271462603e90b0a30f17cc27a91188d6f0f1c35b51858602459a8c1c835115a189a8c0c409084618ac2ea8fbaa2ff00bc0158ea2a2fb182428283f6a2f722443d843178c3a01c42024315862a0d3418b5179807e45328bbc05f011a002a883c195220d459e0cb9166a2eb093c06e5173832e0bdc0e391250c5945c6063916f8fee1f1e46787c6a2db145c202516b8022003409a5169801a04da8b3c60100ca071a8b2c3c907fd0bb603b8402821306cc08482e985da0d14174413d8a2a0ffa09cc13d003204e234ac0eb02151a4634a85b30d21200645f8800900720fc40151638bfe18aa8b0c5f7037513c627885508d63193c358515f812202c28aec3a90756075a054c3c70bee06ec0818107004e02a41f5515b874e0c3a8acc0eb026d455e41a88aca11f17bc84751558bfe18047f241a7832a00d411581a6a2a703ac0885151820e0b9a8a7c09101a9453604880b4a297400c80286bd2001452630f81d690670d0441f8832903f235440f5147812202ca8a2c15d02ae02ca269c4d30e25450e46c88c4a283024406b511f80ba447a89fc2f7038d44f6306913b87820fd289cc3c100d20fda89bc7ed118f22f44635135809e0432899c19b0c3617327f3c05b00ba3f9a898c6b50f551446079851109b544be12a8a64a25b13b488c47e981061fa4895c8d90f5944a6467880ea24f18a40e291258d6a228a891c8d7101544868888868a23f0f041fa8083109a235c3d5511d883a1044628511b9b5e0b1467e487391aa21ca88cc3c7087a01141f451178b9a1da43878550a22b0efc1ed5113806a00f474843f387820fca888c8d71099443e2a0854f08f544360ca81a6a21701b4044470b8ed21c2a884c3bf0baa105c1ed470b8e161542883c2c50bae00e40d451058e761dda05dc0eb021902de05b800f0175440e0a98397023e05ca611c153073603140ba4bff8a122ff63d187de8ef31de45fe878317fd1de63c5878718451c262b98778822b1d9c3bb87790e1217b42e6410f821e004408a5101809e0f923cdc00b0f361e6287fc65508a143f603d90fc8f9b23543e650fd8792146c30e8406a1f717a41f150f98d9243de2fd862ca1eb175c0d350c78792431a879c6ef01b943c628a8404831f16540c750ef8bf61b1431650ed86fa062a2d1c7470b4618aa861c177026e007c06b40098012000486150eb85620c42872c17721ca0352874c04f0221209e8688826a1cf145c20350e5803e04da871c8d7114543060ab90c0a1c303ac09d50df917a20a2866c3c9219943761e3819900a2009a86dc5ef08e60f8a464c425219122e646b88b88f3f1e7c4644cc79992331c2a850d9a1a2229286bc5f700a20f9a86ac8911091434e0bb8135003e0352868c8d90fd1433e0bb80daa19b145c2148400a19710ac864c6132179431e28b84290809431607590b5809a0b8408847f182ee42d23d0c7a10fe1025e0ae8096a1871754315909307b943062a8834b02dd42fe1e48400a17b0f2420150bb8c4209da858c3c9216142e60d78026a16f007c09f50ab87460ef23edd0ab0fb51e963d287e0a16b035c00f8134a167193c35750b18c42100a857c19b03ad42b60758134a157238c44950a98c3a429e1e48406a14b0f243108406a147066c31081d6a14321143dec8cf0f7922ce46788b2a13f15a423d48eb919e23aa84ec7670ef1220646c884290f7238c43d48678fa222523d2c7a510cd1e8e3d1887e9043220444b8820a1370a6c1de5099909222443f75097902e23543e95095801200042ea83db0c56424e42188d9114942460ac815d01ad423e327868ca11b16f42e186aea1170d5413f5089833a067c1b05087868e09da842c8390fa323743e85083835a0e04121508185a220e440ac8dd102941fe1e583cd0aa141f62658508913701ec201483d82a2159c0b146b78be60fa235ac8d70fe5037635a85bb0d6d036e06d801701b91ea63d4883c8f2f1e5c44d85ae91cf099c4738807917e201a402c8e31009236e46e88daa0f720dc83cc8e30fb51f8e44b87e291c3238c47047a78f4e1f5a83bc44f08f141d632b835b0aa1) (ReplayFast.packedGroup 6 0x65c7df8e4300ba0c242ff83c10f661ec441a889110aa22b43fd83f50c5a071435d824f0d3e03747e748d39f7e234c92bc40303c23eb2929d2531fa63efc4698e4300ba100c7d691fb24ab07847d152539f7e1d6c469525184de45228d9c1972436098c8d951ef849e47828d0d1af249d234e1848625040e3ed4721805d08063eb48de88d3106a1ecc0a38f0d249e011c8d784f723de46847dd524fa2fe020a469c07903360c242ff83c110aa22b41fa88d3233218b47e6924f03ae186c3628fcea49f1aec0e886b10d363f3a8a4c07903360c348a448d384da09bc769921b1f9d168e3008197038e1ff441a88ad11a6168a203c61d0792101a8c7c197231d101e03e8406a49b14e443fc87f11aa2222925c4232179492630091b6a48f17542fd86c90c51490e36f862ca393472443852398ba6458a8ecc6df0611100e721830905021894102820b0eb61d841988fd31fa21b7c2fe85d30c4e228c45588d7112221343d892431f7e0f2403e8621247201f431083c906123f4c2fe85d30dbe189c8ec8525080547661e488a511b2210c18485d3080a108c7dd83bf00620f742718f0d246a01648ec5243861217f41e0841500ba0fdc8be85011ec201e409d80eb24863c32873c3c90c42439a922c23306c1490e02e8309082a48ee0168082a46b00c4913c8ab11221ec40414849861217f42118fbb077e10248e28849112222ac8c0519da126458a8abc7b322ae18a27e5d1570f6520962e886d50c510c267e588250c260f241848409233a48ec721519d9f96209430983c90612102444d919d244e0c0491a8fd2a4831ec41478891102148f63fe85af106a2282900c07b240148a6309919f879248e244dc89b1ec14676913819700b648d47e9860b038e1ff441a88d3061210247e588250c26467c1e4922900f63d840a08f0d233a3f44382923d0e8d48fe1e4807b0a36101291ec50107fd48d67e588250c260f2491a8308a44f3f2c412861307920c2420492271f45467e4128fcb0c260c2420483c9233e48ee0388402a4731024201519f9f6a390c412922900f6467a91ac4090279485602d860b242948a64128309081243247e5522780fa100a412cfcb244e390c41281ff1f69209641292271c8601bc7d1806d1ec20bd47df860d00aa3f2c3ac875d1fa63f4428287050e8e234445e87f9242d489e7df83091f96103c7dd8763118a489a8e8c3af031122c646c88b0904b3f2c3b18fb51f7e3f2c9148e43104a07f47d648259f961d747e887591fa60c242048825246a3e8a412c3b100d20bdc89f87f311ae209419282c923a148de2ef84e30e4148d60f58fcaa467235c3e148bb919e22ea335c2270bb6117c3355231811a031a917d123051d48b606f824f051d47968f28f0ca4571024044520d832e4832914cfb506123f2c2078fbb237e23162f488c4a44f46fc7da48cb8ffa1c8441a88caa44b05dc09b51f580d247d2911cfbb23db011404451bf828e3c32462c4f7118920ae471882b068146f67b091b99f6a051472143099f960c248de91ed00ee3b4c0388e4300f63d8403e8fa300aa00748dc842f0c2646fc3d888910ff646dc305813d1fa547b60388e4300f647b2910c76f16ed487e8f791191f7546f67e583090ec646f28dbc197236d46f67df8055237a01b40378fa31ec21d648fd8fd2a37b3efc72191ed00f246f290ec5e50c9e1b9434751c5a3de471290dc605092e44ea90cc38505c5485e17a87429017111404443098612390c7e5880b0792184c2198402a42b44fc38291e78e8e479c3fe52058ea20c52405c3091c863f2c0ff8fbf10163ed28e8cf0d23870104044480b8eb23f4c320863503d607f47d18fad00d244fc3f988d7101648147e791d101ba3f3412791c2a4270f1c1f451f58e8644fc17791f51fa5484689d920f81961f1c428520d838a0a44891d1230fe5482e01f8088a16f42dc06a45a58b4a167c904c2f5038d47de1e3804b23ed47be27b84f923de3eea903c333031148163ac877d1fa544fe0cb913e8cd71924335520382ce02ca900c613079210bc8b651ff82ee035a8fec5bf0b82009a8fdc3c1060245f43a1919ba336214a8fcc177228147de23b83e688eb11d42348550a3eb146409d514f82ee453a8f9c7f511b2210c0a281471ec23c34075804702ce471408651f1849e0362878c3c90c2210bc87851eda33e3ed28e6c167008e02ca184cfcb061216942cf87591fa647b47d191cd0ec63ed28e6c05b05ee47340e351ef8bbe3f428f6c6150eb23f4c8f691d11f9947b62ec875d1fa147ae76981471e1a47a60bb9158a3cf20d4469489d91b222742d751e582823d823cfc79f1091478e0279152a3c3024406c4231808e059c049823101610c267e591bb0611477e0cb805b227f182c89f51dd8c9e1a3a8edc3bf00620f72184cfcb1f7e0c248decfa300ba46f43ac876301063f4c7da87b105ee22443fd8742a3b343847b051d78dca183c35951d58a02474e177813a86130c247e586150eb23f4c8e8c77d1f9e1b9485948c5878e23128e7c6e50d6547363f988d70f5646f404143099f9646ec18451cb8fa21f72895d12b1085471e0cb860b0602071a8ddc61323630f24217840286133f347e583091f7d231602791ba8e87065c30681c6861301748de80830f62224440887b3106a21543d688d9118a0f043a18fa30612)) (q (ReplayFast.packedGroup 6 0x236446b8799119a002c2d68746848309041b04d3d82ce042c414c01f0161203e1ff816b061249543f98fd30bfa203c69d8fcf10523e8c89391aa9a7710c4426c0711087186485e4829886201c4858480f86120ffc0b587f31fa617f4218925500e23ed446990b11f451fce21883c90a2a0c5a3ebc64f0d15137e0fc83fe8807468c89d43e982e20642185c5ff23aa438c8b1416b87fe0c2c0fc8fad07d205ac78643dd8bde47da0b5c3dd08120ffc1848fbf081a3eec022910b1ec2038c0b5830907fe3efc1ee840d1f7601142049255037a065c2ff83c1011201ac769825522aa07147e687f50bde47dc46c8ea30f3200cc8bb43e982d60c247d683ff1f7e0f742068fbb008a0f1c2049255032e17fc31284f707d216c42d985ef1f9a1b5431388a311ae1fcc0e2824f04ae3f3c38086b287bb0ffc18591ab07fe0f747b0925502d6065c1848fbf0bfe0f048b188a311ae1fcc42681c507ee095428087b11da50f7692a816b06123efc1edc1970bfe0f048b188a311ae1fcc42691a5038d0c2e0b581bd1f7e0ffc1848fb5061610242068fbb008a0f6c786814309bd0f6e1ff8045078e495418484f707d217bc7e691f323590c2e184816b1f6a49547df85ff07fe34ec8df88d322c63c34451814311ae3d841fa87f300da47d47dd8011087a02220b5c3091f7e0ffc7d1806f02d61024206922283af1f5c1a08897106105ae7d1840302d6079c1ff416b87fe46f478691b91f6a0ffc037819b06123efc2ff83c10502458c45288a3114e22a446c88d7119e22f4421884d101e20a41fb85012292187c3ab91d90762487c7b08123064a0a4412781d7061605ac7dd843d238505ae15f91b907fe05ac0878529238a482c01b8ea282d73f4418486251a7a05ac0b481670eee0ef4751803707ba0f6c38d845f18023f3437f864f0d71487e075921ea2930c247df85ff07823c348dc8fb522c6228c46b884d07ee140445488bd10520ffc020806f0c4a3f4c8be8f6101d604ec1778765076213e419287c3857e0442201c3ff1f46079c1ff806f1f7e0c247da81431ec249549299149061a146412784030272458c7dd817102ee228c21e8ed311ae482c3e192311d45495e0bb80d4a4ab0ffc18485d30baa3f448c38fbaa4a70ffc8de8fd31f6a0c247df85ff07820ffc312876507621b7c8c3862d1f76229445188a90baa00ec46c88d7117a210c426882907ba0fdc07f87450649494641a87fca3ab065c1e087f3109a071c8ea83f6a43f0c3409d51f38082442a8f5c04123cb01bc04451bfa3720ffc18485ff0c56228c46b87f324123d8403680eb23e946f60f18faca3730ffc18485cf0baa487a8d5c1f91f594686022918180d602228b6c00f01b1449e0cb82570d92449a861c8531122390e455887f8dbe18a226fd10b1ec10fd601d83c1114a228c46c88d7108621341ed83dd07ee0fd427084df0b02112429c887f0a11234e89f889ba24a18aa3d8c06d2185101e8c88628880700ec18485d50bfe0f0431588a511b2210c1ee84e30eae3f421ffce430612101c204841b082a3eec7df83c707fe015402d80591f463d84310916c87ff390c184840708363eec1e384151f7e10242018fad1136234c27b804f07d216c42f98fd107fe140428a85171fa63d842fe87b10e0a1d1c46888bd0ff2459c92a48d39136390c184840708363eec1e384151f7e10242018fad11a6145c03d81e1080a3e8c2fc86191f9e46043fe8835115a1d847e885d3231b1b143135181878e01ec20286191f9e065c2fc81c7038a0bbc131918c91a74794721413d8c3a04f244dce430612101c20d8fbb078e10547df840911a613dc02783e90b6246e444d508580fa42f2469cfb5237e390a438c8dd10e1168e84283b289f71c2c2a880f309b513c627d84f0880f100c7d68e430612234c20385010a2a145c7e98f6100b205147da87b10b4649523d8c30124a9101e2018fad1c86101c3d8805b24a91ec620388d31c860c248f98f610f6246f47e985fd230248ec786518180f60c2487082ef060e3e8c0cb91eb038d1ec646991f31ec201ec1e483090f661ec48d0883511223e8c45687fb032e18040e382ef0276004431591810b9e174c2ea8fd123563eea927c3bf07b947ce203830923423e8c30091bd1fa646148f5c7fd106a22b4929862aa37b1d6c20351a1a4ae101a424c6c50c51101e7218fb5080e015402c805723d63d82203c3091f6a47cc7e985fd11a646f420386210c323e8c7e786c522e5101e469807b23e63f4c20383c91c8610140a384231e1a3eec0188849234147ce2018fad1c8647cc02d805900ae3e8c7b08ed304da45228f9c8d30c3a101c7218309028e05147868f6100f648fc075842302763eec177830d077e17540188fa3249e065c30091f3038d101e46983c908063eb472183090f66101c41a805500b6016402b88ad1f463d84769862104da10148a49258880f234c1e484031f5a0c243d987b1106a224445687fb080e01ec9288fd30bfa44fc8c08fa30c421012928c3090c3a48fc8c085fb0c023f3c9288fa2a4b7065c0e344078f6222443fd87b3106a22b446983c906123d849048fa300fa1884203840524b33f4c2fe9180a413065c3009208880f101c46952538ba61d847e848d39f7e494c7b088d31c8601749278083006200b47dd8f0d09ee46ba469c8d31f46) (ReplayFast.packedGroup 6 0x30491f9154818305c406081910b2a12ca921c255234e071435a88a3243e129491fc48b1f8248c62e98626a34f18043068fc0a2fb3e842088fa482d305ac8ec90ff230e01140848169011123767ec84111f8d05a68be910505ea43fc46e84f7234e05a42968183246228ca46ed17d028623720b4c01909ee469c088816905620b92918c1211515488e75284111d41487e12a9074a43701144665217a2764644316521585ea45228fdcfb308163ec2201c5ff0916018c01b840322013d967b18f5b1eba3d947ab85d500c22302317c8a30c5b18bc2cf862ca3ef12342458fc4a3eb13f435b51d980e242fa8eac07111ad46fe69b8d390aa144167b184111ebd436e22d9114a1af44542cf913a821301b4885801102760bbc09b817121b6042446b8041007e0114014816b03fa07ac8df91050916435c7458ecf1d92116c3a187f511020f6426e80fd0a5a060c50f5105a20a3b428dfcaa521b701b408488d7221600fc022801102d604dc09d817105de46cc03681fd03d6436c24591059d423e847d5808d00c2095488251b39da2102c76750dba1b6102c7d48f9f0c1a4552084d10b007e0114014801100da05ac09d82ef236646fc0848ed51da23a2c76785ff2202210444086b5114a1d0c8cd8ec90dc2078c7654109a37e05ac036910b008a00fc008813b2366010408491c589162a92084c0291f823a847dc8f0b011a116c88088450f7a028c07d80fd14ea2a9c1948739021146fe03690bea37b424c8cd51b9a24a466a8d9d0bf21ff43fc7e084171f7111a604a84691f4546b68cd85d500762294440924ea35717fc89d51a580c249228d1c6010389466e2ea8628a31b1864202517d9f6e10447d951779daa104476850f5a2e6238c37090f508160f747de51739f5610447d751619daa105c767515d8bfe1b8489d9121096945560308255038a45bc06751499f6a466c3a1513d87624832893c29122460702889c3b106494416063916f0381436e7688ea1011a3e847d5825500c2436c06580eb0f8e04ec3fb82ef0381440622d9108a1ff10442058fbc9a7b34f47da4fc388a6116c22e8fb91f8643ee2f783e6a1eb1b8436d8fd4a1cb18f43ac875d21c71c4c2e650db9f563b447d08f0b1d42065c12a80610066023406587c50f8e1fdc0e081c505de16a409d80e10f35435e2008f071d763c14869cfd30c1a095469e50cd8c1e42ca863c48b09123b5a83ac0cb22de071269ec85524a20712471cfab0dc23f0246ecf0f08223c2a46cc6210809235e309840489f741fc27d48d58c0245ca054c1990151234e0238d3c91a3180489348cf8c02490a460c60111a522fe30291b2917b01cc86948af80e643923f8c0730fe122863b5907487ff0f1c1ff489f80f2487a44bc0572491224617b92148cd71b0c335488f80b646da2d2c0650b49223603491fa91170f048be488980d2485a43bc19521e920fe3b3910482c705440b1417582a605d20d2c195034906ae0ca81aa834706540d141a9832a06a20b2c15102c905860a8816087af0efc1eb43d9877e0f621efc3bf07bd05ce0a981728393065c0e441c1832e07021fbc3c107ed07160cb81c48387065c0e143f987820fe2074c83f01d1208e41f88228fcb20fc3f247d9907e1f62416c897105920d644b88768f8320d43e047b3906a1eca3cec8910f39214e44888528f7f22443df4795917e1e52430c8bf10c1215e45f88568e0f2354383481791aa205a326c8dd0c991f2646e87c88f6b23743da485d91ba2172417c8e3105d206e471881a910f22f4468486d919e21b23ddc8d90f75113646b844c8017235c005470791821c1a326c8af0c9916be45085ae910b227c2d74539911e14e242cc8890a7120c64458538905f221429c482d911a14e23e4c8870a71113642c844c868320c41a047b7905e0d023dac82d068103a63e480e8811f1ed404747958f6e023a005c79500151e763ce800aa147170c3464fd38c1a01a47e8c48b22753f3e30c91649f9b018c90d474380d21d0a18bc3c9062d0bb61e482ec9f7f066c8ae4fbb83324582269c76909a5069e2ee81a68a230f342884fb580d244f27d6c03922253e8e1e590fe8e131d9c3844c238b12308a7b0c3c722013c3603d90cc9da70f1c86d4ea3878e43ea69dc07b218d1c4e3b487128433067410c4451879611420b7c15702dd06ee0cc81ba87cb0f1c1f243eb878e0faa32bc76b0cad1dde3b387768eeb1d9c3ba47738ece1dca202c3c908090af60cf82bc89b70f3426d417f82b205fa3bdc7670ef50f9e1e383e687c70f1c1f148ad8c3a48fa44dc07d21451ff61e390d68803018c0348ec887ff11bc1f3424d86aa0d3c188416b88023efc0b580691f46018c76983ff049a01b43fe87f1101f04cc0e580da8ffb0ffc2008fbf02d6018c76987b1049910061ff843107920ffc126806d0a2e10023ccc06d23d90c262d086a8838f18040cb889b038d09361ff8f61061201bc3cc8fb502863c348e18f6107fe1024218880f00ce3efa123c247068e09323ccc3ff03ce0c2226fc42721790c267b08fa30f320ffc032816b061218043f98fd30602137c7d691670ffa20d445683ff24aa0c2431386c91a763f3a466c07101111e667b08fa300ca203c2048fa31f6a0ffc032816b00e21e644218fce8f330bd4184860124aa459c3fe8835115a46322d6c8a51146))) (q (q (ReplayFast.packedGroup 6 0x3e6e204862d1152437c45288810baa00ec7cd924e896b03042188fb3194e100c070806f081205ac0f18fab11c618b445288a3114e2204919912910da440425884b51d42114c2ca803f019a093c12c8fc50c3642bc1778f9d1e16059c901801f0a5204327cec62d114a22042ea803b1f3a493c2fe84e31f921d5c7e34f9d8c5a22a486f91ad1f370ec407f83249ecb093c8e04f5fa27a064a067c2170b99033614880cd075e0fa2066c0cf000e03327aed0a523ed3d660f180e09eaf3e7489d4ed984b21aa2764c6ff15853a7e0b5848b039e186c7eb825914c93a762ff85d52325024e0498218848308cc1204ca7886211147e048dd8bb6023401b8227014a428488a462f88b24422201c431080513862ca818a890f15ac3b9410980ca4822070c0c1088a0304204816b0212038476a8fa51f5e3a7c11dc06121a5038608480c102d608ec0704403887a3ee211dc409086208ec7648ed100ca100c1ed423b80be08ec7cd8fa10dc2122c31740e182120304070816a890b469437091b881c30214204843111ba329c7608ec91d963b440cb86010dc20f04200862d114a228c44086b522221d0c0e28fb507ee0bbc1288485090e438409d8ebb01c210f47679101007646b43cd84e109961e5441848dd84763e6c7d086e10916018c317c5ff242d08ee11d88dd1f5508ee8d286e10d6a18ba084c0c1081205ac0fc810904763b547d28fb71d3a3a7e2188fc09d3b122c90a484f82ce043a11dc10903f20304204823b1d923b3403282f5038e100e2e985d51db108ee08480c1010a05ac11d84030bf217fc8538fa0880710f47cf85d500be102431588a3222210c47e88fa0847707e42048601087a08ec7d884311f663d647e9423b8c02017c20492090ff61ad442988a31fa610c474f410983f2030404284090212329c7608ec91daa3b3430084311da2100421e8ecf0baa23040e382ef027603ac75d83f50c5508e626e91ae82130304204816b02123d8c7ab860104723d7c7e99111114610f474e8f5c847307e40428409084e42a47b2410983f203040428087081205ac08484b3080608e47e08fa51f6e3ef424580631fa622fc8a4884f1fae0bbc17b888102763f6c0758f0f007608ec27187571fb108e60b582391f423e7c24580630bfe44ec7acd11111463a7211cd1a700c205ac11c813b05de3d6492d423980c205ac00f815b01e203ac7ac925b05de04e446e8d391f723c2c2ea803b0c5622940bc88810472445422980b49eb31fec35a885311463f4c74fcfb91d3b1b748cd4403887a030211dc3d9249e114c22c85cf1faa08ec37491dc82130304042840902d612cc8aa843d1d3a04247d084031f3d04260cb8f5902120efc7dc4e9d9d423a7474f8fd30baa444445191628213023403091a71eb23ee401b8108a2ab3f047d28f591d491c8e45587229eb30184046848b1fa6452442882ef0f8e04e40b880c8896710c40604109a202210435a800b24b603848e940c182d6042406084b31eb23b0403788d91da207ac0f381e31daa3b3476585ff0dc2448445288a7110221b49058e8b22023b3c02281431d7613dc29683e5227b165422984b6a24318a48cd85d31db33b3c8c38ed89eb312cc0f58f589f3b44842584f5982d6042406084b31eb201bc46c81e703c647147ce4fc38ba618aa7cecfc111c63e74020920b1d423f0c31688a5114e220443684b70b2a14b427b8fb9220300dc8804f599ec601bc46c8f5f0bfe018c245913b2222228c0f18f591daf1b8431644b38182042476b84b323aa3b447648ec1111a1d6476d4f05877a0d1418744b39dae0304084816b1e0a12ca893c5df249d12ce8e281ff23aa3d7c7d08fb300be12ca782c1fd1daf3c140848ec11d92030476b91d91da2223476d875b040544162cc817ea1eb048c1fb4ed79e0a3b5408480c102d63b047648ed71da201940fc8ecd241243d490a50ff89ee484a76bc06500e20c5c8c68edb1dae1b1c46a81f91d993c168ec80c102d63c14552848b1f823e844718fab0c02469435a88a3233618a47dc85d3230e3f1a7d3c6dd0c513c168ec80c1021205ac0fc8f0500be3e9c2458fc11f423ecc90490f585ea1ad44518aa9150e048451b83a902fe163c55584a70c593e9e0608aa49f3b3ecc0a18f0a9eb7062415080b09e0b05ac7af8f631eae23767e9911111461c8e36e862c818305ac06087231d9201bc46c81eb22ed1c8e08480c11d8205ac39191d52366231475d81ff02863b32391d1771daa45840388317231a18048c38edb1dae3b6418086c70ba6460c8b340c1818207ac060806f11b205ac8f690fe89670bd446e4169808a17a41f340c182d24764084816b03fa07fc25980c11e0917662ec876f0e453c160ff8fa11f3a102c7cf88c502863c12060c16b021247640b481fd03fe12cc02f8f5b23f63ecc7d380450bd2122c306825522aa487c37183e7038a483422987f7075e21b40604f5b82d604248ec816903fa07fc259805f05ea2374205848b02d60424259805f05ea237430688890ff6214c1fc8f5b024245527adcfa9118a050c78348dd9f56095437183b1224d12ce7af8f5b1eae3d64031860d04aa1b8c89e4169a3b205ac8be8109220a05a40fc805f22e609548d381c50d6a228c3fb886d225243fc8c388dd008a022400b9243011a488c87a920d051e0ebc10d80b508a6) (ReplayFast.packedGroup 6 0x3f742f085e31ec93e9676481f720dd3b46764906f1d763fc47688f991ec61fd48688fa503ee3f727d2cec920de3e948239187118a41cc7a982c91f913e963e1900b007a3f5c0d4910d1ea60afc163822320e63adc27c884e9da33b2483787c320163aec7f8920120b201a47d28ef1236e1fd48688fd1208e07dc7ee8fd7007a3d4c0d4804101d63b427ebc03b058a06a27e8cec920de461c46290731ea607dc1648fdd1f9300e40d44fa59d9241bc9009059088a3aec7f8880380d201b43e1900b0112003c0148043007e3f7475b8223221a200c3f34f6380ca0bd492d4ec98f86402c75d8ff10c023b2482c807108623e947e2862711461ad47b180651f323f1e28b91d89f8b17542e98f65a08e461c8394f638c02071412b8f629d933aec7f886010f86402c0348ec9208e461c21e90730ba63d947dec6b511463ede36f86269d933aec7f880690c02384c2ea840d22c6071c17a8f9907ea01b418580eb1ea53aee3e1900b03d641bc76484090862110c21e905920d2411c2ff86538dc2194c75b8fb71d3a018c75d4fb78f86402c37085ff09163aee7788ebb03ba3f727d9c87310b13b260ee8fdd1d920b148f58f529d9307ac83791e5008a010c8238fdd0baa01bc7d98ec9216241627d9c03d081a06a486c91629d931024218843d20b2411c8b1803d1d9222927d8d0d1114a18a27d7c48b22b93eae2ea90469f5307a48124fa58d923d8a7d0c16703153e7e23790689f3b41a482385e907fd3e6e02180889eb31b848344ecf8232002a752c34f04911f0e3e18ea49d9b06a47ee47c383f240943e18ecf1ea607f40f7906f1fba180488385d71d991f0e3e18ef100c23b3c7a98f5920d207e48128f9b208e00ec0f78fdd0bc60b140d487e70d6a07f48378601241210340e28f9920b2098c69d861920e13e6e7cd81ef1fb93e6e7678f53081207e4812918720e60b243e18ef100c200e42f081a90fce1ad47b281fd20dd3d968f6920900da3e627b1c84320e13d7e82c807121913d6620481fd20de104420b90592436411a767cecf20b201c421891c29db723148234ecf8f863bc4031804103c63fc476791c303f201b40fe81ef204a3e648378fdd1112175c3fa90d11daa10442069069208e47d427b907307ca0b1c23781a9006a3ada76ac2f5038d3b3e21e9047088a41bc22190690f863bc4031840909163a72764d0d103511f0e03581fd03f241bc8128edb208e3d643e18417081a41a482c91c31ea63c34745c1431f311f0e7ac8edb208e07bc7ee81fd20de3a2c75b80350bae3b540fc902503c63b3c3e18ec9008241a435d8f53220e1fbc86a91150983114c2604f599db6411c0438ece9db710f48d04ed58c023a92767c06b011207f40f1906f1fe23a2c7678eb7003e01ac221843120d24164880887d10813b3e7458eb703de3f7401a85d703f2409476790692202212c3d0910703523d4c768c2bf058e41cc27c81109d9f01ac7604ecda1a222943154ec9806a175c7f88601204a0d8c8cd9069114a228c44090d1249e441c0d484dd1ea60afc0208ec91d97007c0884ec9808201ac43e9059085a0222745c03f01223b248348e8b03c607bc7f88fdd0c023b2c82384171d753b2e035922b0bae18040358629114621f482c842701113b26035803f1d83110c0444ebb807a175c31488a51102434488a910d08a6086c8bc4ea583c63fc274fc6c520e13a2e03586c70dc241c48058d3f84e247823e1c03f1d6e1b741b1453d807a493c0d484dd0f8512163008484890710242118429208e41a4363919a88fb11f429e8482994f1ad443e8743003e474a471c60d00d2065c1e086b5222221f43a183f70116049c00548a98c1a01a412b84891a7921f6306806910071ad48f881c48ca717548ce9100896709cc201c61b215d0d8e8de910084a70ea4189423389ba038615f810e81931c942e640c181920384060816b09663b441198ec100ce10240f581e703c6021c76a8ecd1d9617fc3709121087a22944518ecf11024444880888b1d163b6c29481431d76059c087810d0566007c05883810eae0b92119c0c909663b44070806f018210240b581eb03ce078c0438ed51d9a3b2c2ff86e12242229445388a9110244a486f843d1d9e440474582330a5246bc75d803b235a442422980ff04a6093c0e5828f0276086c00f80b484a7186c85782ef222508ce0b590c71d91032607081eb0191033637184b0819303840f380c8812708cc3298092819305ac7ac80c1081203840378403087a238c653816b0812122c0318fbd1f5e3d747528fb71a7e3a7c55f852b0a522b0455e85550af2132c064845908aa14e43e487d9100621f41d88a97019a214489d86090a12050c787816102ce288a066c7c722520334149824f04a608bc85783631d430e841de40c98916018c7ae8ea509623a844348003007648cc78780c9235e04847b14f5d806e116c750c4b110d621a4440911121ad329e0b58f5901821024201843d11c61b8c7d748e380c6122c2ff913b2222228c76b8e9d1f5112d60318fcd04b2483a201c0e103ce0304653840308620384037840902d612d47ae861b03c63eac471862d114a22048808ea1007e102431688a722523ecc2948f5f05de3d948574f5f881218b4452888122023a8445490df114e21b47cd8f0b02ce043c08682bf003e0c9490183af1ebd)) (q (ReplayFast.packedGroup 6 0x43da74fc6531d1200c48238001085641bc45186b523463fc4310924a898f10841ff43f58ca63a2402e9071085641bc2fd8e13098e012c02390471ea6175474f862902820fd274fc42b1d3e41ba263c6531d120174838842b20de17ec2638ef1117e125c7f8911f20e23bc424b842b20de194c744802f1fae3f7483486c71586076437d4fd78ca63a2401780311fba411c76dc5f7086a0ffa263c0910ca63a2402e9071085641bc2fd84c7006200b48238f532406114c23790690d8e12247ab44c7898e411c7eb8edb20d13f5e3298e8920e210ac83785fb22c13b6e21a859d08de12fa203c5fb0d8e122420344c7a0e210ac83785fb0baa131c44088a51091131e048842b20de175488a845324063d4c215906f0baa194c744805d20e217ec709814107ea2122249c07323fd10ae263900b20e2194c744842b20b201742499121081e3adc823802b118a3d4c76d87ad0f56434435a91771fe2077c7ee822303460b147d44edb8ca63a2475b802b1d163d6a249d0710856416430286531d120174263900b0926411c2f48edb1fe2095c45481c520d21fec21b917b07fe3efe041802b1d6d3b6e249904720e210ac82c86050ca63a2402e84c703be3f7476d802f22c241a276dc5e9086e0ffc75b900b0ca63a247ee802f01061eb486882231f4a068c2f081e920e640941628f531063013c8fa43ff80960ffa249d0710856416430286531d120174263900b1c2600c488f8083091e124c24487ad0f56220486886b5222245dc1fb8ff103be3f742f18fa5249e44542ae84cb08c62184418442b8ca63a2421580591fad10ae2158fd8919317847d2442b88563f6c83480770ca63a2476d8fbf006223248234edb8ca63a2420c8eda9f7f131c805907108563f6c83480770792194c74480830f5a1eac3d788810d6a44a48bb8ff10336457c75b8091008e3efc01380eb1f31457e8648425208e46740ef8fdc9f7f045c83884c7201645dc7f8819b085601dc30983c90122011c8af90af004e0adc0f483131f7e037a8bbc607231d457e02384c7201641c42158fdb20d21b3c127828f0436059c8af442b88563bc27e4c501214d10ae2158f5b8ec64092215c6531d1210ac34cc031005a411c4628f52885710ac75b86531d1241c402b8e8b0f5644447ad869920b13d6e8908fcc91c70b1c8d04699898e402c83882590ca63a2402b8e8b0f561ebc89491c1085e1ad434c91b71f923fc2215c6531d12131c805907104b2015c015808d1d161eac91980cb091a125c471842b20d13a2e3298e89010605140a38f991ea648044629059081e411a471c6531d1245dc83847c7828a3e62263d0710ca63a247ad88e31d6e07ec0f290251fe2181c26384091d163bc40468263038a1fdc3e380cb22ef125c0a290591f3242a603d90c89d17194c74490a920b23f6c8348419208e23149008e8b1ea542a620486531d12104c83486f52225131e83881e51fe2181c0fd902503e23f743298e8911c63adc0158f5b215241a437a90a11de245dc42081471ea611042ce88c5098e411c22991938bc644528bbc6b5038a3d8c8c94fdb8c263f6a850c60700564282854d07103ca3fc430381f11fba194c74488e31d6e00ac8bb90a522da42a28d3c147204946862f081a8a2ef10243298e8911c63adc0158f5b20e2020c3d68881233a45dc823519d8bc6436a8c9c24f22fb433c7cc5177884a41648b9c60522db00ac8b0c489223d195e2278656a2bb0ac418951558ca6051c74450a9a0b242a47784f5b8ca63a2402d81e51fe110ae215905891c741c43298e8903f607948128ff100b605140a38f5b1f323d4c7789201008e416447188bea27b01cc8f051218ca63a24471840f0096411a889c59d0989437e03992569eb702443298e89028a051c7cc8f5302ee011c0b38f5aa1b3051c7a950d782ee3e62869c24f1a7942a603b90c89fb33f647a950a58c0e016c850c263010644c40e247c38f863e627edc42b05d93f663298e8902823f5e9008f989fa305047cc4fc980fa43227e2c6531d1205140a0902505ae3d4a7ced0cb20d13aee21283e691c7194c74484090826103c7ce48038b2a064a3e1c1411ea5194e401865320b201c4218920a8ca73aec81286530bfe1f0a329cebb204a194c3e1c1ff20dd194e401803f1d7640943e1900b1f8a194c00b806f00d63fc477891a50fea1ad486888a31ebe41a422181f31fba238c206904708de0f9405a84f704363d4c01c887691c71f0c8058fc50ca601bc7f8806b1de2469435a88a310fd194e401803f01123f1440187c320161024221843d20d2411c7af865311463fc435a8069047607148f78ef090073aec81287c320163adc4018f9903e607fc0f38fdd20de3fc411180350c02019443b87e70d6a46dc778806b1f92102421888e320b13f2675d902503ce3fc43e1900b10063e6403281ff20de18040f98fdd1d6e00d411188770fce1ad48db8ef100d607141278f65a2da02227afc6e1082218a2401ceb71d7640943e1900b03e607fc0f38fdd20de3fc42eb82230c023e943f387eb21a21ad489488a5234a3bc440190690dc218a414784090822095c82c90710a2e3f3a401c44310063b467869058880f101c89d4653882e1f0c329900a9d9301bc9054ebb9d763fc4764906f088a3b443068f5e9da33d947684fa5806a088c8864f659f4a) (q (ReplayFast.packedGroup 6 0x194c7448ef1011a00ac02b800309ee484c1f285b10b6617dc2298fdd01c21eb43fa8083038a223c20e824f201641a4410c6ef0d6503863298e8900561eec86880a30352057c07047c3812a3fc43298e891de2102474f87ab222210d421190691fa64162386c8c501873d4c3298e890186469a284c2c50345125635d80951fe23bc412a91c088570aa40f8821b221a3f72061cf530ec641bc386900b012a3fc430086531d120c6c01681971de2015c21580830f5645ec35a88ab2346496c12f80c320b23a2c8348fa70bae07b47ee40e78bee1f0a072c517214d030e016805701061eac88887ad0782447c1fb849501861e6c07180e701ca0c1441085089d17000c3298e8b1d1110ae3298e890856000a745c6191a763f42386c0951fe2194c744802d1de2015c00191a50ff645ec041842b8282107420a8f9920d2416430c8d3a812b02548378fa90ca63a243e386531d1210ac805870d1fba00bc04a906f1de2015c74587ad21a2238c83981471ea6231427c9047235e178c7d28eb691a7411c29ec5e30a791c3604a81df20dd05b61b0870d05790256001861b11a6416403e82310ca63a247ab90470062000c30d88d320b201f48cf85d51de2015c04187ad11024454229924f09ba434470b8e1520d2116c75b90a7012a032c28b8f9902823b340b68f529d9b194c7448141028a3d4c812810f03b60afc7664f578006186c469905900fa492a721c42321fd234e3298e890856402c77884150bfe421482388d3005e00ac7ee8eb703b63f14812846f1eb23d5a469c5ff0ca63a2420a8ef1223e122c83484351c86173c2eb85d31fba234c8394e438ca63a2420a85ff1de2015c215900b010645ec72150858bfe194c74484150856402c778805720e300c47ecc08322f622ac36f919a9eaf194c74480571f563f7402885f70bfe10547e284531fb2484c21a906909163d5a7ecc6531d1213dc86c4fc58ca63a243fe8fa3086a13dc8348f53091600b488f4fb18bae3e927d1c5f700a20faa04ac0951f453eae2ff8415005e21262eb846a885710ac0f2906e89073e6432981451d1110ae001861b1de2194c744842b0906102420a908520b1120e3298e8900ae07647ee802f010510ae21581d91fb910ae001861b0bae10ac82c807d233e45ec4558483098b1aec3164483800609bc232c0dd000510ae8bd88ab0ca63a241fac41522c5000e42484651f320fd40018eb720e210ac83785fb0ca63a24455917b1d3e3bc40398fab0ca63a240018eb707ea22ac8bd8e9f1de2228c838842b20de120c7ee8ed9098a402a76cc5d70bf61b247d88fa4909341c41fa842b20de120c7ee85d70bf6212274fc02b00ae020a241d071085641bc3628ed922f622ac1fa80031d6e41c4215906f0bf6194c744919b0c523a7c82385cf0ba641a4028907322da13d482c848324253b662328f9907ea000c75b9071085641bc2fd86531d123b6402a8fab80b601747f890591f5641a43638363208e3efe28b842311b13eae3108d3a9db30fd43298e8900063efa768c02b010513162328f9920e210ac83785fb0d6a1fc486782ef04da496c7f8446587ea194c74480031d6e00ac02c808308ca3f743298e8900b20fd40018eb720e210ac83785fb0f5a45ec44088ab098a41a48b68513220241642e785d3208e41cc028848309ea484a262d17b115611947ee8e9f0d76131274fc3f520e210ac83785fb0c52466c2e785d3208e41cc21a88d389ea1f0e0289212898b1eb4440859d085641bc26287c3086a3eaa3e1c3f50ca63a240018eb70056130c2628453086a44548234513805617ec363846ba2ae020a232c42b20de175c3298e8900b20fd40018eb7005641c42fd88d301050fd623283f51f311196215906f0ca63a2420e9069082a3b421fac409085641bc3298e89083a41a420a90590836411c70b8e1502823d4c27b859d1ec214b4232846b0197144c2878550800710ac83786531d12000c204841d082a106c8349059208e012c23784c707ca16c427b8d3b0f85000e215906f01963f742eb90710bf60fd400188d3a2f622ac42443f58ca63a2402a805900ae3e648fc8ef08007000c16ec65301063a22118c4292179032e00186531d1208c47788057010608c477883f520b241c4215906f0bf61eac8bd80cb117222ac80586c9233618a482385a10b9e3b64263848d20d108c61188f5307ea416403b914105ab194c744814121ad08c63298e8900920fd482c83c9033208c477880770122009c0758f9900b2000c04187ab0d6a10ac83780d9049e468c0a28ff103b64092118c04900060b54118900a85ab194c744805720e210ac83785fb0d92096404187af22f644a4455828f233618a410d90470ba63eec17090728463385c70a823502ce08c446982dd05aa3f141b08f99076e05e40c440cb8ca63a2402b842b20de41c43d586b503b23fc4054c2632345000e1fa9059085641bc83886531d1200040148003005e00c40168fdd208e3d4c2fb84c720d21b1c74f80a91de23f640ec8ff104c6032c8b791a29fb341c4215906f20d21b1c37d8fd788462ab2054c5f7098e024403b80a9046a1bec56140a9815202c274fc3f520b2194c7448031208e00bc7ee85f7098e41a4838848d1de2024403b80d9049e3a7c3298e890062411c0178fdd07ea41642fb84c720d241c4215906f0d8e) (ReplayFast.packedGroup 6 0x8ca34ac2330ca61a6474444f189e2484a047c2330876023a323c0eb21b9140e16a80950006093c1398ff107b718340e2408f8466000c04a808f2016094613881fb204a02543298e89028a45f2047c6531d12411c01883bf0466190c20482d50006183c04a80bd1c260f6c82c869500ea01cc7f88f99032e183444d87ad0f56220486886b5222222243a181c51f6a0fdc812812705f6093c128850303ea1e6c35984411fba112c32390690bc622748ce924f03521c64383808e8d2b411c1ed90590ca63a24018840905aa025434a8fdd0bc61c8c75b809111361eac04a870d0005226e204880f85aa0b72391c7e91f491c3643e80d904e63fc234ad04707b641643298e89006208cc20482d5012a077c0fa82dd1fe240943d5860d08cb1ad48888f63038a496c1fb8f99049e0bbc217c50108dd0f6e217823285ab08cc3298e8900b201747cc920120b108ce04a80030ca63a24119805500b2016c02e8f991fe2416430d82731136203c853423385aa41641ed8f530006186404a80770ca63a2411990a687b70b5482c80030c32025403b919f0ca63a241ed8eb7005611948bd82dc88cb41bc34a90470baa0b5482c80030c32025403b919f1156119234ac6531d120b5482c83db1d6e00ac83780030c32025403b919f04be1084834808322f61c8a1edc003012a097c77883db1fba01340cc83c9012a01dc048802701d63e64001906f0c32467c3298e890062175434a917b11561c32778c423208d3b3607682bc8e1b41bc0018619012a01dc8cf84658c5618b430086bb1fe209cc23242d58ca63a247668029006200b401590471ea63adc386906f0bfe194c74484151d9a00a40189047005a3d4c0158eb71de20fdc45186b505a91c363298e8920de10542ff870c9de3194c744906f082a17fc42988ab0e1b0f6c7ee85f720de3f0c3864ecd8ca63a2483784150bfe0b743d586b522220b541fb449580ea12ca237c17700e642da16ac50107b63f7404a86531d1211bc24a8f9905aa076c812814723d23d4a16ac0951fe21d0c177813921c20b5224ac6531d12051409190250e86076c7f8446f812a01d40398ff11f32048c3a143dba0de175c24a905907b611ba3ffc5d7005e1eb43d590d10d6a21dc0d491a306da083c1ca43db812a01cc7cc80751fe2194c744841500ba0f6a16ac2d51ea511be3298e8920de125482c84150bfe017404a87ff1d6e3a2c7668ff108de1f9c35a91110e860fdc2808123194e3e62766c6531d12017420a8e8b2016025400184b304e6078481281451f32203c4574e8b805e1fa47d847ff8ca6068404a87ff000512560d080950006194c03b84951d6e1ffe0488d3f040a1f1e13980d88d2b194c744853d80b2020a24ad06f0006186404a8077233e194c744802f034212541408fb1041608143f784b322f60c1c04180591f3112560018619012a01dc8cf86531d1200bc80584950fde45ec29e902503c23fc42d2c05b010514f604a80770006186485386531d12051428b8f98892b000c04a900b0c3201dc8cf846f1fe207848128095000601dc2598619214e194c744880f0f8d11be83786531d1200bc43b821f0452086c2eb81a9000602548058271034202f434b8e13037a180410383950d6a228c31486bb07760aa21cac60100b6468c92d82ad072a10ae13388070f6d097e03b88428467145c7e840e182ee04fa061c4e3224d025612f86531d123bc402b80e1208e00c4041917b1156030c04a906f014717543154095812a3fc43298e891de2015c12f80e1208e00c404187ab0d6a030c8db900b03f6028a061c0a304be194c7448ef100ae0384823803101061eb48688881018602547f8859f0c02493c83784dd03ea3f740d482bf021e07ec8058fa502ce3ada051c25f0ca63a24778805701c2411c01880830f561ad43d690d1012a3fc400180a308560bbc92d81c10b3e18041278255046510ae12f86531d123bc402b80e1208e00c404187ad1102030c04a8ff1085611bc2cf860d0c02493c88a905920de137403d91af1d6e116c7ce446f8856030c075846f20b2120e03d8517027511be12f86531d123bc402b80e1208e00c404187ab0d6a02547f881c5049e46dc805911100063f4c87990688857120c8124233a01641bc376842a81474094119825f0ca63a24778805701c2411c01880830f5e44a43d687bb0186000c0af8167030e3adc04680a308a6116c83484c30dde1254805423384be194c7448ef100ae0384823803101061eb48688881018611bc0268fdd0bc6493c11981a888df097c3298e891de2015c07090470062020c3d690d11102030c23781451f3203ac05d853d09ba3f7492782e10bbe41ca237c25f0ca63a24778805701c2411c01880830f561ad43d68881018602547f8810f0d2a13747cc85a5249d097e3298e8901c2411c20d906f083241a400186eb0812444a070c0c3012a3fc43298e891de2015c70980e11d6e231427b906f08de3f74017825b0106102420e8f9f1ec1096e2eb802f0c02015c3d687ab21a21ad443b81a9112e468c92d82ad06da096c12f87c390561ffc116446f812a3fc4061804f118a41bc27b80e11d6e3bc42fb8fa31c86484c229846f20b210248348fd30916214443686dd09611c3683982e109fa06ec1f580af021d0386386906f0186013c3e191f520e6174c04a8ff10c02))))) (q (q (q (ReplayFast.packedGroup 6 0x9c65788fc92af32bc0ae81591fba255c705825901aa33124abcfdd02ba056406f815b02ba26140cd8027078e255a657ccaf1fa232424d0c95509320d241ad82490a9e056c1a8854102ba12041e38027033609dc4c089851fba32bc4d08c90995f088c1138d42930b261412c82551acd26162a785450a82152c6558257198d26060ae815901bd255624c834906b609242a7815b06a215040ae81591b0a31e46c48d2f130208ac24083c7004e066c13b8d4b1fba098c432c0df195d12661a4835b0492153c0ad854102ba056424c8d8518f24214697822b130212041e38027033617044aa8d4b10ca069c6bc87e70c1a01a435a81c5049e037c4c280c5195d2606697822b02b605744c0845d08be35f46ba83c7004e066c2dc904507cd421663c8d850a9e056c2a0815d0332437401384811aea117c48a5069881a103c6c081f718853f666a982551969268663a8c6918e609541128fdc893312641a4835b04923f640ad815d20d208941138c7303322684013506f89163ea24d0c22702ba056c1128c7321ba15042a7848118ea0d6c1a8909104ea31a44d082550cca265a4d0cc7506b60d241a8854104ea31a412a909d134141a61a4835b04923f6424c90690a82153c240909120dd26060ad815d1302260c0135073a0e6117422c8c80a0e7322422f8db8a0df0d6c0ad835102ba056413a8fdd12ae009c4c2895520de26024abc159130e260c4ab906f818a32d422f8c68a0d30d241ad824902b605741e388f9004d41663599047a12209d224cc15b02ba324424c80270332350c111834906b6092447c5045886e10e41024865a17a109c212820489330d241ad82491fb2358c648869702ba05641e383c91b82376401b860d00d212646a182230bc6443443287e68933358c1e48dd900d218341e38dc1006e05740ac84991bf607dc62d840f01061eac432c6b5236e409224ccd6307923764034860d078e370401b835b029e055c1a8840d0baa411486a8853249e4454880913b07ee157422b84cb0b021f244328499017a095413a893b013e25d2822c0690c1a05740ac87fb234a40960e291b519893f660ad815d0336009c1e383c9204a32446e08dd9006e41146a181dd03be316c6fd841b00ba17fc7ec5045844623f2812d00b044a23f2805c3c9078e402c11388fca017056c0ab8c81190a31cc2ed81db03ba077c63e8c2d191a00c420d86d50bfe18a44528881249e13740a3810d18d53fc664a8c910ba20d241ad824918f2056c1a8815d18ea09dc12b8fdd044a31cc0cc90dd004e32041e48c8500d210344684fdd82b605744ba8973004d3f461128c729f8b010c0268c2d18d6051c0ed8c7c9f534244634483f8ade0e1441f4fa7813e059233dc6730cf617327cfc38b0aee385c84e87251ea50fee31f874d07f61ab40e786229f3b1dac32a85508263156c179412d825a04c40134f998afa05442ad87c89ed307441024f5b85c211527acc3c7079611e27abc55708c53d4e33c86710b993bc62f98831242602b6056816e9d6f40c473b840f20913a2637391dc9c8b102c20c8e529c6b15c43988e1787161dda709c4cb09d11e962bb87a4845b0d9c141822c88ab17d40dd427d8a6a1154273427984fa0d3c13c422d841e08b269fc1cb0629303e2f581ba96f315ac84e48e78d4e239c3c048d38e360b4244dc37f2139218645688d9062120d610e82cc90330c1c03c90ac90131ccc172426784ce1f8c404480f8bea17c43bd47c7855a0c7c29bc2d11026206441588350a6e13a23dbc20f050a08b23d2c38b21390b3e19f821d059d1e56320820a88c71124231467d8e661dda33ac67d0cea1732277c38909dd1c660d682e28e1b0ac4173469988aa139234ac5ef2425194e1c485038ad61dda278c81f0fbd13be2b5842a88d31f6443c4465835a0b92225c34d05cd10ce07a82e688571a0484e42ff8f4a126217dc61d22c90bce07d8162858713bc2a8422f858608ba16ec8610fa90b5622885508427084c34542c1809e43ea128c1cb04e908ce5bc8c0f013e2c22110c07b217d05f60be822100d2019c71a422182fa39140328e3882fb016402d805d1ed1049e2f18fa4812b10cc8ea408f8bce17a4822400380060254119808f04be4164093860d1fe207a416041278e32119416e869500060254047825f20b20b5411980bd0ca63a24709817d1f3209448058723058207a47f88083032a0f043d687ab21a21ad4888910d0e8644ec1fb8221043a0bfc17d81270f6e1e6c2258794858302543298e8905aa119434a871905ba094480587231d6e02440d08003040201d43e3417d8e320b7434a8003012a023c12f905905aa08cc05e86971c2601cc38687ad0f56434435a910d035205f41b6900b03ca07ec69f8ff1204a3adc3a181c50582087c179842a82fb000c04a808f04be416438687ab0d6a140c3d690d111021a647a980eb00e61c6423282dd0d2a0b5411986531d12385c70a87231d6e024402380df02fa234c02385e908d213c238cc6991ea60b7404785e30bc2411c41890728e1b119434a880e84a308cc04a825100051a6611991551eb511960018095011e097c82c82330ca63a2420990690dd6444a16ec2330ca63a247ee81f5204a43640018095011e097c82c823303be3fc430681f5204a1a5416a86531d121a64823840f05ba11943d54699918a) (ReplayFast.packedGroup 6 0x1eac86886b50cd2077c63a860d236d19a663985dd098332bc8868c72886f0a3424c802906920d6c1248437098219a44d08b6916fb42446604b6980ba1b542e884150bfe11aa4d0c05d0782089c014808d13422da46de8051009e35046778195034e2dde3f387eb00161ef407b80a096d3103c45d49a18daa174420a85ff22ae3a7a334c0291276089c6ea86d513421fd4406828f049e19a40278ce7130232e48d28d570282051c30d90af1a260c1c6cc46698a9e150424086691b6926862e8854f02b615142a0854b02ba220486881a7237e43746da895588be106c88a493b8c3208c2260c437044e12641a4835b0492153c2a0847f134211748398de900a21b540b581951f621f9c3f59129051e093c4c08cbd00ae2da221bc227051a1264014834906b609242a781570a820d5c21b81a1032a17747d287e70eba130423f893b07820174391840f082636e46fa804f05d633ac1658adf16b6027407b800a9277153c2a0847f0bba3e943f587bd0fce0654113802906920d6c124893b081225545b4c02902ae293c50b88fb08ba41cc04e804f001603dc6754955800e015c052845d12a924ee2ee8fa50fde45ec3f587bd044e1c8c74f8007014a11748398cbd1ba2109412f44c1886e17747d287ef22f60a3424c802902ba0564865893b0e463a7c02e805b197213046ab493b8dd60d243ae822706b6092449d840f16d237240278cfb0ec6051c6d64b698dd615041a4877b16a31b643b78b7c92770d24113835b04920d443b183bd127636624d0c22706920d6c124854f0a8211fc5274955997a097c6e8493b8db20ec45b44437851a089c24c834906b609240ad815d086e24ec86e804d036607d43ae895492f3055c07d8ae092ab15042a784810692055c2a5877b09fe25545ad8ae116ee2dc438d810119f5255622f90731b2a372467186eb05922d8432f8b62927701fc3b1820091bb44548958082916b138c5b84437851a077c21b86a582ba0564260c27301bd10de46e828d044e12640148ca9116a023437586a50f5a1eec052845f1a6a10dc26046a580ae00a4352808291bb077c0f48d309177117c46e48b586920d6c124854f0a8211fc0b588b388ba293a3cbc8b521aa4452381c4e305962d72354c6a900a2011461e46a99896010c69a466988be293a146c35b06a20a3431dd09104f5180e0ad8159028e05046988d01060e04d2146c49906920d6c12486a9195e22ec361828d0c0630f431d893b1a5918ee354828d0c0630f41a4835b0492126445d86c3195e00a40ae81590c7642bc33481e91a621c0c3d7912916aa2552381c0290a9e15142a0854b0d4a020c02e8059237e480468046a5828e05146698d01009e480469a840f1a6d19a601486c3187a18ec1058d41060e340402c86690106106c0a08d35009e334a334c5fb0ba21b0c2a785450a82152c3d7917b225222ac5aa86291952102420a82ed237d18ee2fc86210c2a34dc6a0805d0ba2105423546038c060d241ad824909321aa445d8649195e1b0c2ee81a70fd622cc89486690f0e0a4a301c28d06920d6c12484990d5222ec65785410a8a153c2a588a1005231cc61685dd221a1f9c35a860318ea016c8bb46038c921b0c63985dd0052443486888a50fce0654009801506920d5c4d08c8d0c2a07a463e86a519020efc30187970e0617342f3863b19320b941638b608c07180c3028c9d21e23212352cc7d18e60654009801506920d5c02785e918d60b8c2e682c50e0625e45a886a50f2d26862fd8629083610546408c85009e3efc635814118dd0a361a4835b0492126435488bb195e268463985dd0d8600a40ab8159221a1fac894898118d209648e8828c934315042a78499008a12041a4835b04921aa445d86c3195e05740ac89a1034e1fac45991290cd62d5406a8cb496ab096414749a1808a05740ac8d3508be2d5412c895581aa32a245dccaf1a8a177464a80290a9e15040d387eb0fde1ef486a88bb008a013c62f8cf7134211fc6f8845d12a926860ad815702b2051c0a08da91a46167409a8957865a06324aac54f0a8a15042a5815d02b22d5458b80a5017e23f606f8cc691773254014854f02ae15040ac84811b8a117c5aa8ae1162e44541ef88bb18be010407e8cf69177153c2a285410a96103c20c841b014a37746f88dff017e3f6c66346a986920d6c124854f02b615040ae90dd09021aa46e28c9508be089c52746a98a82153c0ae815b21ba120424c834906b60924361804d008605740ad90dd005206cc35482271176312c67188fd1aa624ee12b860700b60a3c89181c491fb05740ad90dd03b6051c6ca48bb844e055c22f85db0cd62d545708b5b116a095c86a911507be040466b8c3503be106c67746a98d8619240268043185a31ac3548fc518e91aa60ae815904ae181c02d81c50fee22ec35480df18d2125c2468c85028232247868c6e89330d241ad824902b60d440ae849912aa06640d090dd210a009c1e488fd1276089c8058c951902321463a8ff104ee1b0c12b8c8d133a07dc3218c2d081e264a49dc3c90a82153c240835b02ae0d446488e0b1b8237644ab82771ac6095c4cb809f1275255e302803703ba077c62d8dfb081e017404186c91f96466a47ec34906b609244aa815d02b6066447e802692ab12641a4835b0492056c1a8815d12aa26844ab82770336)) (q (ReplayFast.packedGroup 6 0x13dc27a8cdb05963632422c5b90c2a102420892131af2148420246a9886e360436e8d7c899b35f463c854f0a8235d423d841706c61aec34744459afa10dc6c08c79078e0f246ba8d790dba440444088a50bfe105c8cd443798f206ac2a7815b0a82057421b86a9004e0f1c1e48d751af221146be847b08b6102c4ed84451886017443286e5099a3622432c5c50bca0d242a087b90d1521160ae815b086e1aa401381ab0de20f246bc83c71aea17142f2835b06920d442a0835708821d743ac87630eee36446b8868d0486077c8348d4b0622206617b89ba8d5306ac2f2835b069215040cc85c704861aa4378868d0f731d743bb46a986920d6c0cc82430b8e066c21b81ab0bca31e42a783510a8235f43548d7508f6116c34786e51b1209dc4ca86a713d11aa60cc8d2f06920d5c462843b19b6484c27a8d8d05d60b2c48146698e621dda30ac15b02ba47f2266c4890d963d7222ec5bb0d25113668388191a9510de21b8d7518f20d6c1a8844d0c1e18543098d891a9609dc6bc84cd1886010c02084c108b91336034815d02b2103c8508864889b11340d54499835e1a3a22ecd7d221e116c6978cdb06920d5c0ff8d7105c60b1453b4437835601140278437089b11346c487590efa3642226c013002a0d5c2a5864f21c910de66d8c4306b60d440ae81590bf2183c30a86131b12352c13b8d7900b60504683828d0a0245ac17787430ff6214c1fc849710c90a360ad8159026d06ae24c828d1b0a31e40d58d7500a234bc115804f19b601146218029034e1fac3f787bd22f610dc6c0844d1afa117420e80a5000e020a226cd811a5e069c3f7917b188611341ef8d7900ba105404143df9a760f7a226cc4302b605640a08f69026a341a21bc05118f2013c1a4835b049234bc6c2822b19b60d242a083570eba1dec6c682eb05961dbc5b143df8282341a0d5c28d18f2361424c85db08be06ac1158d2f0086310c01483df222a210435a804d19b6010c621815b02b205040a38d071ae245ac09b81db05de145c6a587431af10f7e204841b081e10dc6c041ab8a82153c1e78481051a31e46c2845f09320d241ad82490356010c0268c4319b60f7c0a38d7087bf0f7c66d82d912f22d6a1efccdb079e15042a58d8d09fe22d20d5c5410a9e0f3c240828d18f2361422f85db093200a41a4835b049234bc0d58053089a0f7c16d877b24423632226cc431a5e117c2ed81a70fde082c86a91150812103c21bd0c91af10f7e22f85db02ae043c26e83df10961e840d341ab9a5e055c57080290082336c07d815703561fbc86a843707bd0a3624c834906b609242a78541051a324422684811b82133462d8043195e19a43548703088637b2381c45b149d1aa635484c11bb237b4205848b16d919a6146834906b6092424c844d1b82133462d8043195e15042a78481192219a4421842d149e116c6f64669851a12642668c5b0086350c657844d1b82324470581270fd644a43348dfb0d922d54354d091198919a61468499099a316c0218d43089a370464880292452049c3f790d5233a192e2608dec899b42441468499089a37040148c91099a350c026864b1bf6106c2ea8cc51d3e1eb43d5917b11021ad44559101234a37b46b1887f0bfa17fc70a8dd90a2a10a446c464b9b82192c204840f21923762325cdc1099a350c679864b0f561ad435487031bb219a40ae81590c1a223c8124703a1e2000c0ef81f51ac644fc6d246a980b619a60ef8d628c9705040418d1f00ba48046ec44cd824e1fbc8bd864b1bf613346ec805d081e020a325c1270fde45ec20d8e9f01063b64662805b1c1626041398d62899b049c3f790d522f648a474f919d198a3f6c6f6444d80520144022804f195e350c62d8cf3089a050468f84cd1bf621dc3f386b502b605640a3916b026e36941778517060e37643a18d62899b00a40a08d1f02ae05649008dd900ba020c20981471bda45ac6d2859d12ad113664887ad21a244347d885090bc237ec6d2875f1c1d10de07e8ae085270234052428d86920d6c1248499051a0a4c21b82270a9e1504334844d08fe22cc62944918816313a226c29306920d6c1248499051a19a421b82270052153c0a781570a82056424d86a9079e0efc2ed845f090225fc5708b170b3a42445b98c310afe156c2cb808d1176224c05284090f721ef44218845189e0f7c4d0800b099a20bc325849108991aa61a4835b0492126414682930cd210dc11380290d52312c0ca804f034e10d44218c4f078226848488c31011a1c0a4d0c15d00c6019c61891ff18711c0e5bb8c348cd310dc2a78541008a120433484c182ae05642604669808a089c8398a4e898316740c54437805230b40228043008232046578c73086e32343ae8c6b18e632041a4854106ae152c64c82eb09fe1c0a21bc5db0daa21dc3f790d121aa22943178c890886210c642840d0bfe18a2149c28d093210dc3348c850c32130464689a104620a4a4d0c6d50c3200a40ad815d21ba24ec640841b0ba232243178881114a18a42fe90a70a2a3272260c28d086e19a4642861923610a4e21b8c890db61264014815702b232bc63985dd09821fac89491d1052519a621b828d093200a41a4835b049215048488c6916d23234334840f0826320464480510dd632bc3ae877b16a23262334c02916d2323402e80830f5a) (ReplayFast.packedGroup 6 0x3192183c19906920d441ab854b060e103c6ea860f03be07d43ac90e51aae366418883bd05823792183c19906920d441ab854b1b7a183c0ef81f50eb243946a98d9506220ef46e682c185ee0ec44dc405f83560d6c0ad834902ba0c1c02f82c1098a43741218498898b102442185ad0836105426245ad989e103462542c18356017c32783070812014c1ad815b06920d5c2a5815d0b5a0f1c2f790dd04860b046168c3d18a6088c01a8fb108221fac62787bd0c32097c8c68c310a2a0a4c47c84530b9a0f8c349872b0e250b061a4835b02ba056c18385ad21ba090c02f840900a6056420e8415191245fc0b58dd1032a088c7d8825f231a1f9c65e851711f628bc04680571d9e345a02fc30702b6057402f82c121ba16b62d6841b083a36e22d6cc53082e312a160c05f060e014c2fd815b02ba106c20e84151b7232246f8816b1ba20f1c36482231f621fac894828f04ae356c0cd8fbf004e345c027814119d5017e183840900a606ac02f87a1083610542d68c81190a11b416088b48b5b16b431284448b5b153c2a285410a9646fc2d68ddc8f43017c02985fb985a317c61e85ad8d9217ec2eb8fb121a22294313405f860e1024029815b02ba43743d08c2d18be312c36485fb081a313c3548c3102ba056c0cc83c9004e013461a808d21ba312c01b85d5077e04f478690bf217a319461c85010c42017c0718c3f0c4e0c042d647a182ba056c86e8199083610546da83c9004e01346718f0d0282343a354c35b06a205740ac80df21760bb2183c4c1060d133630c86ae898b24ec6da44998bde1332222d0b1040910de27a83e2860f014c354830719121b8443288bb18e6175c01788b322f622ac31485f90bfa1e8421b430780a61aa418384450dbe21fa222c54f0a8205740ad830721ba11ec0d585f1033213141e48027088a193c24c4603849e2602222c0530d520c1c30186e102ba056c0cc83c9004e013486e897919c605042228d0e8c0705740ad90dd1be236e43648978860f014c3548845060e180c7d88ed90fde23448bd86e112ae37c2301c0530d52211418383c9098a18940ad815d02d61b844d08d450bf60d8c69a842313c6009c102804f0c06334a4d0c05302d61b843548845060e13144ab87ad110244047eb8d34908b00ac2ff805d223e3a2c57044c580a61aa435d84c1098a00ac4d0887f060e17fc422911f15c305ac24584b3a12232a2183c6250a9e15142a0854b237e3a2c76c805b00ae01646ee8d571972344c2598307041521fe01586250a9e056c2a0815d21ba11ec223887f1b6a36e42ff911f13d3122c8488cb490ff00ac4f48dd10bfe017443f49e98332056c0ab815d08b60d8c4ed8aff0bfe009c0d9804d177a03ec67349a18d521304262862513421bfa4bcc3c913d222944408979220205042228d1693d3491c8cd85f90bfa1e8470d49a18d76255c4bfd17b115618b24bcc15b02ba066486e8027009a33ac8808ce292af00ac74f808300b601642228d030d4a328a468c2231f623a2c3f5805700b244a4147824f088a260465144c58d76219445d8c73005e22cc8bd88ab098922ce0418059116522ee43283c902b605740cc8027009a22d6635814111671114637486582b6057464288650bfe017486e8c81006221fe913919a90cb31cc642884580ba3eaa354c4c10d52219431286fe8d5321fc4328c5f00a61b243548c4b185a22cc4228c52916710a48488c5f06b60d44618827b04b22e8243fc8650d5218942608c4f18be312c616854f0a82314c23d844708b61224601487780d2234225ac08d092e12d2432c1ab0c9e30b43548c4b00a61b7c4228c5312761b9c62785ff2336228c35a85ff0d5e037430d824f187e01a40e248458dbe440444088a5233617e42fe85ff18ca313c3d0c515214d1aa6616805302b6057486e8c3d1f623b648688c5f114a05740ad90dd187a175c31691630dc2313c6298421108513362368e88886f32746a48e8b1db2016c02b8e1b1ada1a9466543df80ba0fda10fc64f226504fe1de818880a710dc6c0821f00a606ac1ad83490a8204fc20484cd1886106c20e84151aea35f46bc8051009e11b41218cdb07c613d41ef85bb0eee1a4a266c0451aea105c2608d7c888b056c0ac8517026d04fe21b8d81043e1aa40148c790a9e055c2a0813f008a010c02084c11aea34bc66d8d7d08f6440422d884b0f4206a407d808715fd04fe21b8d81043e1aa40148c79188604fc0418445099a35c2354c5d50bae35d40288d2e899b13343ad8d90899b45ec455844d8bfa18aa222d17b11561eb48688881088a35d42ea91011afa18ac2fd85ff1b1224ec6bc444580a2013c697910719b504fe0ad815900ba016c02c8d791a96341c3108fbf1a76145c09f830d1aea35f46c8845b0bfa4252029c21f005210dc6c081ab02b2173c2f785f10bda35d46978d8d088a310c029841b099a1374927884b0f661e844718d710106016c02c844c899b055c0ac820b240e043a222cd8d1a5e35d41a4854106ae152c0208cdb09fe0bac27182cb14f5087e260821e872b17bc21a822988da0f9a10fc4371b0231e40d5835b02b6053c1a4815d1afa11140138199033616e42e382431a5e352c01a85d70c02133435488450c52229445188ab21a21ad48bd910d035208a410f88650d2a44642118c431af245cc74f839490cb))) (q (q (ReplayFast.packedGroup 6 0x29c229805300be0274014809b03560d6c0ad834902ba30b4627845b189643741218c3d243a088c14540a78356014c02f809d0052026c2a7815b0a8205740538c2d01ee30f486e847b1896068490e86e50332056c0ae86e313e242e20d0cc4f081600dc0ae815918be1b3c2448605096a03e4618886b10d2037c44088b9049e0c2488a40f7814e0d241ad81a1048630b402982230052313c07b828b98be122452840f786920d6c0d0824300a606ac02f809d0052026c2f2864f0dca4874346910f032a0d242a0828b0401029e0d5805300be0274014809b0bca153c1ad815b069215142a0854b02ba03dc2098419190a36d446290dd19ce090c8df8223014e0f646ee864f0dca13121ecc15d02b21b3c5aa828f236a32e2053c02b101a1eec86880a701f6068a07bc053013a017c014809b01ee0f64642463b891232521ecc05d02b605741ec8c7321ba1cac64080830f5a220488a859f20de447a1ecc05d03561794029835b06920684017824301061eb43d587af110244444369193190203e464a864f0dca1a340ca8c751fa63ea207bc05300be0274014809b0356153c1ad83490a8200ac1ec81a1031a090c07b847b1b6a48741f0d1731b8903de07b83d906920d6c0d08243149e0f1c1a4835b0342090c029809d00be00a404d815b02ba0f84013897b0c861b8c4c444b38bc237821f0c34906b6068412183e114990f66029809d00be00a404d81ab0a9e0d6c1a485450a82152c1ec8243237e12c602e802b0bca45cc0418d450f56193c372921d222212ca1ecc0f70056014c04e81ab00be00a404d854f02b615040ae90dd08f612c40ef8d5700b6020c3d687ab0f761ad4149917707b112c602e854f013a15040ae815b21ba11ec07b802b00a6017c014809b0356020c8b987ad0f760a4c1ecc1df0332056c0ae83d9243a06bc013864513b50f662a7835b0a8a0d442a0854b02ba056413b88fc81f31b3c24484b081ef03e43d591110d6a1eb40298223043602740d5805f0052026c2f280f707b245cc31d8d450c9e1b9490e84b38d1a443c0ca8d2d1fa612ca0cac3c7069215040ca91328c7745cc440821b0056153c0ad85450a82152c0ae90dd08f648746e291150b3e447c2459091198d0f66111821b0a9e056c2a0815d1a6e437423d921d1bba45dc0ef8d5681ef014c04e805f005203dc04d40f980a6088c04e805f0052026c76880f780ba016c6ab81df1a6d026e2a7815b02ae15040ae8c8d18ae37a46ea802b08260f0402e80f70c76088c6a0819921ba11ec2238dbd15fe27644ed809b004e013467780f90f5a020a07cc8810f3603e41ec463b991a315c6f48dd501ee0174209802b01061eb43dd829316f903de02e84130056056c0ae815908b636f486e8d410446020c39187af0b3e44a488f848b094248b4660402980be03dc8dd8c57005205740ad83c90336009c0278cef02823efc68d402980a6017c04e91bb18ae03dc6de815d02b60f240cd8027005232346f4818d1a82013467781db028e36820c6c4190319180e3928712888b013c675443799d6051c6ce40f7a37603da0cac7250eed06360939099233903de04e805f00a6056c0ae8c8d18ae37a46af87a100b600ac22d841901061eb43d588810d6a44542cf888f038a180c660409d80be014c0c686a5191a37fc62b802b013a03dc21b8d5f00b645dc3fa87fb21a245ec04184090d5233040ca8615009e01346de81271a8110de1e4815b02ba066c3108027009e01346de8d41024e1fbc8bd8b7d032b467c74f40f7813a1a940ad815d085203dc86e844481ef014c02f86a518ae02740c684290d5232346608dff19de36f407b90b11abd03de1df808d00ae00ac0cb91770fea1e6c78680e31a35027602f86a5031a0d6c1a88dd50c76017c3528c57031a37fc646805302ba05643f5819b013a36f42078194813b014c64681ab06b6056c1a4815d078e17bc86e846d004e090c02780f70139065625a80df198103de21a8436813b33bc6a08223032a01741e0802b0692055c1ab8e0305d617841658fa516b62b7c07b87e7013a002a3f5c18d00be1a946ff860518ae01740298c8d0056056c0ae8d5f04ae07143fd917b0106103c3d0cdbd21ba0812395c02b00623202352c1ab0c8a1bc4889428985121a945258285153d1a96141828714ad0a265238a6d0512297a2fdc5e30e4516b619582e685171d7c3bb418d831a0a2c0d5864f0dce1794262c68d09330d242a087b8860f00bc0158c72851706ac0c6849900be014c6468c571b7a00ac1458d41024e178c3f7917b060e1c8c74f805b19821a946af43078812103c4218dd48517315c3278307098a17e430c861b1fce357c04187ab21220a2a262c64f0dce1aba146c04d1eb50a2e35a888f198106360d5805f00a60d6c1a48243098a16b4646821b0c9e0c1c015893b1baa01740c685f90c2a013467781410106346c3d5828d222214041ef418d927637540c6805d0056020c2fd87af049e44a4145418d82ae05641d7859d031917ee37386b08b5b06ac1a4835b0486077c373864f0c1e0d6c1a89058898b014c02f81ab0c9e0d241ad8243060e315c30781990c9e0d441ab854b08821d643b181df18ca311c18890e5103230fa183c15d02b643740cc834906a20d5c2a5840910860c1c62b860f03be07d43ac90e5187e311c18883bd0582) (ReplayFast.packedGroup 6 0x2641a4824b0319023e2f483c701c6316c24d854f0a82026423f854506ae152c2048413011e0f9c7518dd911420034009861321e213d4871418d8936153c2a0809908fe055c21d80a0824b038c62d802b083206348ce8d85109607943d985a51ac5038e005828b1989021e20b83628017126c2a78541013211fc0ad815d0016316c071848d0916382c6ec83c90c3201c409290bd1b82116c0438911004d04960388045022a109c2dc83e681c7002c62d849b0a9e150404c847f06b60d240ab80e31b8208a4125843d0ff9044e2088dfa81c7116c558400b8936153c2a0809908fe0d6c1a481570016038c003824900fa0c246ec40e38016015c0718e0b03b207946a182331bf5038e0718da5001600ac04c815b02ae023c0ec81e51d3e350c6fd87ad0bae220486881a9233a238c88382bf1b82383c679804f09fa044a071c1e10017358c02b808d01320494705808f1d3e44c4005408f8936153c2a0847f0812104c20e84191bb237ec6e085e91d763a8c00685212319002e04680571ac60f8468f819700563a7c3d687ab11024344888800b1fa609546ec8d8507b2496c8b385a91bf61e6c07181fb19e6369404781f11a85023e24d854f0a82026423f919d11c63704047804f1d750f6601582f51b4a07ec6fd81ed1a861b741ec43e19ac600ac02b84011d3e1eb43d5888122223f4c6ec84370d6a496c17783e0886f167c300860b1bf63854456842521b63702200c413083a37649008dfa87c31eac888815b02b23f4c6ec807b026904961318607091a41d2005c19724661ad40e281c1018e16a4092800a87b3107430088488613122c11441758b1605d2183c5d10c510a2e0359090846710742eb85128453288c528809f156107a62088fae8347055c0ac818883431d843bb4195882645ca09fcd1f01ef05146d240df84ae48bc8bb409d838a093c06d400782ae05640c5859d000d026e1d889c680bf125c4cd40298bde011421c8228800f001c014834902ae0d440ac81e7027d00a6848802880a7109c12f402986920d6c06f82430052001c02981ab06a209d407b805f130a026c04e8223032a3ec43f790d5034244047ec41a191f204520caccc104aa357a04ecd2d04aa32a204dc64f23ad017e02980f706a20d6c13a809b0692037c121800702ae017c2e089731272088c04f8d37132a137c887405f80520d441ad82750136001c2a7815b0a82057408a847b00be0274013411582b605741e38045004d03de1a8835b04ea026c014800700a6321463a8c6904aa0f240ad815d013a23fc013409d8a9e1504022847b14c6299424e808714c1026e014805306b60d448488275013631d4634848b225d026e1a8835b212209d42a7809b0692037c1218029000e014c0d58541013a045423d80f7032a088c38141959a5a1004654860d0916023412a9210822b0d441ad8275013a056c0ae8045004e10f44bd89dd0446122c654409d82b6057420580f7008a185401385c7013a473c4c289731332088c86340f79a6a32d46a98223091609545ab40a19546287c04f8a4c813b0d241ab840908221a546a084f509ee088c7018cef05d60b2c4bb409ba12217141a4835b01be090c0d585b70a9e15041e3847b0d1e1aec014805306a209d404d809d130a487405040df8052001c02981ab0a9e0d6c0ad83510a8205740cc90dd008611ec30a802700be424413a809b013a261435886bb0dca02860508d5f1956354c208848b00c63d72050c60d04aa32d42058363198102764cb899b08b6122c65a409b98ea31a424582551335017e1e48c851b6a116c48a4029a122356c644800700a60d6c0ad834906a2057413a8cbd04aa240447f80270086090c0b58223148d001e029835b06a205740ac809d0052001c6e880a11be2017c13b8d5b01be095c65e849714c9017e04e800718a600a46e8805d0342014c644805f0136056c0ae819b01ee05ac0f48d9d086e045401383c71b72103c2fd411580ba0454027840f1b71045611180830e461eb42f190d11b72142422240f780a6027402f802903be026a053cceb0282345a050c1ab0c9e014c02f809d0052026c372860f0d660d6c1a890470356014c02f809d0052026c1ad83490142077c12140a18dca193c2f2921d0d1a0654887400781ee06840538029022a001c050845b20de3212050c9e91b69001e05380f703420454250849d00a60274229805f0052026c0d5854f06b6056c1a4854506a215042a5815d02b20f1c86e8243243a08cc14591bf1bba088c1ec848d101a204465c87bb21a245ec06f81a3010609dc003819b0142009c07d804f19cd0a2e2a785450a82152c0ae815900ba12242458d45198e088c06f8083049e4902119c63b190906860ad815d060e4374395411581ee00a40d08c850826014c04e80a708a606ac02f809b0bca0d242a0911f0bf218143068609192a31d464e864f0dca066c345891902290686029805f013a00a404d80a708b6068411980f71b6a104c0d58ac30dca0f82119c6e300a5068607b802b00a60274053845300be00a404d81ab06b6056c1a4815702ba4374121921d034208cc36784ab1a8a377402e911f0b3e1c8a0d0c453243a05740ad90dd0bca153c2a285410a9606848df8ddd04460f64406864321a20f8c7d284f5096506860ae815b21ba104c0d08223096106863218b6c81ef)) (q (ReplayFast.packedGroup 6 0x1d440998312901b047c18247ff8b16440a337d1370e410ace15982e48cdb1a041b145a18cde168433647eb8e7e1a5c3c047378e6612ca395c7370e551fa634087a48fcf19fc38447bb8c821be2354c19f0d511e861a682e283730e040dc873705c91a9605786a48e07190415181ad040504160698702815b0414056422d845a1d5640087d48e5706d4174410382060414013472387064542387c355068e0b92381c0d1004d1ace15a8712810b021406146b1941a283c2e646ab890210d423f46a98566009a133cc230736099a352c57502dd033e84480cf06c11a2631f86fe8c970ad41b0463ba0f60eca30ac04b07d5182600f813a8bf71c3c2e645c7825216140b945ad8a8e11e22d4c74b0e9e17322a7c0f505560b9a129c2b104a5152e0d6820a8a8b1aac35685cc87c30e8c1f04229882208a2183c601060d09f6298827c859f0db416744078822101a2a0c5ff1ebd144e2068e9c820f1ce408344258be61092226c5d3089908ce2f082328a13127c7ab42f386de0bca232c38108c913f603992248153016c054415580c246da074c15501d1137e1b9847286c70e141b1435b86ee0d6a1edc06907b5030e01d80c2898b013c721413d879204f225bc06711150a2e2f8828a896b0dfc5bc44b38aee385a0b4c43f02d112c603e88d8890b01447dd44738aca3e9a222c5650b463e9a083c2b1020e16b221dc55f01fa0ddc0b144398396456a21bc74b0e9e19ea212c3e30aea3bc2210cbff02e510062c2812102e50f8614f9087077909461d3825087b311242ae853886c71ccc3ba435b8ace0592184c6890e110a3e2ca81908517012411f81ba84db119c239855084b717b410f424b80b6468a122c06d21c108ce16581a8845301a420341e183da0b9a0d5c46d0d15063630b86b8827f01a409f415d80d222fa0a7c6e5219904fe3068d3c824b049420784191ba104966da84131b71045607f80fd1435044e35a911121ea1d0a07bc02b083a038e4bf808281ab175488a40cd849e1ae204ec421011f11b43fe40858f3e48da005c64b02b605740058c9101aa331404e83c70096033407b8dd90916023c04280e3004e27740fe811281c7033404780e303fa37ea071c0cd00da347c0378d63011e035466280f71bb2122c208921503f23692042c0cd013a038c042811481c7035466280f71bb2122c48b408f8936002c648808f06b60d2407140f7813a002c648804b019a109c0388615217903360058c91013a012c1e380d5198a023c6a1814f18b600bc02b812501ee358c0668da5031a020c3d687ab04b6434435a8dfb11c644fc70787551c2903360668c5b0356107409f41ab813a0f1c0058c910096049407b8d6318b6033406a8cc500ae023c6a1802f029e020c12d813f83f637ea092cc5b1bb2104c06a8cc5091603340478d43005e447c2ff860d1bf607946b140cd98b604fc0ae800b19220274025815706b6023c1a482450172114c6a18d8501aa331402b802f078e053c1a880830f5a1eac3d790d10d6a44a443680cd1bb21b8c25b80f71ac609d48d291b704aa37ec2cf81c105220a3c21281a9055a0d9c1c6821d15ce20ac2ad87cf02c903de0ad815d033601f401340cd811e350c0178d8501aa331402b80830f5e21b40ae800b19220274025815706b60d2412280b908a6122c066409d893615042a784791b820354662808f1a86002c648809d228a086c01f8c5b0832015c2f1803d0fd2443206ac0d5212201d46b180f71b0a0564092827101b504966ec860d00d242440358c5b08260564705848921a6036a06ac00b1922126c07b8d85013a05740ac8077052a035207bc08f0016324424d835b06920a04071c245013b153c0ab854102ba02dc058804b08f1023e0058c910936153c0ad854102ba012407181ab1bb203dc6b1800b19220d6c1a8808f198a122c04e8d8504ea44ba04ec04902ae057411a80b0811f01ac62d808f01ee358c0d58dd90c1a0154092800b192205640f087ab0d6a02720f0c055010600b48d48cf28357015409280f71ac6002c64880490936153c0ab854102ba01c403b807b18b6331468f81ab1b8211e401880b9046a361412a8485010637ec3d586b503820bd40fa8da4835701ec03b807118b601546628d1f024a03dc6b1800b192201240d58dfb028a36940f68d8504aa225c37087f70ff644a48bd828f0106086c0168fbb05ae33ca0d5cd1f198a358c1ad835106ae10940f881f51b0a09d46d2830f04aa0bd45c54125824a063662d813f883a10642008dfb1b82347c462813e824b04940388dd9082207dc6fd412580163244024819902b6057486e8027079237042058dd881ef0494037807918b603dc68f408f8016324424d854f00921504047413f828233ca07bc1db01ed04960058c9102ba012424d85410a9e056c071d0dd011f11e48a2400b8132002c662808f027e04946b1408f811e038c62d849b0a9e150404c847f081210643fe8dc0827f023c0718c5b0016331404c818d1bf604fc0f881aa827f01cc0fa813e831b038c62d802b00b6020c3d591110d6a1eb4440808f001633140ad815d0c02440492d8dc121ba01dc0398dd921ea347a047c0e318b600ac005814f1a86023c6fd841d0bae06346b1805b0a26020c74587fe831b002c6628099024b05740ac8075035609b406a408f9a8604946e0808f06b6) (q (ReplayFast.packedGroup 6 0x17d46fe8e050e0a31bc70080cd1ac20bdc305807103861fe44438fc90e8d31be12b864918dd359e6b082f706ba0d4c30c82771c02095c2188b8a884f0f246b08da30ed60d742a6876906be150c1a9853f06b206642fb842718be173470483110c320bdc13b8e0104ae2e2a412c8251f8638426b1c6df0c59357e2ff86011ab1356e31686bb01b904fe12b813e9aaf444435a91a51ad23f346ac4d539bae36fc2078c589a9717542e98dca9a93460c8d24d45866a1cd26a1cd4315b2199455c4d438cc6198455d4d418baa10348b149738c0218aa042c2c9010924e62c5839d18461a9c3f189388fef03f44bd88b88fdf03144b9467d870a15ac33e47bf823e440c18f89808f7b00c42ed924e852700d411182930f7a1efc2cf87ef1f491ef60aa82930f7a1fda3cbc60d227119ae22f80370f2e19aa69ec16b203e34de1658f289a6b2ab42548ab89a5f0de465583bc9a4712bc5514a0f8032283a68fc34f0779343e0b08d0790ce165a67dc37f0ee933de2aa85792392384a679c56d02dd33be41e91cb02e533ae17991cb0801328e1bf87e689a7156c2aa8a251946134c5158c750f222872673c61322c9134e2ad8ca30aaa28942698ce38cfe1cc234fc0c50d3d2286291818a8e070a944504687866e1c0a0f4c06303d113661c48686820f0e0c0834233807208ca098c36f02610aee15d84d8805f00bc0b5430b80d20c2a653c073194d336e31a90e4888b0dcc222486180f62182669c2e510620b8a665c3430625331627a82e699830e442004cbd80f2456265cc3ad06c132d600b800d016132be31085cc8c2b11dc30a4cab869a0d0c1724ca9803e004405a40ef81de04323bdc5770ef5328e2ac855b1459134e2ad855714410ad615a84d2993b2454254890e962b155c2aa8bea8be71ff41f18f610be60ba243bc5d510ed2c1e2f492128d53156c2ab85551605040e1c186a905ce0b940cc81028aeb15d423c472d962a137c56d445d8b621172279c5590ab6155c58344d38e5a134a161c4f3058532662f783e28c2b17bc30a47db8fb605ca64ac4050b7a136a60ac5590aae2fba5b4c02b16d11c9e2ac85570aaa3052304c0170c110d6e393835a8e6315bc3984473813e198c239483582a2040441a85c6989f0ab4627432d86fa0cb2406c397101932462e680150375093619881cb049a0942646c5f103751cae19b872a991300fc8a34c85801e003406b45fba0fe17ec2a846878d0e1cbc3ba4129872e04a2352c3870d49320634b8995873226521bbc71506ed31f63a8813698f30ab41bb4c7586fe0cfa5afc36506ce2d7a639c2b7087131be0cb923d038531ae2f0910c98d303fc1684c658a4a12fa62fc61d222d316e021910a98af03fc70946698b6219a2406c7df103e2032627c20f06da1ed2623c08908861bfa406c2ad063e2032621c5bd232910e61988438987f0c7c1684c3d801e3b2a055c0ab02dd30d6198831086ef0dbc1bb85c69863007c00c80d8985b113c2a84305863e0c12601d09705e5075e15681d6859b0dbc07d82cd05e5234e1b785c7212e234a5ffc2b90621136626c87129017202c1004bbd8a5202225bec01f01652de61bd8b50932b160c4ca430987120c225bbc1990336080a334c5b30d710cfe2b78668837b0cfc15581bc86ef04041bb4b7385420dec57f4b6d8cfe1dca5abc37f15fd1a162b9868484cb080c132820896ab0dfc5a8c3a305362b7a384c37f0eed1a16342872f0ee503262b987090eee19dc34280c895ff0e84196c32d07792b9e0e883148f6f184c2e64755868a0c4a398c7310ee511ce3db875508e52b861538adf86720ef21aac25106aa10e24bdc97b0fa520d63e787d31056205c41a4265808611520dec311037a09921f0c1cb049a34fc0bb8250843b08741a0430386061e040de869707c1298e38a876494a30ae439384d284d709ac12648d38202234a43fc56705e5171e1b785610202058a278c3970b8d0b363e98817059904a60948585060a13c40b94735853e42aa1bbd09705a10d6e39a85cc85d7159c1bb887f06b507860f082ea945f186c3574a0f801a0432506c2e7009a0b924f4c017001a02d24f1c3a3213527760108015016127662c5839f02e505d61cf817488671ce421949b998c61dbc62e49a1816a05ba4cdc5ed0d19234631888d0933317c43464997839e09e24cac7450f0104be2dd868c825704bc09580268c971da43254989870a19f2056c575070602b24c2c4d70aa126063ef897b8f9a052a408c3a910211c8e39c872289f705ec27d49798c821d924bbc07b027525ce107869e92af1a5c37f48e78b0e239a49cc8e90f0124061e884e50a6a118247ec203041601bc85748df877a0e940c5469f8d3e099a46cc6410e0121fe3ec887e8bcf17b42f386f691a3187c3b248bf899610862c284209173158445c48bb8ac20da445cc0fd02c521261c082a106660ef40d6833305420e041a6834f074a2122169c767070215dc25987a505b60b4c922816e916b03f470948b38b7e1714357486590ca1d92450c6810df120f61bb883c8e933b7417c8ec289ab13543a487290d65225e2068e6a911f0ccc1de488b85620c3a43fc8df0ee121ae1aa8242812f05dc04b486980da04ea432c73f0f0121261718fa121052116204862a880701bc201484380820ba240dc1d10621206640d87ca9023) (ReplayFast.packedGroup 6 0x13dc0148d9b084e3452014c7f3048a13dc8c384110052185c1488d7319ba050c68442919abe3ef41488d511b5610b48bb4291852234140a18cd8852301a44448d0922ee3492122cd5f048a10346888d551b2e35dc08486b511461d5c6a58fb6848b357c38b41c180a600ec000840903e607bc0ee85430a9207046af851d0522091417c84430e2f366c6bd8d591a2a36dc08485d51f79110e204840d1a2235546cb810905ea14142ce87f9028614b44438ce50e8e13e43828dca85f3379c2068dce8523150c2a4851d00860d2c1ac85f701ce0f9c8c384dd09ee0b9c0dd86a5052236cc695814319fd0a461a5835905ce0d4c18782911aa234346cd8ce1060214145d880fb15f50a466af82911a0a356466c8d6b05f214141648bb085230bdc1488d2719a234542e982c90e0a232c3a1429182121fe444382910a0a109e0a18ce885230bdc3b3814317ce2ec43a3871719f909562fb84c4848b091420884171b6d09166e9840d1b7500a62e885d31a9637dc0148e108077000401d81f703de360c0f98da3076207dc0ee8d6103e6368c68e82f506a60d740f78043000210241ac830f230209d46c18cc304aa0d2c1de8b888383000403884091f3503363b58d7880a7000401dc40918b500060fb80010076014c6eb403b800207dc21386b503e6368c0ee8d6103de360c01d8d1d222201a430683db0e861e5c8bb8155049e0bbc1228501232e3802029c00103ee109c35a81f31b4607746b081ef1b0600ec68e876900a6330c12a806102aa070489f85f905de1ec4704405383ee07740f781f30002360c21386b51b46358401d8d1d21fa0a4201dc76b00ca3d8c17a91770bf207040668e008003109c88886b503e607bc0ee835306b235b4000830f0076469430080531a1a32942218d2b05ee1d0c0e18d1504ae10c412f8d2488871fcc68a806907b61e5c8bb824f0a02465c69240538c021dac0328f63230a07148bb8dab1b66093c0c6403b83ba0d641a981f300020c3c0f784271ada444402187691a0a00ec6af8d5900ce12dc1fb913b1ade14043a986171aae35a4656848900d63b046ae403b808601c42188088800307740f781f3084e35b46b188a5110200042fc860100a6357a000c1dd03de07cc2138d6d0d6a1da4000803b234a071492d824f05de09142218a5d8c3a1ec628d87528887444435a917724b60bbc0e2824f234a15343b485430a7e152422187530c2e22f466344438a020fdc45e8cba848b0bbc0f98245087b22f46594245884e1ad489f88bd199900ee00081dd03de07cc2138d6d22220d4c1ac8d711ab20fdc2808245087a0c4401d443d8ed60d741a98617177a1ae2122cd570f6232b201dc1dd048a33640f981ef084e35b46b188a51102010c3048c5b087a110c6aa8d5d0076440431780d518ee3594229823f0169088628b822080a70d641a981dd03e61fcc18883c90ed61da40cc8d670b9a35542fa8d6b0186336428b82448003014c3f9805303ba07bc0f984271ada1ad43b5800100d229746ba8d7d04ae06346ef4d7d83860bbc45e4d7586ba1da41a9824f04ee070c30b81bf85de14643a9400183ba07cc029800103de109c6b68d63114a22041ae8353037e09dc30b8d671aaa035430b8d671aaa35640318cad00da1dac3b4819902ee450406b86af18ee00842a2845f0be235920dfcd5900c6433c656405383ba07bc0f984271ada1ad402981bf14ba35640318cac94bb46940348cba837f0d641a981be885b366c0348d5080a7014c148c35906a607740f981bf86221fc2029c05303ba07bc0f984271ada358c45391290d6a010c1ae835304ea06fc14891a5199a0bdc65942919aa20a446ae842d22150a463708321052106fe0df8d7480a70d641a981dd03e60c4400081ef084e35b435a876b06ba014c13a8a5d1aea469412b8d79199135d63b58cad04b235e46b4405387920d641a981dd03e60c440f784271ada358c45288810d6a1dac1ae8769033235d40e188bd04ee186412f80530b9a10b46aa85f11aba18bc6b24d798c321ae26bac24f06b20d4c0ee81f3062222f26b6c6b51a9a35cc0848d091ada364c17b87431af635c62188fc69adb1ad46b981091a121ad43f985191af60f6c3a1824f05de465c6c5815d194e32c2213c1ef03ba07dc45184271b0635343008fc31b1e18ac2ea91871aed21063638d7b0c32362a213c8a303e607740fb804306a60d646b18da31ac2109c6eb806910821cfc44682f7227e0c4468e91490ff6214c3cb8501027205dc661848b1bd6110c88548a98ed61da40cc8d670b9a36fc2fa80c31c0921060fb81dd03de07cc4518d631ac2109c6eb860d00d206647048d6d038a1fec42987970a0222a430b8d67108235c2454cd611b460d741a9835904ee38040ae88a9198637ac06d8177061e347417a8443171535c63b5876906a60d643a985cd061e368c1ae834b06a60ef41d88991177b1ec413a484183ee07740f988a31ac636fc6b08841084e375c30680691ada07143fd88530f2e140470480430ed20d4c1ac85b10bea06d43a98e05061e030c0368cf101d62ef40884d6d83ee38240ee8d610ed6093c12b818d1c01359e3b5876903320f1c2fb85cc884f07dc21387f31c11109e0fb81dd03de07cc2138dbf077e0f246b08da30ed61da41a9835903321cfc30582f70622359c2e685cf0be2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11dc6e980f7190d038e01580e282fb04fc01d80010c4a08241a5835904aa108c07384f503c2121411b8052827f00a409f807b052104fe2e8803b0002189410480a31ace17e46ac813f1bce05f445288b11ace185c6ef86490eae378c3b7866708a61ff42948fa282fb359c2fc85d1027e379c30b825d1bbd04fe8c191de8147359c35d82c1014635646ed805b0ba21af46ef86171bce230420480e709ee051c67440a39ace186405182550227051c67c40a38d7a0954029c14719e900ee014800106a60d640cc8c491aa2016c0298d971ace044c6cd803b0c26186418882091b4636ac0be8d670c3236ac3098da30bf2016c051813e8523145c21190be827f359c30c8dab0c26368c2fc862d083a367c04e825d1b4d044e0298d971ace044c6d186110c1e36cc3be8daa8227014c6cb8d670bf200046248d5100b600a43128415041204fc0898d9f0c5a228c45586b5222245ec0e28fd3049e32cc03991e11da231fa089c4150ed61d9c08983071b4e08dc37989988227105402d88a30d6a44440e283f7049e14048798dab02ba329c65940539aa200040298d9b022608246d185d500023124207860d0062016c235813f8d760b043688da68227000462480531b36103c6a8835d06a606640f885eb1ae6044c31986370c1e09dc6d58257027e1a6c5d041139ae635443b5835d0ed20d4c2e6811304ee36ac12b813f13261a6c321899c8227190445940538ed61da40cc83c900a6368c2f587b680a735440cc80290002312402d803b1b66182c1ac835306220f24312841b0412014c30c8dab0226466c0bec6bb0d7a0b046d3411380b6028e45186b5038a02a4127843c80a717543058001189200c41df805b032e1dac3b481990b9a17c42fa8da71b5e0a4438288a51146227444086b50c9218bc0e28dab1b3e093c410403b87921dac2a6876906be150c29f88ad0a36187462f84090ea6173c31e82ef038e368a014c0010ed20d4c1ac830f005207c40298c491aa2368c6868601007636cc22184cd1b2e028c089817d1b35044e300805b022513360008c4903e2368c221860100b61dac2a6835f0a8614fc0cc83c70bee317c6cd84cd0227044c45144cd9ace185c6d5854303320f1c29f876b0a9a0d7c2fb8c5f1b3601440008c4903e2368c22184cd0eae36ba266c6010ba608a43148d9f0d7a0e546d34443883610546cb8d9b0c3a359a01dc00100a631246a88d0d005207c46d1834b06b2461435a88a30076110c204841b082a365c6cd8255090a33140734443889a36bc146814119c10a462ea8245883618aa01dc02903e2014c6d18d511a1a461435a88a30c02000462482a3046e369c01d84151b36091412e8daa807717446a88d0d230a1ad4451873f0c0200ec31482450d7a36aa0e0c02b0ba22552029c02903e2014c0e0842700a61df4029802903820a44266844300b6235420e81451a4a1bbc68c44cd88860b0426685d10a3b051469044cd8bfa189c45186b5099a477c28e8d68899b0a4402d88c0888717f435d82c1088635946828d690ba2147431588a3222212dc266451d882a13361228d5888871aec16085fd00b644fc35a88a3028a34946909199082a091468a42c18ed61d9c16042458ed613320e0c1f1000231646208c3b0382110c2168c610c323144122888c8887461435a88a300ca180400088d50c4e10242ea85d3189a318c27a80e6885b1dac3b386bb0d7a3174160c237133107068c286b511461804000876b0ed206646b38c4d0baa35043138c510d760f242e685f118ba1af43578c6080a700a40f8835906a60c3c000876900a60704633817d8c3a05f20e0c291058218740e042c180b60f243b587690332359c2e685cf0582109c0be8ed51a55109e0a28d1c85831da4160817d1c110b063b4841b1b9e05f628a875280a700a40f8835906a60c3c00080531ace05f46a982c105f3105420d8db6858300041228c5082fb05f416082f918b2310462682f50baa071a17cc14505831da468e8d2b1a2a34446af87530a020fdc8c88d4080a700040298c410523051468240538002014c30b8c67038305146954053800205f401481f106b20d4c187805305ea30ec6148d1d1a2a349420a81c1114a228c44091110f2e46ac2c08489091e34641488d110582051c27b8cd0858310d40734291882a1754018924f222a132c83e855d2499098607384f719e10916204800118b230ec2068143189a30dc27b80e680a717e492d86b5114616c40f880010ed61d9c12281c100a60a5414e868d028a31646308c5d04bb174435e8626848b000468a814518a1014e2fc925b0d6a228c0f882810002070402986bb048a051462c8d410822189c6268c550ba201441ca8c5c848b00043168244838330ec68e8d25082a43ba029c0530382051463041c184c6097413081c0848b051462c41c18d3a239c5ef40538ece2e443c18b9280530004104863503320d641a9830f000208242f587590ed61da41a585430a92359c2e683c90a3a1d7432283bd0052014c0e082451b360b046bd4245848a103c6888d971b9614144484245989230ec17b8505137d07066338de7081e373a029cc411ab2103c6aa403b9aa234346cd888d1b6500a62a18549079214741ac8353061e26ec4f087451b6635bc17a8d2a800307740f781f3000200ec02981c108121fcc1228d6701ce) (ReplayFast.packedGroup 6 0x1441e38199047e3b6c02d8d831bd6104c11d8cc300e6024401380eb19e200b404187ab0d6a1c048ba81c48077086c6b3805b1b061864700803b191e08fc6fe86c301bd00ee6b386191c02086c02d8d8306ba0d2c04c824901be02743678dea805300041a98359005200ec02980e9011608246b080850622028c6eb817d01d6120a051c03b00a6022c6b080e90052000410480851c12477c3fd917b00b60fb40518dbf006203da051c08b00a603a4014803b000208246b0808507da359c311813f01460a5406e413f8546028e3b2828d02f9021609f8dbf010a10240514085827e36fc6b386171c02150c04281990a7e1dac2a6835f078e317c6eb874d0b5205740bec14719e105760ae8cc301c301cc07580e0827f1d5c00083cf02fa00c4042876b0a9a14fc3b3813f1bfa08dc16086e90d260a743798e0108f6429489e8cc282fb10244568d52827f38142ef808506960d6409f817d057e0b9c0758195191e06fc11c87bc837f211c46391af09ba17620cac03108be445442587b31d3e330c28c84fc82fb196470283cf0a9a14fc2a481bb009a012467884ff191e120416484e308be2f0a09fc031046a0a54647845f222a212c3d98e9f19861464457408580b600043b485b10be217d40db85f7036a37f47028dbf010a375c6a9860d027e06fc92d40859b7e381402d8769115a146c204875305de04fc92d85a7010a33c40758529022104fe3fa888101861ef4678811389ba454a07bc001010610246a980a3828e0982045c635033217ac03080e900761dac3b483530ece0d646b385cd014635643ac83111bce0bdc04540a38146103c3b386410c8a27943c189e68147028c3ac8dce8147028c6aa40e980a600ec000819918b217ac31a876b0ed21734074875918cd026e1de809a81d33104051c35306b21cfc17b83110ece022e4e286410f062702030c76b0ed20f243db4053807600a4000835306b2189410480530146310462686010baa022c62880e900c230cc87e831118ce0bdc07b89730c4e1024216825f18c103de30088a30d6a070c127851708dd03a6000808b18a218043b480e911461ad489f925b18ce0bbc52e40e98002022c628807b0baa180428b80e918ce23043138409085a463463040e9908a22b2045c0011a82175420680691182319c1df8601032e309408b88a5114622ac44086b52222071492d83f72356093c17782f10a0216048cb8c6102ba123c3518c33113a01cc8f0887d099e30bc04580370f3a493c88a855d07b2216407480c30e0d028e02980010c4a082401d80290146017420a80f70062489c6a040f7882a01742ff8d5501ee373c09f81130c5904fe20a805d0bfe228c35a9111038a496c1fb824f05de14048cb8dc702ba11bc65b40f7a3be449409f40a380a600043128209007600a40cc80f71aaa36dc02d80a323be1ad4451813f083a3c346dd413f8c022354089d1990d760b046e140a39b6e1da46e780a30a36187445685cf0ea6102417781c681ef00ec01485d5083603dc089813f1102229431589731abe43f46b7413f805200ec07b8113083605f409f81951ad6030c66c4195883617543b4805b038e0bbc0a38a5d19d105f62ea80310836445422991db09ba00a401d80f702261dac3b3804d01d605f402d81c705de044408681b5035a1a4c2418ddb02ce0704643417d81d601343b5854d06be150c29f81991ab235bc1e48c5f036a0442089c41b0baa0d4c1ac873f0bfa0c4431588a51146220435a91df1ab235ac03d80c319b2145c87040f7883617543b487670bea03dc2fe862b114a228c44086b523b6477c26e811281ef17d420d85d50ed615343b4835f0a8614fc3b3819901ee0f242e68c5f0bf218ac452888123b604fc26e82e10e7903de3ab8de681471dac2a6835f0a8614fc6e78db70792317a029c0a301ee105402e85f700021894104803b00521da43b3805302fa06546b584f502271cf41708112832b359c30b8d6f0bf217dc028854d0a7e174c7e18705114a228c8a19111227606541f580e7086a35742458cad04e201cc8f080dd0dd211fa0cac4dd09ee1c841648cd882fb01741f68d670c4a188c6b487571ad6174c2038d5d086a039c27b8113828e3362029c0f70146359c01d802900a6185c28c87571ace17e40be8113082a05740ca8fc31146329c0a38ca0832b051c67e417d882a359c2fc85f700a203ac27b83eb01ce10d40be8df31bee05742e98cbf00e60c2a0bec41502fa228c7e18e190d8e06541838c9b08ee38420bec6b522221d0c7da8fd305de122409d80731991014e05180f7082a01741f68d670bf200043128209007600a4311805302fa387c7e188a30d6a44440e283f7049e14048798df91fa6329c666417d8bee1da43b384f50e7a0b8409fc14719fd014e20a805d118223542e885d30d760b0406e8e11052a0a3402940f78146000431282090076310403480f709ea039c20484350eae315463386dd11a903de0348d6700020d2c1ac8c630ba603dc07384dd09ee30dc0f082c9090a0a8c11b8c5d027e319c89f8705119504fe3b3861718c210b43b78bcc81ef01a420484351182315463382290c2e3182051c001014631446b3861918c2150c2fb8199078e14fc3b5854d06be317c3be8c668147359c0008625041200ec3b380a3027e05f46ac8ddb00b608dc160845d0de6)) (q (ReplayFast.packedGroup 6 0x401d805311461ad401481ed188a037c628806922ee31841ed824f01d2185c6339185187618048d28c3301160bbc888842f0f2d01ce02d8001005207b4622803b00a6228c35a91a51866037c628806922ee31841ed824f01d2185c6339185187601cc45288810baa103418580eb0ec230dc0518c6281d31dac35c40df80b6000401481ed188a00ec02988a30d6a4694619860101160bbc3ad8c67230a30ec28b918a819b145c85f40a3881a030a045c1c30e86093c12b8c51019a3182042c76b0ece1aec37086d518aa06ac62e405380b600040298c4d0bee00a40f68c45007618043b58767010a46643168c5d0d761b84345846d18a9021602d800100a6313401481ed188a00ec3008409010a189c2e9876118c5021637086d518aa023c62e4053800200a40f6805b188a00ec30085d51a8218ac3138c5108121b240298c6080b700a43b0803b00b6352c01d80850d6a228c1fa808a80b700ec0458415010a1ad4451802903da028c02d92391b1d016e014803b010a1fec8bd86b51146022c20a80a300b63b44074803b005207b48b1862d0ba61b840be80911bed02a62ea841b23b5022e04286b511461fec8bd803b0c0200a40f6876101be359c04580a9066e0242045c05b0ba2174c0458de31c221074768842307ba326a054c0a9083a18a43708840815335fc6e98619015237ca06fc0290ec2021435a88a30ff645ec01d81ed1a96037c09f841d083636ea09fc6010c5204fc6bb86e11b75037e0148761010a1ad445187fb22f61fd4440805b007618040f6876b0ece037c20484291af636dc76880e9006203546438ddb08a617c4070c23f0d25037e6a582451a9635dc6db80531b8e02a63648626810b016c01d802903da0214204841d0836105419b80a91aee02446bf40a9a34a45dc05480911b6e014c6e3409181221212054cdf31ba6097c65f409180a20d741a580de811717442e98e111bee02746f14085807600a40f68085015203840458091119d022e018808a81c300ec04280e102ba024602d802903da00ec04280a9115645ec76888a322ee4694125824f1b8e32dc6418091031a46146888073019a21f46db418d9b8e1dac0c68dce82bb00ec04280e1115645ec09fc0310b4903866a589728153180402d8d770baa48d4315408b8baa1da43b382d90bea1cf426e924f212625ca042c03b005207b46b3808b010a02a430c90ef1b1502a60428d7b2472363c051c5f70ed21d9c16c84f50e7902166b3860100b6496c17788a3115644448bd80a31b16186430b8d7b1b2646ac8c28d09010a32c42458e9f1afe3b6c63d40a3815232c445191110bee0f1c300805b24b60bbc125824f0ed615341af85430a7e066445e8d09230a048c6c983df18be35ea045c05b0076180401481f522ee028c0458df30dc2038416c82d71c3233e42e9802d01c718a47e585a481c3016c8bb91a5199217dc1e3860124b61dac2a6835f0a8614fc0cc80e31c3a317c6ef897f1da2325c1458e0d060e228c88887970246349403980e081c7016c8bb91a51992359c39f91850c46349403b80e101c6325a070c05b0516024470690dd060e03ac4558cf922f648ea045c0a3007646946b3824b049e180402d925b0052185c09f815d1da2038404580e9089a05f40ca828b1dae322a0caced71bdd05f62fb876b0ece0b640d68e11193611dc349408b807600a4300805b24b646940518d670c2e04fc125824f02ba038445191110115038602d8ed105de33346fc8c9f0dc2020c0168cff05ae0a2c0018307114644443cb850102460384695415da2f622ac6ad413f9ace185c30c91a51976379c6e991850dc234544bf807300b63b440418c87005a02443238ce88147016c8bb803b234a359c125824f014622ac8bd8ed1027e186430b815d1976379c64391850122437c68a415d9ace00ec300805b22ee028c45188ab22f63b4409f86172222496c3cb8edb0e8a327a09fcedb192d028e02d91771ace014401d802903ea03a40518617072a3832051c0e900b645dc6b3813f0c32028a09fcd670c46027470640e98daa0c1a051cd670496093c6ad862281171d143cb40538ed60d741a9861904be09d435c403b805207d46b0800118b207b41ae834b066e014c68e808b014636fc02884850076375c2098deb01bf3b6c1ca82488147102462c805b079e354c3ad87611c123814180860b0e0a496c3fc88870e8e14043be8fcf1c01022e19b81f50002316402d81ed1b061dac3b48199011636fc01880830f5a1eac44086b522ee38040518dd7079218642e685cf0be2476c88a8dfd09ba11646f5893b115206dc00c811119e1028e446875b1c11022e02d8d831ace121401d821b1bae223470486170145014e0148331066e07d46b0800118b207b46c180531b7e00c404580df01d216941e4800118b2016c3b5876903321eb43d588810d6a45dc70086190b9a22a42e781b719e2044c8ed40e9883237ac28b8d3b12ee16c400881ba81bf000401481ed03ea0cc462c833700a6022c1e48d6100b6360c3b587690332086c0d885cd0c32028e70086cd01bd022e62c8dbf006235846c18dd71aa618343f88cc302aa1fec8bd85a480a712143ad8d610076375c6b3805100b6360c1ae834b0c46014c6478249072a37ac2098ed104761eac6618085a2221e5c280918a80a700ec6eb8d670bf2) (ReplayFast.packedGroup 6 0x7640ef8d9b1bae35ec41288a51102051468a814719d2016c6db8063806218ba02dc54d0a7e13dc7d180e7235e1aaa028c02d000a00a40ed835d0a9a066402d83c700a217dc6b3805d03a2074c6cd81451a2a051c67484f7017603ac85691af21d2025c081405b80b6014c016802903b6076403185f1036e06d46d38dc31b0e384441288a5110202a4061814509ba33d48a98d2080c7016c029802d000a00a40ec876b0ece066402e8d7b1bc636dc3708fc30062021c4528c871102442422980e11bb501763b58769079232ba02dc0050052077c3b587690332375c6fe83c90c420172029c02d000a00a40ed81d903be1dac3b481990bf2359c029805b1bae37f41e4805d8be2173202dc02903be07640ed8005005a17e46b380010332014c24d876b0ed20d2c1a985fd00b601742f885cd0792366c223809a80bb369c001814500ce348202dc005005207643b5854d06be150c29f81991af6364c6c383c90be2317a029c0530db61b4c6c1405380b6365c6df8db70bfa373c0a28d110a36014a02dc5f90b3e00c422c9115110222943168da31bae01f40a280e51a3900b6002802903b607640ef80010ed615343b4853f033231646248c4518a20f24310807d1ace173462685cf0be217d40d881b518ba318c36a862d114a22c44409143005a318449d8c5508f211641eb805b1372199a02dc34b06a61d9c2d5805b0e3e2b7c1918bee80b71c6c32e8b5a805b311462c8c5d0daa31342a6853f0ece1a5c1188c550df611e422c8bc518321c6c1eb400986ba0d4c8a6827a800b016c01481df000200b462c85ff03b2311402e8c4d0baa430c0cc87690ed600140008029005a077c62c805b001230ec03180730b9a00940108079092604ec61981cb1f9a03a46304073839e074430d8c611f9a11bc61940638bfe1dac3b4850107ee018c61980730b9a07443f840738042124a033c51900a50026002805b0052077c000802d18b217fc0ec8c4503b631243b5876906960d4c0cc8067096e46ac1fb8c670a02187c3a985cd077a072c1d880e913221a9c63040058052077c000802d18b2017462685d500b617fc0ec8c4503b631241e0876906960d4c3b385b10be217d40db81b518ba318c41286d5114a22040618c3700120fdc2808005187612dc6338753077a072c1d889b901d21be460040059102030c61b914300a603ac63381110e0a137438e83d7249e196c002889c801317fc0338009022630ea02ec05b0052077c000802d18b217fc0ec8c450ed61da41e385f71ace021489981cf03a2187c6308c670c5a228c8888fcd096e30cc61d803b18aa122421783f2807700a40ed81d906960d6421a803a80b700a40ef8001005a31641f681db03b20d2c1ac8409081a44746268c550077016c073402d87da00a40ed81d903be00041a58359007600b420484131aa6039c6f5805b89ea13dc1738090805b00a40ec81df0076360c02e83ed0ed61da402d83c70bee44cc700808b10a2215443687b300e600ac0168c8f19e23b6c27b8deb1f46114c07c408b807600a40ef805b1ace187c704876b0ed20f1c2fb91331c0207440e785f907be3f3425b8501198611bc68e405b805207640ef803b1b06076c6d1805d07da36fc01880730f561ebc888912900b638043028fcd2276330c2448deb1b46109c1a5835302ee16741de819080e700a40ef81db01ee368a02dc76b0c361ae4357824f0d76470201dc02903b21dac3b485ff082a00ec1e385f72266016c3b58767233218b435d8073011643e46f981ab1c19022e3b587671b0e06ac6bf40738dc21b1c6c5405b80b600a401d8d670c3e074c0e881cf0ed61da42fb83c7226610542ff88a322220f7c28088ab22f601cc20a85ff00ba228c888913b07be1404244848b028a33242378d2480e70174041802b005a022c08b813b00e603ac76d8cec8117022c64f84b718e1022e04584b71db637e2045cedb1a3101ce63690e118e1016e014803b0ed61da42fb83c72266014420a85ff00ba076c0ec8d731b561b2431688a3222244ec2448d9f1db60e5463f8b691b4d00ee20a85ff00ba00a40ed81d9007635cc8388d96807700ec20a85ff00ba016c01880731856051c045407380e60b8401884150bfe01740a38c270117350428988a51146220488880a901aa0f7c2ae84cb09d211242c08fb280e717d43b487670e7a13746a090930151016e01d8dcb028e05146728d1109f24312029c7690c3e0c343a9403b882a17fc02e802903b6076401d8fc3114644441ef913b0a02365c3b58147028a3394688889f00f203ac8ac813b09fa0f840e88cb70d72125c6e3403b882a01740189227247100a600080290076014c620805b1aaa106c3b08d6b0eb635bc22688a5115622048bd80a909ba00c40618cd9009a0b5c08880eb0a7a341202dc00100a6310401481ed00760d741a585f700b635640398d5d013a131c1248337090901ce2a183c7033217dc29f876b0a9a0d7c62f8d6f083a1d8421182551ad63364226802d115645ec0a080831a0a0154066405b8002014c620802903da353401d85f700b6357421a83ff011e31dc5b48d6480b71d846b585d3082a01746b38051080e15046b488a31156185c888917b1ade12dc0418d05005a336416b84f722a5014e01d802903da000402d833701be01cc6268053223a024462a405380b6))) (q (q (ReplayFast.packedGroup 6 0x1c041ebc7630779001e1528006879b0b5c2ce892687030e041e689470ace0e544f943cd8702158c2b2839512a50e061c0890a800f0074003907f06960d740008242872b0b5c49385990b3622cc00e801500421d9c277907f01720d2400386e921390e0616b8927072623c43c389330152148c33e88f7124233ac482427d899603f413e882e86bf009400a8021071615dc39b87e9067e04444d0432586fe165418342d7916616543c282d7126605f4185c37f060f0a9c19c88de85f318ec66042f18302035a16cd01b201e103480a413f86f204fa16bc78d12150b4e1bf83390e690b0668384de852b01cc11b42918f0a279a0edc57d03b50a2e3c2893281871e34061424f8b8a16dc127868e84cf050c80e40cd819a28544c7866313e505964a783730ab6341c0b242618052345212fc9270f1224b2004c0091aa509761b9822702c909561b98472849f15cc346424b8ab6076a124c3311a7d09161bc888e847f2d4406f423b9a6a12b4691423787920f1c11b8eb7081a08e620a8e5e846f0f241e390270106412211ac12113ed08c62cb8867117107d622084be83db190c04441e181fe1efa0edc59710ce04c20ecc75515fd071e09187f6838b245424f891881bf037c18481c70042171410c838b02ae1d9c2db8025002a172439b81bb057a0d8419c83b70389071e010817d0f4a037c0c085c50612086432c85770716055c3b38025002a2bfc1d0828106c20aac1588c75022205bc04c81c312d626744c589b102a60e6c107836d0f85070e3c4892681bf05f43d285770716055c3b385c50b6e00942e4868f0542037c0b78093047e070c57f82bd06c20ed40e2c01d0b7e42bc00a880b11f9070e3d2838b0aee05bc11f815703820ed416941c18f420ef206fc17d0f4a17142db868f054212cc1c58167004a13e43b090b501bd05f6259838b0aee05f40b78025002a13e439b8110837f19fc3d241b787121a043ba41b5871210aa0d8c5c708d213a20d7ccc1024226020d5c20f018a099a0cac4a108c50636340889a82fb00540108ca30fd202d20aec38b02dd04fe1938ea081ef0de407b41138ae62622081c75d040d03e63b381570aee41fa07bc2b1064e0b9a074c2b1064e03961d0830e81c703f468740a98ad61d9c1e583cd0151038600e8015228a001a06fcd1f048503563c389e68153056405440cd819a27c4332898a819b197c330898281871e144eb40a98b1e154204ec22b0139028e4138324813b117c4c1409b8fda231c38f40978f121e344e940918b8a16fc2db85c9011e1ac43c18a10811f1e243c28a14811715cc3bb40858ad23d62041c41b112d01f615883810e3101ce00e80150111019e1bc8d4480c71f4c43984e680bb16c42dd868e80b715ac38440578916122466440558c021b840714053891a32ea028c61b0d7100ee22d89ea805b1e144fd40298052104c2078dba805331542058c4c80130be4628840d189900160cb8705060216bc92881c8800300a4004840923120024002802903be00046288dd7083a106c6e9803b1b6d0026002802903b6077c016805b00a2366c6eb805d001217c42fa81b7036a376c6f180730c5a229444080a9018613748a98ce88013016c01481df000a01446eb85d503b235ec0ed8d9b005a00c4029806300ce01f40d980850116377c92388a5115622048bd80d501060514229805500ae3454004914f1975022e3b58769226635ec6cd834b06a60ef41d8890a810b376c3b5854d0ed214fc64384810cd6089c22f8ddf130644ca03ec06300ce01440028ddb00b600a40ef8dd70baa07646bd876b0ed206640dd8c910092186c643866b1bbd019e02e802903b2001402881df1bae076c6cd805b005a0d741a582490c5a229444080a9028a13740a38d15235e33a2031c02903be00140288dd703b6366c016805b00620764000876b0ece018c4528881015203540a284dd08a6051c68a869319d2152c0d7915280c7017400280510052077c3168dd680bb0014028802903b235ec0ef8dd70ed61aec3648a2f1bbd01460cc802900ba06d42fa85f10c42016c028802d03b607640ef80631b0635cc6c78d871afe019c69d807280cf1dac35d86bd0d5e362a031c199005201740da85f50be201f4310805b00a200b40ed876b01ca019c04580630109022e01481df03b600b4310807d01ca109c6d1408580fa022c042851c8117343402c9235248e24ec6d5408580e6051469340738c5a229444080a9018607040a284dd19a2213c63840679b3e051468c40638d761b5436486af1c19016e0298051005a001401481db1b6e36ec6cb8621028a34ec688405380a2001401481990bee017401d8dd280a300b4002802903b6066402885f500ba366c02d80531b6d016e0cc802900a217d402e800500b6376c0ef8dd703b235ec370802d0ed61d9c031845308b61a4c11f8c8680c71754018911511022294316405b8052077c002819900a217d402e8dd703b235ec370849b00021dac2a687690a7e196402d8479088e36dc22c89db180a44cc37d405b805a00a4002819900a217d402e81db1b36014e0a28d15028e33a427a90c480a300b401481db03be0664029805100b6188402e8d670b9e019c03986d30c52229444080631b2e051468840739b7e3474018845900b22372033c07d21cd016e028865900a600b4002802903b6) (ReplayFast.packedGroup 6 0x8de0a181411ca902ce00b800d016508d64bd883c84571574480421f90d2004488541db9c26076c20041f587a211820d8c391130205ca080c561020206c20eec121117d076e43987de80ef01dc85f41c58c9e186405a41c38c821bfa0e0c3590ece0d2c00082e30e7905f62bf87db0b2d05be024823d05be1152003c00706b504ae003812a8193001c0644105800e0412067c007019d0596003843682c3001c10f412d800e096a092c0070ce903e6003854481bf001c2d440d9800e04b206bc0071f3d03560038f52819b001c33d40c3800e336a05cc007226502d600385cc804f001c01340a986f2070204ec32b21d5025e2fe9230812313dc8f1408f808a0f92042cb5d15e2027c5e1405f80be02145ad865f16c1021633286611789017e5e38b630cc62f32014c001005234cc6a382c919a900a688d82c70596338200ec0fd02c100560089168800f005449380070186025c02f8192802b005405480070b3203e40c44015803a0054042852b0112023c2ce8028811f001c06a89c6810b166c2ce8599010a41fa02fc38b0fce0d7a01dc751049100a61e483c70051001e00380d704bd00961d0802480130c9c875400780120a941bd80070b7e007457f805f215e0ce432086ff0076082202fcb79001100861538afe8013002406b805f0616035c49380090122156c010849b011e1e240ed89b081231e244a7408f80be0d8c127898880e70dcc45c4025864e4572004c05f0aee035c0be800906fa00842e285b7004a005484e84b30d1e11c40b7811101be0b6c4f1405f81ae0a2c4934057873e1002004c18102ae00242b8907f01ae14842c94053854e0ce43ca403b803a0054760402d86fe2b7a010c02d004200ec02f402180a6015c0168015004202c41e583c70aea17142db868d06fe035c11f40538076014c4f280d70385014e016803b01ae249c0298573011d014e016803b00e6014c2e285b707960f1c23c868d06fe1ee2029c053046d01ce016803b00be0074905405f87960f1c23d824f08f9014e06b8927094612bc4fc403b81ae249c0168ca3051500b606b8927005a32741e3805300e640cc1e4904b007600b402f81eb0121017e0298073078e40cc04e816b0bc6001c83283c9209600ec7f58069016a07f4801825722ee1fd48688fa51d5e45e4776827900bd02d61e3805300e640cc1e4904b005a024204ec05300e60f2482583c7206600ec01681f7012339e4207890e80e717142db868f0c8200ee2e285b700e600ec347407380a600b41e483c7209640cc82e840d121d014e01680070cb201cc37b829500a501ce32c800701221bf432c8072812319641538073813a0332029c97d13b6198c4f2402d8b8a16dc1e48015078e0084204805300ae1a3c0488447005a05ac0ee81ef016a02e406c812520623ab4039900081b3001c7589005044e0362092c6bd125902e600383c9078e412c832903320ba3fac43b9002805b02442e285b700ae1a3c0298007002a008401687a501720494832905d1d5e1b144f8898b013e253a092c02d0b8a16dc02b868f0f4a014c04880d7124e0494368898b0afa08ac0b24125800e417c09286bf1315049600a8021045602d475640d9800e0f1c81a80150042260c22f80b51d6100b602b802c812317142db80570d1e035c048809d8eba33ea01dc2a7007501ce2ed866a80af0a9c321803a80a7035c0e289268077001c37f402d81ae0242004c76701ae00ec004809d0121002601d802d0ece035c00484b90121002603983c70ece035c49383c900120a42016c02d01ae0074010805700a6035c01d8057000e17143b385b70d261be404ec34b06a61bd41eb4053853e0362016c76701ae02442e287670b6e00b4349803b054e035c00381f50df100b61e480d7005a014c6ed8057054e0f240008d391976001c6ef835d06a609ec6bd822504b225d202bc767012100b601d876701ae249c0168091078e32dc3b384b9052210343208cc2805b1d9c06b8927005a0f2c1e3853f00a6120401d876701ae02441e38007092e371c00e84b9121e103c9058c6080a70f2401d87670b8a16dc1e3868d0de212e40398009121d00ee3b380d7124e001c1e480531be6374c01d8cbf092e00b201dc03b078e14fc1e5847b003a008402b40538a7e0f1c1e5803b08f60074010809d00a6015e17889dc80a7001c02b8052813b1d9c06b802d124d00ee00383c90ece035c49385c50b6e00541e380210d2602d404e8ddb1c1a370c6f78c93091200ea04ec015004202d40008767078e049411a816b1b7602746454235893e2452092c9fb13d619944c340d78b36035a070c411083a397206bc59d000e061400e80210b32035c042907f01c2014c02b8df3092e32fa029c0070792377c0298dd281c30f24012801d078e258c295852300e6277c09b823504c102162958073121e0f241e3812518a6124462540298052374c62884191b6d001e16b8927000e061c4858787000e0b5c493808505ae249c291852b0b32282c4f382d7124e001c2b681570792009400e8015078e41fc070818312e204dc044812104c1038645983c9003a00541e386eb01120022042c59901f1001e16b892711660f2c1e38007097615a4042847b0d062772003c8b307020a9c1ca8381079a22cc16b89270b8a16dc00a8021016603842cd8599000e41fc34983530696)) (q (ReplayFast.packedGroup 6 0x252c0c0896687030e04291838f13fa0a640c28964871f31d40c2838f0ace24c21c7c15111ea148c1e283c30b160e7c3e487dd0802247a1c0c26b0a4e2732172c44f016909fe0b98bfd0a0d09ae13f82e50a46149c4f789ed04d60e3c1ca896085cb0b94293818307010b9629183b9075e0b943c383c687731e2c2918527140a0ee41dd43c9a2ca42fc2d8800d07cd0f1e504826b12dd0ee613583b887770eec4a64381870223ba1aecfb309cd09fe13f852707020d721ddc38f13fd0ee60c1896884ff162c3c3827f0a4e09ac29189fc84ff054c1e283c30aba20bc437852304d609fc504426b8b0a09ac5fe8cc0876f0da419185a305e50e560c18944871f0efc1e2835e87030efc1e2891d06bf158407e806311750d7647a818311dd0d6e031843a86a706140c3893485cb1f9c1c5818885b710043ef87a304d50b5e07e84e68533161413588830fca015a14ac5890b0a27d2145c187129509fe1df83c509ca139c38a80fd0966252a135c3c507820484283424d83960cc41d3824d04d609fa082c10502fd098655d849f1589097e14c80f90f75095e1bd8ae08493011c5be810c845b0d3484541c5838a03ec07f8b00838b2bb407e8bbe833f0b2c33781a881a717b432880b48027004c06940278026009a0ccc01303890186009806082cb004c2fd40078026001a095c0130255032600980c8820b004c082412580260592085c013024903e600980f881bf004c06f40d98026036206bc01301ad035600980d4819b004c06640c38026030a05ac0130169040e03291c680371a9c0d540138026006a052c5a1014a1f0445b4029813e08b426f4013802624bc0148787120d00a6009892f07760ee43c28923030e098401440238a221542009c013076e241c12b82488027004c1dd890705b60a54494401385b624a400983b9052a241a009c25f0026008c0cf819902060b9414541039206040c3b3908904be004c01182d70216337a16bc25f01f623b2081c2db12520b5c483829b02060a8447f88f311f20c6448b42d786360ebc16b835a85b7097c140829d054e0a8c48388f905b60d4c18d8281053a0a9c12f82a311f2241c16d83530026008c0cf819906b60a2c1c282e585ca1cec086435b920e0c8c4814353920e23fc1c7825f11da1d9c22283b3122220dc41c867f20f21f4448b8c2311e6056484483851206171c398891a81a70dfc06440d18dfe193c380402781a60344013812b18e50cf6320829d065b08240218202864f0e2c3bd43218022003409d41c18ed2070200ec5610039020e20b808286330a143f742d7870a0b5a004c3a100110c3e1b98834837b0cf40de430587420cb2178c2b90e250b6e1b38369126d0b5e0cf819910110a563c8825712450a4615381928517067c0cc921884b7136c16a42578cfa00a2081c1590ece040a127c75b0eae0ba20cdc4cb0201006e00d83370336241c01482498f1a248a10ec57316d9067683c87fe82bb1e9c10e41358aee0572094c6b90df9040e1d2837f211103963a281288053040c2dc8013033a008c2e5819f026a061c0c2810b0a4e1cf412483bb07720edc12d8361005226ac4d9893d12b20e7c2c582db19de045c08f80e51345092609a819b8672006e0cd8013003606644058b76846b159c67541c7897a1a22072c19b033e03920d8c745049d04d609a81030362149c50041b1826a1e1c29389ca826b040c1788135031206c40e383a90f0e066c0cf89b304ae25441b787f7022e0a520e3c10305e204d40c481b10b72172c26e873d0a4608d44d9825712a2270c503836f038d08d6011801b0276004c26e81110abe08d438d8f03049224fc0918948849322ec12487d3137a21cc7094235927a268c4d6828b024608d20d8c4dd134a25044ea82d70ac21c6c3e988731c26273c0d889b705160ab446941b18336067c1d481330ea20c6209ac2f10026008c26e81110b72172c081873d0036060c14881b113aa257438d8135060a3c0c2918136860b066c08b8121139e0cc4902413592ba006c0118135060a26da0d8c78712da0c8c2c581b10242148c5034305823e3c0a148c10305210bc608180ff05230a444d242db81fa03fc49e41038b3a14ac009801b01120b6c2e08523080a149c2dc92130046044417889a705be03f4081893c85e316742958013003602242e08523080a149c2dc921301fe0b7c48641038a56004c00d808903360664259876102050b7e16f82f11e72106479742f1881e104c79842df9c52389c2058e2a85b7149c48d42d79282171c4e5429586620c3a148c78713650a2e18f83211349096e0cd80130036008c0ac815704c2042c12d813505160a444ac893d023e342c6818ccf05ee051c07e8d29187226ac3f984c10eb214a46898d171a3610444d342918046006c0ac825b026a066c0cc82911a9e34c46858cdf06020b2c6d887571b590a460cd819905220b1468082f51a590a4666b82f5199d0a2e011801b02b2096c09a801302ae0984085895b127e268c07d8ccf024222844de425b86a205640cd801b0046067c12d42618026008c0cf819905ca0b8c39c810c84bf055c3b3838b2111096e1878c7d0621095e4d9832313a9093e156830484930c7463c423f847e2ab42538aa4847f12bc2518ac2847b350c5278a570cbe296211bc2371c763de40a38efc846f08dc71581451e51) (q (ReplayFast.packedGroup 6 0x16441d280d904b2134412183090421096606e8595021e0454121830909860fd478f8f491d7a1b3412c8a6c876b10940c084550612090a108c37b05422bfc3b3856f0aa2226c3bb865104220ed222ac44d08961e245618395157111363c48a4288971e2453644498f122c4a222c39f02f9110e3be8e7a87f318341fc4441858e34da21ec613041110de1bd83390542237a06cc01f002230c406c42118422114221ac785183910be8a5842d20ba1b24832442d8d861b5482f40b38166482a035c06b1ec9109e37f80d10d7110962128427079910ae15680fb187d10a63c28bee884f1fa440142318ab608c2212c78d0f122a7a211c78d0f0a1e24600440797a62f441e88bce880314ec2d642a3854623621ffc04521f50ff650f8aa70b8e29d21fbc7891595056e0ad8984822b045451280fb14f50fd61fa84a7093e2ae21facac3095a2ac21f9d06320c23d1481884e30bbe1c140cf43eb959a2aec1e88aae87cf15642aa8acc84733adc0418239204d04161d5810487c316c439e4041808204d21efc3fd03a6188a16ac01f09ae0b521edc5550aae2d021ecc785167d0f5e3c28789169d090e3c2878915b1084e12182470bca084a1e6c78d07971e1455043c7874a0f021e2c4b301ae1d7c35686fe876b0ed4199816c87870064006811087830a8401643bf8dee0a7435c43bd8172081a1cbc67701bd0e3e1c4833e84bf1a040db84d90e4a097a1b3c5550aae30421a0c2bd195204d20a5c0ff02950c9e3c6878917f10c762da90a2859f0b3416741638682484a002c16300090c3e0b18c6e859f058c44242cd82c61e7214cc1630f350a5e4148136852b0dec14a425d81f603f45e44257872e047c07e8cee83eb1e0c5fc41d5874a095a0e3c1ad2106059c05441ab8f121e14610418d8de61e920aec025197a002205ec5770319006e19380bd15a6006c2778ad10f162a6c0ae8187144d057605e8ad3064e006c2778ad10f162a6c63a8ac70cfa29f42e387cf20f20a8405e8ad3064e006c2778ad10f162a6c0c28a3f0b162d5c14c401b94a606ac54d801b144e07545348151017a2b4c193867d14fa1e2c568839314a60d9c0e38281076207d454582ad061e2b1c6718ab50aca137c0ae82cc83eb190433e81cb0662080c132833d090e19e40dd41d5944e02f45698327153619f453e83930506071e19383b70ac2149c563401b817a2b4c1938a5303562a6c33e8a7d0f162b441c9818309661e9471a80d7037e28fc38a85ed0cb219c45638631156a054c00d8a690d5a0754545831d055a097414e81c708922afa0e3c55d064e1bfc0e3849b03ea2aa212ec36710b6217c431882b102e1ea416783b283ab1e2c56886ad0c620c9c06f81d50c4609743c5829d15a1097613c81c700ed006e141801b157d06ae05e8ad318ea2b1c193867d14fa0efc51385c70f9e41e40c28a3f06fe0a5c1c740bd864e1e1c3c18a9b15a202f4529837b054a2bfc54583bf144e06ac41e87cf20f21ffc0c28a3e835703d407d80fd14fa2b1c19a873908960ef205ec78315a21e1c54d83c1144e159c12e8a3f073e162c0d58a69053e019c1d18a7d01f60bcc67787cf022e047c83c88e1151605d41978aff017a0d141a383130fd609ea12ec185064d06ae55f83c1144e159c1ba878315a21e1c54d86a7184624e40d587dd0e7e1f4446d825d06721904531877087831e1c54d83bf830e0c9a1c7cb5114d10c9e1c78ad3159e1e343c48a9b15a20dfc19383bb874a2b82193c18b159e1e3454d8327159e1e24568838f15a61cdc53e878d153631d4563857d01fe1efc54583b9854e2d5a1cac57d093e112417fcc23018a1a9c17f438f8f0a2b3a1c0c37915c10d7640691028683004426d4327830228fa14cd10315150a5e6118abe852b0a9457f427f8ea20092135c73901ed058e193827f06ba0a5c14a87850f12284c1c087d9053205441e183c504fe156c2be882d026226d41bc83350e72019c4cf839d04d626341b9820f02c6153c1a0426b87021f6413f8299026226d41bc815f04d60a9446f435d853209fc2ad8151078a0f0c2be882f10de0d72193c3270fb20e0614c827f0ab605441e283c30afa14e2193c29518ea0c9c48e435d81fa0d72193c27f0f1224ac14a8ca3053209fc2ad83c3078a15f40a8882f10de0efc2728715036e244c14c84df11f50ae62518596800f001c3b2863914a202d210ac2b90c0504ae10a812a81b3164406c817e85af0e2c193842505ae04d214cc27f0f0a09fc47782951262060447a838118ea328c0a9857d0f1227fc39b829901fe26ba1c0c38102a615f463a873713da26a407f82988703054c2be83bf078a0f0c2ab882f10de12cc38a84e518ea247214ac29504fd0d761df83c50aaa139a193c04f10621a541934353854e04fa16dc3a106fa2b8216bc615064d0a661df83c5078615541ae42978f0a280a14ac78d121109fe492826b8a4609ac0c3827f06a60a644a5427f84fe15840a88295077e0f141e1882f10de0b5a14ac523052a09ac0c285230b06259a135c27f0a4609ac4e883bf078a0a5c4a181510ac203f4273886f078a0f0c2c1882e852f148c13589d103060a644af428b852e04fa13fc3810a4609ac1e283c1051627444a185830306257c1cf812104fd0a2e1c08353073e0a2c1c0838f05b50a2e1c0852305150e3e29185830b16) (ReplayFast.packedGroup 6 0x1e94270417d801e155c3c2801b057a0b54090839f031e05f215ec295054a0a7e22e855702420e7c02b817d0fc6126c1ca88e9064a18fc4ab899484c31f8c4748994819f033c2cb425f8652222a12ec3290e1902f605e818a84a3048c0908a328477097457980ff161904ae62b8afc804f0cc414e81cb067a009c128812b06a908c61bf8ae0841b03fc67b40d990e21f442ab84cb01fa00747cc805d88ae139a01dc6e90f49003e3c6800f00ba03641188157086e10a429084b30e6e1d9c1c5825f162a2fac38a8725176a2d941b680ff00762f441cc831f04560ab459b8537075608341a0836080770364007859500760642118c80301b308ec02e840301b215f43c4878516ea306463a818118262c141fa82308477003c14f83a300ba1e140168aba82b71e3454f405d82b601743c6825882b701741fa800f085601741d5829f005a033e3c2826080bb1654215823b07f60b3c3b380d90b22003c1d58159100612cc3d2857707161cbc399872500ba033c069815b00760af21fdc00f16aa0fea071c57d0f122b2c0718a2a87f708ec12142c187f612fc37f423b88c2118c160842b001e1e342be852108d21cdc25987150aae165c44a803b047511a6160880288c30b043c6846088c70f34160c4630856003c14f83ab005a0604032857d0aae0b02231c42b001e0a7c0c083ab0afa1e1401680d915c6019c1258b6282970c7c0a5403b826600ea11dc815150a2a6411d8a7288c30364525445f868a204222ec7851489112e1bc833313c510ae2ca84030321109614e86ad132d100e0078b5106fa13821a0cecd06810f663c48a5687a71e1454143258f0a2a42185d0ed15fd08ee18f823a85d71e343c48b3c85ab1e341ec423b855a0db4634422b8afe078208ec2f309be2d8a032c7851459003e08e800f0b2a01943c287890afa2ea45d3837f18ea07645d28b830616060458e81e100422e32032c11d089608ec29282eb09661c543d28659001e060408e82d50afa31d42ab85971126225483c885d10e20f4c3ff83b900ca08ac5c542eb864a003a16ac49f14c908ee08e81b58f0a29ba08ec11d0aaa155c2a9800f05aa0dfc2158c75131206041ed8789182606d4010823a85ab04742908726845f0dd433284df013e1f3c3ea82eb10562004117411d8f12047455c811d073a003c2018c7503b2109422e845f041e11840c084b316822c8c596871505a9118600783250805117e1bf80d907762c5a22ec0d90afa08ec53b81e11511109600783b9080704741efc78515750aae3e880728477054c5b88bd917861ffc22d87dc823b047411d800f07ea03640c0857d0f12165c44a87d1073508ee007811d048631d42be87890b2a14940c5823b0f4a12cc2cb86590e2a225442e887107ee08ac5564025804a043a08ec00f023a036415587a509661cdc06b8679009218c41538339060a099429283df0806014a155c0d9001e165432082a718ca1094380411d801e0c9408e41d98e6613541b1833501aa19043a68764823b0aac007878501b228b415383a5048a04743a88133065e076208ec39d02a229645488a83041e047426f43958952127c60342ab801e1e1406c8a45073a054c1ca8b7b1616083c26f83730f9e41e441587ff13b20aac5f0811707421d44197831288b70e74627442b885613ca216c181168910ae63a86a8884b117421343df81ae1d34318805307be0f56020808887a72c6c1158b1e873728ac26f8a5680cb2c7c3ff8b8e800b0194002436f8db610b2187c36f085506c61cc81b0859f108c3bc42af81b2006a10ac74b0429001630580048553181c18741b1824606c202ac41d00a9003e3c6800e83af03ec677418f893e0aa208ec37303ad003e12c800e817f127c5f9400f8f1a02fc0078b97163202642bf85570f122e742908b9b0b2e22543e8885d10e20f5457284b30f4a1c5432c822b0a4a2e5205fc78d001e02fc2be83d9182a165c449907918460aa205fc3d30afe02fc2908b150b2e224c83c8c2317d102fe1e98789031e15dc1c584b30f4a262419f87150cb20e542ab839b0afe054c5f989c9176e2fc406b87e901fe17e45b3817d0b2e083c1b6811d0232224c44a8899106641e443882af02ea13ac27480bf059e14d4350864c87a7003c59b85570afa1e2459e8597112a1f4443883d30a4a2cd20c7c00f031d0f5626f85c708bd0f4e2908b3b07a20f4c590842501fe12cc38a84ea87a719b439b872c859f0f541e982ce884b2b6c1798b2081c7155c07142d581fe0db43e3400f8f1a003a154c78517e9003e00783cc81331e145cf400f952a200c2bb87670b220564154852101ae1cdc3d284b30b76196438a82d5152e15ec2ab85770ece165c44a885d10e2142404c813501ea044400784510aa213242748a98855310942ca80dd0986116c52f82a90d4e0a24802445f970219b45a9423186e608c2071c09f01c5116e3c48bf288ab03f45dc44378f122fb21f0cac30d3a29921dac69d17e5096654a849f152d013602088cc809306ec02680490269010601f80408423080c7cd820881b303645bc842481b3148406c84250b2a212206cc5950422062c06c8425017a0a941bd8aff0afa1e145228a83159a07845484211884a075406c40db87c21d9206cc4250b2a036406d8181086d03662ca83b50316165421283b505420dec46f884902b2))))) (q (q (q (ReplayFast.packedGroup 6 0x2fc0108595037e328c0c94021879a00840c0857d036a01941258261074615f412582610c7e04c43e788e1079a08c4192832f0a520e5c1c8819b158a1c541ce86a710c900860da845d02ea41e4449839b02da008413043a38a4a006a010c3cd06fa15f401080ff0a520e5a010c3cd0f7e0084192416d8afa165c298855902da2b121cdc1750fba1f440988064872f1e1456642618f0a09821cac2a70f7505d622e878502ea0cf619e8a6e81b7459417d85bd01b508c62ad823087231c6c0cd438f868a332a064c313062a0d140e880c8871311541c2c0fb01fe2bf2118c12304610cce2aa81da833f0ccc0cf42a38ac222d214fc4ef053d071e2af82a2833f0a840e340398072067a1b6c0f519dd0d9e2b987570d0a0e5c3b943659d260b2c759436383a20332112cf47044a3c7a1b0c3e10d4e1a6c536435589da09b21a9d0150a0a4082095c9e90269003e09582bf001e16542258190868341dc35742f98eba0ba2161c4310c4509ee0d98842842f085c13d42b9889e0b0a147c15909f509861b18ac4813345c40e4400f851e003c16a83530485003e14782f9001e16540c585010b2a0b5405f82b901320d0415386410a5a12e437f869704c20c921a0c2d508b90ae616a824281330cd41bc8354801f006c1a0828f06c20264290800f19460f9c65187850afe2b1461190791126149415c436389462aba1b0c2430226003a1aec65701690d0617c8785001e044c522433d818a2b120d5ca6f18ea299a04cc35d067a06ac1ae809919460d020d5c099075e0d7417c81ab17050d763c282d514dd0d56391834d15c10a3e17c828e86831e245c2433d8f0a2e1a04cc78d170202fc089809885f30be40958326865b1d4457343278f122a0217cc78d025629cc17c8307994602fa17fc203065a323217cc12b07a50bae35383b4825704ac17580bf02260de41d2878503022b8422442eb817e0f341c285730fce0baa095c0bf0226057c2ca83cd0256090a15cc2b9155d0bce1d2838085d7262421142dd837e02fa16ac9890ae602fa167c39105f10af63e8887e83a70c7426d413780f604da075c0eb226906c62c181d2829706c4091814a84fb09f405a42af864642040674049871615dc407804882db161c17f4093812605b214fc4b500b61c9406a86310ce219e433e8339054e099405c859d038508be107822e84fb0e9c0e5833101be2ffa130c26109e109661028195990a460203bc07722c9027e2b28663013e137c16e819480ef01dc30c918904f108c618f829f05e5067e2f0819e820f048c0908b2c81c7038c57780ff1605038e07d80fd178502fe07180bf0f122ae2071c10704b2038c1188e3503021e3458a4231820e09642aa852f01c602fc0078e3506ce0f6c090839f08421d145ec878d05b62c52083c0bf04b21564083878d17dd041e12c8559017e038c2978727085a003c05f8c1702420e7c210874517ba041c3c6823117dd096607182af0e6e0abc071838b0aee1ddc38a878d017e003c13e801b1c6a06045da8beb01fe096467b427d81c60abc2bb838b0eee1c543c680bf059e38d413e82db176a2cdc5f5839f057909f613e8b2316822cb462b81b1104621e213ec12100ae0e7c16a8bc304fa2eb216ac7df103e1f744388c5703622f62167c00f00350abe3c280bf157508c60c080bf178e003c60b837d168a015c3ef881f036200845ee40e389c216540c980bf074a08c41ef40cf86460d941d940bf8f1a003c06780e3059e0abc2bb838b09660c9c4c4833f0e2a1e245dd8bf701fe02fc67b42cf9006038e0d5818101c504763c48a2a81c7003c06782af059e1e2463a801b145615e42ab83d915960e6c08e80e2859f0abc1e381aa823b1f3c08e87d2855f033c121420d81fe2be20d5c00f019e06ac270801b09661c541c585770aae1e2410682eb00ae0cfc167420d8f12003c0d5801b09661c542be8557041a31d4521815300ae1f744388acb09961a643e4420d8f1212cc38a82af0e6e31d410642cf93121f745fb8bbb10e2315a15ec0ff03b50836593820d16950abe0908444853f03ec4bd427d8e8a22fa0d5c00f03560f5c09085570f1210d424f844482570de418340d98246048459540cf819e03640c0812b0e6e0f320e9c1230e8a41f2095c00f019e03640c0857d003604ac2598e3504b229cc38a85570b2e22544388c57153104ae06780d903020f3206cc0d9019e0a3c007801b02560b6c39b8785054e0a7a095c12b01ae16c4024863109660ce4153826500a6186c0e98041188d04ae007801b06fa15f43c28021148a2a0c0958a90836f03fc5f1411d90e60472067c0d909c2033c401411d82a209f2067c0cf074a08c2067c00f003615e41d280cf07021e142ab82a70c8206dc08e8064836f15e42ab87cf0fa2238444a859709361bfc6408a90819f0d4c3c28a2d0f0a155c08e87d1112a033a0c7c73306c60cac33c867101be25e20bec0df0ec9052e40c814a82571d141ae40d98aae05f40db87e9071e19b438a818f0afa0abc12c8597112a155c0958aeb01b22ee2095c8710fa204c4095418f836e1c54336838f0fd20e242ab8595054a0a540c782af11be126c2bc875f0b2e1c0c44988950d2e23843e88871132a0af457480d9175d0af60988c5715f10a8e38d8c5682fb05f41e5859506f60604183418f8d020a8a0bec17d0d02) (ReplayFast.packedGroup 6 0x6aa003c1930026001c0c583a502021e0c1e083088027001c0c581d50325001e016809f0612001c08981ab16ad001e0c5802d013e0c240038101064a0c9c05e869d073a0a1410783a906e605441978c750722095445c839b0f9e004c402882b0e9e06f204fc007079500b60038325064e0ebc016832d02260ab4080830b013e0e6c3c1830918ea0dfc1c8808b063e0dda089c007026102f63c583a2805b001c080832703160c943c1830903260e94089839b048a09540d5400783260c9c0c58159064a05441d281af0e7e02f419782f3065a009c153864115c200b409982310eca0d141a58309073a08bc00d871504ca0c4c1cd81d1033605ec1c882b9000d02f60c583a5070206bc1d783250d7602f42b3873f065a0ce432081710ec906be0c582c10d760c94157813300ce0cb401380bd075e0e64156831f06720af40d742af83160e941608325073a0a9c016824506120cb443f87cf11c21e04353830a847f0c64185405d8aca21c407e84cb00ba1f220ecc3011d8906be472881d0605052e08080bd0612064c0a583a30e6e12cc3f4823f0e2a07620a5c3af0e6e38d40d7832d0722052c00d41af81ae18c40df82810a020abc0d742c18b0e0c2a0ecc3a3075e0e3439b8e35065a07641c842af8d5a0b020f6c1e30585076615680ff055d04ae1c5833f037e0f0c09540418402080c02081ec82e31c540b840bd817a0c220b8cc03061d02f605e810106fe0eec19940bd82020fa4184858b02a605c416981d9075e440c3ee80bd064e04cc22d832c83b3162c41f8391075e440c3ef87a30362076400d42d9a25a11d2115c22b05b10da61b4841708223dfa135c12102462cba083c26b020e2f6a16ec1010f160b72194c389070a2baa0aeca8101f6057216ec78315410a1e14382dd20c6102c82042dd8822103481c4287a0a240bc20b905684ff403c80a840f1ca908ae1ac822b04733cc40a18f808457103420b82dd02863e22055c387015506be09983a3050e08ac3f4827e80fb0ca403e40eb88624762070c4f701d5020e0d78239010603821b4cf8f1f16102c7c142a39c4e38ac20b8e2c8537032c64a426b820e047c5a142358f0e2d3a0d7c239035e10642058e6c835f3984209902882bb2a0407f8b0e82030e9c0ae8a43046a0e9c0ae8a43035e2b6413f8185153e0da41358acb0ac20e4c265856b0cfa2a040a583b706462a3c3fb8101022e1c54329877705120d1421c427f85560e9a135c527074d06be0d7826a846b060c51541af82ba0a6c521415d835e2b64135827f003606bc56c815d073e0a8c11a8a2a8547061c1d341af854605c41d38189071606bc155c523003506be1518a9f02ba06bc19f8aca8547057413f801b18ea0e9c02d871515960e9c0c3819b145509fe29183a682bb0574540426b8f0e2a7a0aec15d05562a7a0aec27f022e0e9c0b8836d06e2006c09c89d902ba03dc13587dd030e1c545658871054628aa13fc39f0b160e9c13f83cd030e28aa1e6c3a70cfa2b6467780fd0a4e2b2a13fc11f02422a3c13f801a86db1cfc08b8171073e162c1d3867d15b20dc400d813903ba2b2c0c3826b06da28aa1b8c9d90fba1f441d3867d15b2061c515843b0a3e2b2a155c3a70f0e19f456c429b830a0e9a0d7c32301fe06ba0d5c29b02660a6c0d58185146106ae14d83cd06e2061c50c85230036015c3ee82ab03550f36150829b148d0dc63c18370825f16c4097437185360a9c53643599f1e406c0a18f4486830d047808f7d028e38fa1a0c3411e5a050472c4341828a050c71742e39e9e3e5c0a1902285a31e0c39b830883c342cc1a0419d8242048c598417589761c02000c35900020b8a072c18106660ebc19680e5061231d41c8858b03c103960c08333075e0cb40ce8391063e0ab40728174833b0c7c1b882ad01fe1c6c168819d10250f2e3c183a6878f17a42f7870086df0dbc21786cf0dc241b21dac34510d50ece8b284b1087907a621f80452425003e00781e8875f003c54643a7801e2b521d1c00f15390e6e0078ab6872f003c3c94391801e2b22199c00f14810cb60078a7e864f003c52a4325801e28a2185c00f15810c260078ad6860f003c55542eb9e620b767a2840d1e710b5650f8a21093a288a141c5e50fad098659f8783167907d60fa8bfa84971da43b580b480ab0d0c75240318062175402a4243801e1e1c56b423f801e2d7a115c00f153a29541418a6a8263003c0988a9c836b003c5358a4112722b020becc0116d6198c5f740dba2ca184c06d415b801e04c2099c00f14d504c63c58ad4823b1a743538c1c81933b3465c402185d62e7434d8b98801f032416a800f00421e34539400f801e008419383070193003c1e980218f12008205fc33102660cb2032c33102f90086032802102b501961218065017e0c240da4065857e0474121821b00921e24010811d048606042268c7500ca08ac05f80130c6a0ce407f84b30e2a2a3c1cf83a10e9e074419980c9040e006c292806d07a904761218c7506fe008415f8065023a134c08a80bf026215cc3e9877710e61c540cd84e9003614cc1258525047d090e0108242836b00841ec406587ee008601082dd10060c1c010c3cd004216545a8837d0316009c03281b50afa092c00d852504c108c61978aff08be0c2a0dac06504620c920bac521003505b665a920a8043)) (q (ReplayFast.packedGroup 6 0x2fc76382f51dc102fe17b81d881731d2476f40238d1e170c328802280ef01dc02440b7a3b20eca050c4ab00910146024805111ae0b7a04fc5ef2231021e1f78048810703ec07e8b5c80ef09fc7228e5108264032039c32b19a5012e1e39212805b111c041804880270f440244007800e0e8c3c58101004e090a003c007002600b41688100805b012c016404d8a1a14cc285402d809a0c2400380130f0e1e0c1d181010302019c0da8013000e013418487870746060419983af0f0604043ff838315c20d3c0cf832706ea1f741cc815300ce04cc10787b50fc2201c3be82fd005a09a2026c76d0296001c168801380260e8c12180130746009c0ad404b85b6001a009c0130542027c18280068027012c04f800706fa0c9c57f8101000e060400983328097001c16d809e8093012c1838185009201340398c7500ee0ff2039c04d00920c1c03b8a1f00e6149c0724073809201dc50f887f155d0136026867d060d01360268a37009201dc50f807308762a9a039cc09009201dc50f88b9067601cc5b780a1150e0c1c3ff87df0f4606c404340a185162e8c09f8281054a303434f8c0680930c1c3e790790092015c0c28a3681270cd415081ad1a5d0126024801a810f148c6054077860e061c025ca930f0e012c55740658d0605d2026c527060d012e013878b15590126291830680831e2c0138100806345942de85bb009100a61f18c990261009e3b686bb004e052c293876d0d76009c0a5867d008204543b686bb004e052c33e8041021e00c402584870cf2087401486410a561d6c1f1804d0b3a1bfc0fc805185460144798841d1e65014620d84191e8901363b686bb029613bc05b80a11d321df474d404b8ec200a2024d0bf002e006412d404180521db435d8027029613bc33e81bf0f4a12cc02480d7030638d40c386710e4a1d7c0208425039e012c14e83c4809712f40c6825880830e2c0ab8767008100a6014876d0d76009c0d740298062190437b876d0d76009c0a581c3053a0a7c025852700520624338876d0d76009c0a584ef0cfa1d9c0ab838b09661c94020c3ad008204d461e82190191010665480928053012c026876d0d76009c0a585270a5600c432086f70cb2148c14f801b03860a74277867d0306043c0148051043e01040e2806502463de47ba84171ef501960de80fb041901067928f2b1dee3ca420b822e8053006c08780770052045438a8041027a1d92028c10f022a0192025c0310cfe012c37b404d8eda1aec013814b0a4e14ac01883e31932179c243404181720baa013c04100a219e433880df0d02063c01880270092035c318833103a2188c103852b0099009e0208027053e0622013c64106620104028867f0d02060c05b818f0a4e043c0c286790ce2037c32c86bb0eca14ac29187150e4a326400d80d50bf2009c0e882ff0de600a408a8f291d1e3cac0438f24805300a450e8323143500a605f8323005229da05fca99033629ca014c32314b600a45244077943e2a4c5268aa300522982032c0b71d1e38947958f2508360282020c3b90322064c0c780510d0204ac06b86311c6a012433c867101be00c419880bf03a2010410381ed0a59014601880510f4a15ac1ca819280a31e9444d8193006219042ce86f6809718c431c8031043a1f9c392834706b900c63b686bb0062052c02586310dda035c0c5404b8062012c3b686bb0062052c3748b570d02063c0c985770716012409580d70342186c020404b8f4a06ac148870080770cc409c403180621b943ae8486806300ec293852b043a121c64c86e90ce219e433e84b3021e06ac291806500a201dc0188083043e012c00d812301a208ac3ad82870a0a045479c40d194e20b5407d80b981723cec2058f32817310440b7404b86d2012a018c52b0076121c37481ab0a46014403b867901f21ab433880650ad61ddc1a483470686149c10e8c990cfa12cc08784ef0ece0714543822f017209d40188c8901a102e624a81cd001e04e4304813b0b1e044c0b282ba801f3bd477e8eff1df6003c75c40518076121c33c867100ca149c295821d19321ba433e84b3021e06ac29184ef0172075404181c5045e0144018c083040a0bfc646875b0642085c77a8efd1df23bfc0188ef2845f2a1c091801a842f38a47108e23111a38ca0eac4b1231a08140068c8c837b2dfc5748b59175a00a45d540b98076121c33c867100ca02e2068c01b0142087c0918e8c817314ac03585230ad600ec3bb834300b612cc10f91050311012e7c78f81081a3e2201dc5270a5606ac29184ef0cfa15ac39787250eae1d847e780d100761ba4087909d068a0d0c05c801b0096078c88c8311050e087c0de816d08f906f611582d506d214140918a7101f63cec0b7c4171e5d012e0418485009502e62b586e909de02e4242918700971adc1f1804b08fe19541de40b98ad61ba484e803b09de06f483b847d017205bc65a920b040d06f60e2810f09de028405b8e971d263a4422c8aa281a306ac392872f0ec213bc33e80d10e0202e417f41ab8eda1aec0d581af8b3a052a0d5c59d0dce1e94377818b96ae064a0bdc7a519f6121c0c941718f1e2a020afc0e719a504c639784868227114432a82168213147c1f240e582be071441e8bc0818b10bc1b786dd0dae402205ed1830211027e0728006805b03141854013847e) (q (ReplayFast.packedGroup 6 0x1bc05e8fe88533011434a800320a21b4c0fc804b02010a2e0dc804503921a5488c8257032e052c2ff80030b9e01148c08eef2216022436882991f2a01bc81080bd1fd9072612b81b9008a065c27b81c923020a2c0a585ff1dde0a64810814322163e5214cd18720d6174c0fc81e7200e3fb436f8d48851706e40229181032e095c27b81c9230e414482d8eeb0dba174c3cc8f8d028640640fc81e71ffe3fa43008d4883933d0c0a58f4c8373065c12b81b5851639d40899050832f415c0cb8e8702a6095c8314197832e415c0da90410262095c16f41b59c12381c02283ff053e0a5a0cbd05704ae418c0989041230e065c0fc8764832f418c00186d7059d046e0da81b902de054c817411982b6052c71540c7810e2c2460d818d17e50266063811902360262063c197059a0a643fd87c50392047c063427384e60372109c777042509d6198832084cb0d441ab815902a21d6461a8138837b1d7431c81bc8487004c59641fb9e66044c71341f582a20abc3b0875d238607d4016409b8486073c11f824304e900be382802d050207c40fd826502d600bc16385e10135063e0c782ff02ca04c482a42ffa05a052c81f42fd9fee3fe40a58ff482eb05d47a242f99efe0bd60a58f8285e738ec71b81651c79083e742820f1ccd0bae7fe81331fed063e830818f209d00be0178c6b02d50b7e8289063026640e216dcfe502663f82109c69103ee07f410941759e7204cc798404182ea01020e2c44103890b4e2ea80bc85a31b4408042cf8e0204020c3c783030d04be0c08100800f04bc00341bf837e001a161d09f000d0b0628180068213042400340298052001a02dc05b000d0af667980068577194c00342b98b1a001a15ac527000d0abe2958006855b163c00341838306001a0c2c185000d0aae2cd8006854b15ac00342a38ad2001a150c2f7080d0a7e2cc8006852f0d5434a4291800e15a430781e0851b0a341488e7f02ca3a1a148c18b02de418a146d0411cd2044c81c428b8296056c73f4287824203643c38b32850b190416e42839f064104282902884c33e047c481331f1d095e2ce800684330864130405d80ba01020cdc0070b3a1d64295819a8493147c00341dd8e962ffa0ccc6ff033200b20edc1311c71042e091810b0339075e7b886dd1ee50636265835e830f1e2c5f7405d8142040202bc7831489014e5078641054e470c1088053215e0a34468404180ae28e42c5839f00ba29dc0208a95012628841bc833501be2aec3c18101054e091457f834d1512047c12b8cef08662aca02ec05d1576063463a8ab3000e015c51c818714420074155418d80ba2aec01381010f162a5202ec05714720e7c2c58787152a054402e801a82a3148c003405d800e04840eb81871441015e0038185152a01063c38041157500de50791c2803b158407e84cb0b060544090839f00ae33ac0ee81db0fba1f7c3a087d110e21f343d1801d09ce0524283805d0bbe00dc09a818d0f3e1c7a004c4b1001108fe11f824884ff09fc141905302624172141c1650266412a13fd03b2056052c81942758d8609520e7c1cf1cf509967f9900f202a07f4132425984b2391a12ac2551fed047673c8e7d1cf61dbc08e426982d600bc0d888e3201e4054132c1351ca9096e00a910a8357182c0d5406980d20fe2124c249206509667f081351fc9073e0e7903484ab393409a8ffc8493412c09a8e78848708fc36d86c11ff605bc727423f847e04c40a98e62847f40ac0b78e6e846b38b40a58e28846308d4118816f02ca395a11ad00f1caa062c80d42319ca2044c808422f9f1e05bc7c141cf826a05bc826412f8a5611f484f812f063a113c8b281cf016908ae3b182f882e30dac167832302e108763c18a8084331e2c11a4217826a3e220d8c1b1209e39f409a9036841f05940c58e7c841b41740b78e80840b05940c58e7883eb12c4103402f82d600bc01e8e5e836306c481681531ccd06c60b781b083db408472d8153203103ee58880fb03d32f2c07e8af4810b3abc81980130109020e0418a1683b30d0c87540e983ee0ba2004c0e9115a0022026c0870099075680d900f0266405206bc0d70e161d920e7c5e5005907360b18f9c838b0b147a541bf805a149c90941bd8e2602d20dcce69026239d20dad03920a204d473f41b19ce604c473e40bf841612c405f41af807e010c1da41ad8fe612c418a41ab82060c048f3419f82ce283a0b0c00d2425057e7c786d71f2d04a6742906102a64152085c783166503560fa878b01a9024e0c3800680cf005465a829680cb0ad409482e680ab0cd41528245069a06e4033837b000e061c29585270b3616740af806500aa042c37f80930e520584343419b880a00b2085c75d0eb218c41738a0d021604a607786b280ab0d3402a870104921d74173406580ca1a0c83b86310251064e374908e83231e0c08040058c9200120c7c14b026640da0c6c4092229012620f804881030204024418b883601220c0c4a5009105d624e804882df10640244165882e01220adc4150091054e2098048829710440244135881e0122099c40d009104c6205804882570fc40244113883a0122039c2b100e502f630080bc81f31b94141400186960002072c5e903d1037e33e800681af092c0b240d58f0e3082068c33d148903263c78a82817f039c01640b98172) (ReplayFast.packedGroup 6 0xd615780930742001c0a881ad04ae0ad401a8f0503d601bc0448045013500d604982b5021e001c1578151035a095c14081e3022a02f401a82268137043c033c1150279001e0a882af000e061412d40078126095c1578151056a061400a813901760e840418109005a1d7407b8151030a020c15781390742042404982b5002a02ec003806700ba2dcc12b82af005a01dc3ae8c0f00b605ac34881c500be000a033c1850106054409c83a104ae0abc1538aff068a2184320802c800f0614041815102720e840498257055e001c1538aff052a0d140338861058611f40168547089e049431881bc800f061404181510272095c5b98151002a024c1578067000e016c39782210eba06fa041c151002a0abc15a8b07034d01560ae80650cc2020a029c151056a44648c385b50b621d4c3b2401d82a20abc15a8257003a1904029805500ca026c1058203096204f41e3911881370ad400e805300aa019412b81c30c820abc07380b7109a04f2032c06503d1015612b81c30c8223640c28151055e0ad41bc813f01520914225872b0272039c1a682e70e521d5c0968199032a034405c8a9080a70abc15a810f027e112c02a8052803b095c1578151056a007404d8a0f238602fc108409b856a0abc0a8801b030a095c00e809b150604fc09c81c901de0d6408586df03ad026e15f810f0202019404d80ef825e2b1204dcf450dbe3c7a00ec257030a054400d82b50eba072400e82bf021e019404d81d51e461b8c7a5409b9e321b8c7944065857e03fc07d401d8c6a18f412587590eba0aac14f8257030a054400d82af056a076c00e83791a5e09140d981f7069a0d4403282e7016a283c07784050aa23e74328809a803b2f2c57a801d1651076e0738d2f1505075615a8151003606140e48257055e0afc16382c9021e0754073816b0dc63c1a0eac257055e054405b81f7012a3c240b581311e1502de12b818502a20abc05b815100360abc15a802d001619040e486e3026b3cc471581351e7107265898c1f003a2d3a032ca0d00c906e617a8260836b04f411c814305f106ae092831480af015c080410b8242042a0d4c2a30c320782046c08d01c1069e15a80e7040e005409c830d0d6e1d92046c08d046e05040a381531eed069628281759c7a052c71d408d81c2023411b81431c7a052c71c41199cda189c45290d1220e08cc04687611ce503860dc81191e76054c7a2407381ce0384048838300e504660dc811902263ce20b4c1b520c63a1c0a9905682c31d145e9878717c5056e2338c98827b07b40ba4137826e31640b28c4c826f044c0b78dbe821304dc09c82b710c1032e179822f0316044c7c040ad83b638da04cc15302b63e3a046ce551ca6052c72b406980d20752005c00b04a902062828e6a80d301a40988165202d01a6808814b201900ae8c686fe8017002c098816f1c95002e72481531fe9000e00180690016095c11f802b056a2c1c0a9804f1e7a039c02c8501010200543b183408103060c115811480d3095c005823f00560ad4583804f1e8e412c7518059010e2af40308a23015a03fc53c406181fa2af202cc1510035000e0058257047e00ac73788c51c5e05443b18759003605a400185051c7d00ae12b800b005639bc73c814b1d0100ae015811302a6414a015d05d02b6412a00bd08d0a21002e12b805900160814106400b802e01a40308161010202348c48fef0016088409e8f970006040c3fa90d101320ae42878249028211d40738f4f1d6a3f54262802b0b9e16c40d490bd057e0f0a04cc2211f2e049c27b81411e9d02360d2808180d240ec02cc15119cd005e034806102c24624040903b1fc6184c67390c921520bb400b8ee70196114432a805881030f24084800d217a16c412483e280c337f46e185e900c1016682182630c0e3e1402c80810282026479a808d239a3aa2065c00b0556032a0d2c5e919ce43240068249242501a603481619cc6054415a812680d3044c034816104ae049c27b8f47028208847c841618226140428a85170006095c7c8814123123d1c7f5883103561c148334127a17e45942d8816080d3044c12b9032807b07ac0fb81ff1e723af47898f1f02d63ca430681550fea43440348e93024e3cc401e88e30eba3d2a093c1ff1e5207dc0b583dd1e8e08942ee81a5230e0712034c293024e069c2298f3107fe3d1a01ac3ed006a3c7c79081c9056a039201ac3ed03fa078c0f781f91e1e3d1478a8f2b03da18348c3804522160ba47a891811dfe17841638ebf1ec6122c3fa87fb21a2214c47181a500d200d410d8e9502da060c0908b24844f3cec0fe8f1c817b18941138f1d1e723bec78881ef03f207b47858f27230e175c7a082e9017a0b1c0c08a78844f17fc099814b1e623bf47898f1f230e07e40f78f4b1e5205ac2e98f63017a1fd486888e3006a3a4c1ee86d11e8d07b60f6814b02ca3cba0f6cf3b02623cca0e4cf1b02623c720dcc2351c5505a646282b502a21d7458380e7002a0ba4052c183022900ce8178257032e23147a19051006639d40a3876303d900ce14f88c51e8617a46f38de503fa461c02281691ffe416c8c0845305b20a5c3718eeb1d56000c046822700661dbc0524197832e06e412b82df02ca052c81741b9837201140cb82570392446434a85cf00060a2c82886d30532406488580891f1a)))) (q (q (ReplayFast.packedGroup 6 0xabc15a80f502860ca411581f700ed01d609182ad0106094c1d48315021e05fc03a81eb00a1020e2038bd317a22f5c57b84cb0aba0d6a031c077006e00ba030c0410eb21d740008007055e0ad402c812101b228f456d838f01fa0b0459f8121147a2b6c59b84cb0abe10ec009806280ab1e1c5a2403d807a0982020c01704ae0abc034802d0002001c0a882b5003601041308143027a02948e1803700de060c02a80df000e02b202ac6bb004e0154043902720920b4c7f2405582422d243c38b38808300b4020803d0242050c09e8037030628ea01ec0b703723dfa019ca8f018e0362017cf291e4a04c47934025856a037c259810e80470c8409c81830175000600b8257004a00b40a88001002a001c15a80230066454a011c01704ae009401686350c7a092c32082af0eba06c403b81510002005409c82ab053e045c00382b5007a018401780550932008c0bd40558d22000c02f876f064605f2017c017005a00f432082af0eb2046c3ae81b100ee0bbc0038151056a086c15d821901aa16141cf81730fba21c402a83b1001605c402e802e80ab01dc02a8187014204d4134816b058a028a030c017005a190431e875d055e01dc0038151056a06ec0f882bb0016086406a83b10b0a0e7c0b987dd10e2015436c809501f2000a02aca811802071c5fb403d8eb21d74115825d03be0762012c15100020054157910a80030aac12b8017055e054415a818302ee05e4012910b0166087c01b804301820004033875d0eb207ac0fe8641062201741a281af007a0244160821300aa02140714001855e0544012821f2216010c15a8183006e05e41558257002e037c115827b049e000404e807d051e1ca40f181d101a609fc46c823c804b001c0c18257002e0ad40168025021e00ce06f8284804b0abc00b802d0eb2046c3ae81b10e0a01dc0a8801b00660afc1158025028e01847358e5f025648dc46186b503be44fc12c4061855e0ad4020806105a9009600b802d055e0092026c64100b900ce1578017005a0ad408a80258c82017409a4017855e0ad40048257002e023c75185f31ec2038404681150306020a00bc033002e095c15a8025223216c42d985ef077e0f1a012c033002e095c15782b501ce009437b804d040d00960198027002e0abc15a80e7004a1a0c0c9820a804b0abc00b82b501ce0094103403582ea38e2012c03304ae005c380815105560a7c01282af056a00d204cc0991f16044c7c4404d8066005c155829f004a0abc0a882b50d2a056c2f7804f009a16f44688163038209b2026c67301ae033201ac26f0c361ae462185b3039900ce00b82af056a039c00380332232461c34287650e7e00d41748cab01ea0ad488c85ef055e01148c0807f053e095c0a8801b0112442c037817f04be02e40ce8a8f02921f2c83c887b09e201345a340b9817202f406c81210246031e3c78b32817b057c3688f908173060436e826b02bd00d600b82b5006644642f78009055e01140738101221600d2052c3c3238502460e28d3c806b095c04483c3006a080c140809106b21b4405e82671f21024636e86d705c500ce00b80330122002412b82af000e0ad4046810f05ae0b72048c0330012095c00b82af056a024404180a501c100ce06f800705b9005e14f825700120abc15a80e7079e001c0a8875901ca231411580d10306006c320801701ee0eac0bf80b9046e036c365877d018e00ca05cc2730171005e32080d1030605dc0a882af056a2c1c19088c501ce08ac2f480e50eb20aac14f8257004a002431a801701ef03741b080da81df1e2c54040db822a38c47a481531e7d005e15a824d04fa005c7ce40d1856a0abc003818905ae001c14240b984e20802056c121043100d603780790119009600381a28013054415a82af024d001e1578151056a009409380ad006a001c12b82af0012032a056c025003b05441578ce6801300d40038257055e0ad4004805b01be1d741188143028a0074049c23700af389c0b28e2c803b024c0874009803a0a9c0c281510036042c1578151004a0ad400480da804b00741538035000e061412b8151055e0ad402b802d0eba1d6402d811b0036014c054810b01260092054c0a91f02085c71d40a9815a054c0b78f7e80a701dc11b80530172051c0564053828a014a02bc01d054e00d4003818504ae054415782b501ce02a43ae88c50456016c04982370036045405c812100ad02e677d81531c4102a615782b501ce00d40038257011a20c4049810f226a0de4159401d806a001c12b82af056a024c00e80a9011a00b4087883101ce34ba054c035003a0abc0a884b1041100763ae805b012619040c8801c8137002c1488101012b1b8c36681ce80a714140a18e28806b0abc0a882b500a6024c01b8095006a02a40fb80b8806b05441578053012a0ad40498037006a001c0c2825701361d743ac80e503ee190402d801b021602fe05f80d11f263bf47c0816b1f2a1c14271803881a304540988ef8817f045477d409b82a20abc0298095056a024c01b8257017e01bc10180e7013502fe044804500cd0256038809509620842029c035055e095c0a882b503fa02fc049805301d6026a05fc09302a20abc0fe82b5006e03ac05cc00704ae0abc15a872b223204f40348143036a098405bc16502623e2a01ac007074200d444581e3027d) (ReplayFast.packedGroup 6 0x43b1801b04ae0abc05c82ad020a037200bc0010ec60abc00282570ec20544001801b02021b4436b812920921dbc0438ac4800b05440758005055e000c36b8100800b0abc001825700021d843b182b500120014168903120c21dbc1f54005855e00043ad82570ec60a34001815109621d8415a847d0352088485f80cb033e004c73b820f1c8e047473d85d10009004e0a08f4503163cc2005c001055e0ad419b80a4800f000415781510662087a000c257003a0544157801319ce1d7400b82b5003e01dc017802300020c8c1d8800b0c8207c417480ee800300740a8802f02720004151801302f2060c0ac8017056a18f431a824b006e04ec003854708021444388847b048232d2003c0130c6a18f4125801702a2007401781390002190414882b5055e001c3ae801f004605640c1803105460ab43f88ce70eb2154422780c3016a08b4359802101b500de31a863d04960ab40ac82a301e603c461680c2806301e40ef805105d20ca2017c2af002e05440098ce7003a007c000802f0c82079404d402f802e004c00e87590eba000415180070c8218f431a8265005e00c41788bff0a8e10041a1847b01160624057831c8063092c00082a3056a144405a844f053e1542017c24b00020a8c15a82ad075207742888c2d0169007e0098001002e0abc0a8806d2216087c9058015075207ac31e863505860774172401d82a20abc0098ce70eb2005c15a801d003619040f58315003e0294018804d005e0d4c08a812f030609aa018c01700260074157864100021d6414882b5003e02940fb81510036339c3ae8031017e050c03180371e7214147a6403782623cfc3be8f428063005c009801d055e19040008291056a007c05281eb03fa0544673875d000e060c25981950d4a09e4041828900b1007e009801d055e18d431e81f70eba00041518017056a08ac3878cab006e055c1c1864b016a113c0b3847a803b0abc00b81510026339c3ac875d056a006c029801d008e059c427810d003e03b423280b0803b0abc0a8801319ce005c0548759003601dc0a2811b0a0a000423e814f0efa39c2009c017055e054415a8013005a08c4258801b0442032c0a18145012642fc17d8a0f03060c541284013855e005c0a8800101d601a400e8323002600f403682b523e6482c044821f027a11f40218015030600c43b282e9024a0d9c540878f00c900c600e82af002e054400080eb00d2004c01e91f300da022400a920b0586113c10f83a908fa0c8c15a87570bda00c402081dd0e7a009c07740418a8e078c0e881cb01a6109c10a80c9150100c606f807d0e5202741b1899a803b004c00b82af02a20004075803d00da001c15a91f32416022410f813d058611f402180150752060c194827b0562093c394881b01a5004e0a880eb02a20abc00b8001000e0ad40348143027a029406f801300de283c0cf8183003611f4041811703560942009c2af002e01a40a191c302790006155825700d600740008017000e0abc0a882b5009200c40208757062e08c40468145030612cc00d812100ba28f472f801300a90106018804900820abc000806b056a054400b84b1003a01d411881450286024c0c18765141e043c17081f480eb08c40a28315020e01d4050801b1cbe04840098a3c80eb06745f2811f169900c603a82af02a2000415a808502b20ab4018408d80d600740008017055e054415a83170c3a066c1188a0f028a050c0494085804e01ac00e82af02a2000400382fb0109015602a8b36810b12c418a801b02460a1c00d4049855e05440244083815a035203ac2af04ae00040358151003a005c67380eb046204dc0a28c5480d70004030c2af044101266738000808300040a880ea803b0abc0a88001002e007407582570195000600b8007055e000412b80410eb20124054804d00c207f40358f811eda3e1c371864103d60c547b382f717a901ae15780170002095c0208049009a01840548759000e0ad432081eb00ba0c547ca82a11ed5018605483b103fa01667b88f6f02623db2026cf791eee04c47ba404980820544030804900d6013400d87590eba005c15a812100c628f4012818d0f0e2b72026c06b009201043ac8001002e0ad402c8063009a094c087406b82a2006c15782b50242048c03a804d048628f2026c041055e005c12b8759009a07ac3ae8001055a020c0fe82a505761ddc0bd8343068e48740bf827700d5013603b811b028a14140268e6a8107010409180490eba095c15782b503ee190401b805d01d205ac048821d176501d6090804900c201043ac875d04ae000400b82af056a0c541c782c100ea094c08781eb00a501d615782b500ea28f2024c06100821d741578151056a060c259801b024228f4024807580260152024c04104ae060c15a81510036048451e875d096601843ac8001002e0abc03a8107168a157c0244075802e1d640a8801b03060ad40908a3d02461d7425982af0aba0124599878f0c822a3a031c0630a0a40340a18f2e80c7404c0a18f3680a7014c08d40498996189418a838f00c6139c43a885703d601dc08d81450a0a0122031c0f502860af4764807680c3001c0a880610306006c0908a3480c3054400d82af002e000412b80410eba01840418759000e054415a812300ea018c15280270eee009402e838f080e08e2041c017000e)) (q (ReplayFast.packedGroup 5 0x54400e80e1009e008c34a801f0006006c3b7812300290076157825700021d6c3b181690e0a05041658039003e03f400e83370306286a007c2b5055e00043b18257000a00440138151001e013c34a86f70006008c7e7825700021d8c1578021003d008e03980228043095c0008763055e1d6c0cb815100361d842828123209e1dbc00ac331152100460fc809f0e01003e12b80010ec60abc0a882b5001e049c070400f800a095c000875b0ec60abc0a882b5001e1c0437b801b0022005c14e8669242500460938014801f095c15782b50d2a005c008800f014e314a008cc5502823462007c2b5055e1a5400b800d04ae00043ad876302a2003c008823b217e005200bc00102a209d2008c2b5055e1a54006801119323b4c0ad825700021d6c3b181510306007414f801b04da0a6c00ac197003e0504040400f866e0002002c25700021d843b182af056a00143b382a50342016c06f817b004a12cc1a480150052003c34a800d002217bc88c815b01c20a7c14d826c802b00043b080050966009406f82570ec60abc0a882b5002a005c0758066802f005c08a8056802f01fc0b7811503f5005600080050ec2009412b8763055e005403f8013005a08840654015800a00043b084b3004a0aec06f805b04ae0ad400a8001055e07e412b87610eb61d8c15a816d03e605ac7d683f3002e2a040ae8a5706ca088c78f40178dbe1b14175884d20090056715800f86521e2c0ae4005800a061416e4005801e05440758005055e054400782b5002a1a5400b801d04ae00043b180830195007600081510075005e19c8000802b0abc0a8800d217d003e002801704ae0abc0008763005a0ad434a804f01c23b4c0ad861502a20a7c00e8015030a0cdc007401584ae0abc0008763005a013c07082b502a2005400f8083066a0cbc085823a803f026401a401d802202ac0e990c0802f001412b80010ec60abc0a882b5013e006c003800b066e0cc419c803d027a0484091800f030600ca007c15d00ca1e3c1944005800a005c00f8001055e07e412b87610ec6054415a801b000e002c19b833103e6091c0078045031e09fc01e813d08fa1dbc02f8123036d003e00082af03f20ce4198800704ae1d8c0448019001e0074062400f82a2003a00fc017000a054401f801f001f006c00082af03ce07e43ad8763032e095c3b08151056a001c0059181066e0cc419c81f31502030401091190b9e16c42d986af001e00bc07f8160805f3d547a08f171e9608a47a8400f8e0a0b2c007850502463c4479f8f1d05523cf2010c18f059604f200fc03f00020abc0fc82570ec60314003808906620ce400c801d82a2) (q (ReplayFast.packedGroup 4 0x43b1802d001604f40048761031e1d6c00780070262138c82b870500720042003c0010ec6000c12b802d000e00243ad81510506006a008c00904ae000c0008763005a1d6c15781510036001c14181f302623f02007c0010ec6000c1578257005a002c09e80090ec2063c3ad903105be1c14271803903e605aa004c2af04ae00040018763005a07e4004814b05d604cc2ff8761031e174c00286bb0c4e228c35a800f03ce0b6a007c2af00021d8c12b875b05be05440818155007a003c772400980021d8c3b0800304ae0abc0c785d3005a07e400286bb0eb60544004816505be3ff42fe862711461ad40f38fe50206055401e8ee9001f05dc01d4009805a40bc17e85fd0ba6189c45288a321a21ad400481e723023f7c0aa8ee2801300fc0218ea711923ee2001c25700021d6c15a82af0ec60014008800902d2003c07386bb0ec20c6c00a8017029617f47398e410e0a174c04b8119114a229c070814d228623ac02787cd00961a5441d828100061dbc38f83970efe033a00bc005001e002412b8001002a1d8c15a80111cda095c00082b5055e1d8c008801700961a54909829d0cd21bda00bc00104ae1d6c3b182af02d2054400b81a50035005612b8001056a0abc3b1801101ce1d840a981131f8204a412b8001056a0abc3b18011004e) (ReplayFast.packedGroup 3 0x12b80010ec21d6c3b182af02a2001435d8003000e12c4004828d0016003c008801301960054089818b001a3f8200ac44302ca1df4732401380c2001a008c2af02a23f3c003400f8baa174c1078113206d00362fe8627224a040a005c2af02a2001c7e780010ec6000c0058151055e095c002800700121d6c146877d2079002e1578151000e42fc0028151055e000c12b80010ec6001c004875b051a002c0b78fcf0efa3a0a005c00300021d8c12b8151055e0014003800900f6032c00680191cee095c0008763055e0ad40098337022100260fc80710055001e00182af04ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34652 : (runProg 6 (evenMask 217) (s34652,get4 s34652 0) p34652).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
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
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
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
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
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
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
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
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h63 h64 h72 h76 h80 h84 h103 h108 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34652 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3531,Z7661,(R u1 Z3 1)⟩,⟨(R u84 Z1036 84),Z4666,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1813 u103 103),Z5748,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2579 49),Z6660,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u12 Z156 12),Z3722,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1201,(R (R Z4834 u8 8) u72 72),Z1201,Z1201⟩,⟨Z1975,Z6062,Z1975,Z1975⟩,⟨Z2775,Z6869,Z2775,Z2775⟩⟩,⟨⟨Z478,(R (R Z3996 u8 8) u72 72),Z478,Z478⟩,⟨Z1380,Z5150,Z1380,Z1380⟩,⟨Z2189,Z6238,Z2189,Z2189⟩,⟨(R Z2892 u128 128),Z7183,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u80 Z806 80),Z4334,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1531 93),Z5510,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2393 45),Z6470,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7354,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3578,Z7710,(R u65 Z30 65)⟩,⟨Z1106,(R (R Z4759 u8 8) u72 72),Z1106,Z1106⟩,⟨Z1845,Z5858,Z1845,Z1845⟩,⟨(R u113 Z2617 113),Z6748,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3774,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u84 Z1238 84),(R (R Z4857 u8 8) u72 72),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2033,Z6104,Z2033,Z2033⟩,⟨(R u63 Z2802 63),Z6950,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4028 u8 8) u72 72),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u12 Z1419 12),Z5236,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6276,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R Z2970 u60 60),Z7232,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z883,Z4416,Z883,Z883⟩,⟨(R u93 Z1580 93),Z5547,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2491 49),Z6510,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3328,Z7492,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,Z7757,(R u65 Z63 65)⟩,⟨Z1141,(R (R Z4779 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u108 Z1861 108),Z5980,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u124 (R u84 Z2672 84) 124),Z6797,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩⟩,⟨⟨Z315,Z3837,Z315,Z315⟩,⟨Z1309,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1309,Z1309⟩,⟨(R (R Z2079 u72 72) u103 103),Z6146,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2843,Z7054,Z2843,Z2843⟩⟩,⟨⟨(R u12 Z567 12),Z4146,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5278,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2317 109),Z6378,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u63 Z3011 63),Z7262,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R Z957 u20 20),Z4500,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5615,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),Z6550,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3380,Z7533,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3675,Z7805,(R u1 Z100 1)⟩,⟨Z1166,(R (R Z4816 u8 8) u72 72),Z1166,Z1166⟩,⟨Z1945,Z6016,Z1945,Z1945⟩,⟨Z2749,Z6842,Z2749,Z2749⟩⟩,⟨⟨Z406,Z3880,Z406,Z406⟩,⟨Z1353,Z5093,Z1353,Z1353⟩,⟨Z2154,Z6192,Z2154,Z2154⟩,⟨Z2859,Z7126,Z2859,Z2859⟩⟩,⟨⟨(R Z693 u16 16),Z4219,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1499 93),Z5439,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2336 45),Z6428,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7312,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R u84 Z1020 84),Z4568,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1751,(R Z5685 u103 103),Z1751,Z1751⟩,⟨(R u49 Z2531 49),Z6590,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3464,Z7589,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3542,Z7673,(R u1 Z11 1)⟩,⟨(R u84 Z1040 84),Z4687,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1818,Z5772,Z1818,Z1818⟩,⟨(R u49 Z2589 49),Z6668,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3737,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1216,(R (R Z4840 u8 8) u72 72),Z1216,Z1216⟩,⟨Z1983,Z6070,Z1983,Z1983⟩,⟨Z2780,Z6876,Z2780,Z2780⟩⟩,⟨⟨Z505,(R (R Z4007 u8 8) u72 72),Z505,Z505⟩,⟨Z1395,(R Z5168 u103 103),Z1395,Z1395⟩,⟨(R Z2212 u44 44),Z6248,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u113 Z2921 113),Z7205,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4354,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1535 93),Z5521,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2397 45),Z6478,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u64 (R u63 Z3272 63) 64),Z7362,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3585,Z7735,Z35⟩,⟨Z1112,(R (R Z4763 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u108 Z1849 108),Z5890,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2651 u20 20),Z6755,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z282,Z3797,Z282,Z282⟩,⟨(R Z1251 u72 72),(R (R Z4862 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2041,Z6114,Z2041,Z2041⟩,⟨Z2810,Z6996,Z2810,Z2810⟩⟩,⟨⟨Z531,(R (R Z4034 u8 8) u72 72),Z531,Z531⟩,⟨(R u84 Z1441 84),Z5245,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6286,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u124 Z2976 124),Z7240,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z907 u20 20),Z4435,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1591 93),Z5557,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2497 49),Z6518,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3339,Z7502,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,Z7770,(R u65 Z67 65)⟩,⟨Z1145,(R (R Z4800 u8 8) u72 72),Z1145,Z1145⟩,⟨(R u45 Z1873 45),Z5988,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2682 49),Z6819,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z322 u8 8),Z3848,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1323,(R (R Z4884 u8 8) u72 72),Z1323,Z1323⟩,⟨Z2083,Z6156,Z2083,Z2083⟩,⟨Z2847,Z7082,Z2847,Z2847⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4166,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1487 93),(R Z5290 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),Z6394,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3028 124),Z7268,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z962,(R Z4521 u103 103),Z962,Z962⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5632,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),Z6558,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3410,Z7537,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3689,Z7810,(R u1 Z104 1)⟩,⟨Z1174,(R (R Z4820 u8 8) u72 72),Z1174,Z1174⟩,⟨Z1957,Z6030,Z1957,Z1957⟩,⟨Z2756,Z6846,Z2756,Z2756⟩⟩,⟨⟨Z429,Z3885,Z429,Z429⟩,⟨Z1357,Z5115,Z1357,Z1357⟩,⟨(R Z2159 u44 44),Z6200,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2870,Z7137,Z2870,Z2870⟩⟩,⟨⟨(R u80 Z709 80),Z4239,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1503 29),Z5460,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2357 109),Z6436,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7323,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z1024 84),(R Z4590 u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1762,(R Z5717 u103 103),Z1762,Z1762⟩,⟨(R u113 Z2551 113),Z6606,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3489,Z7603,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,Z7691,(R u65 Z21 65)⟩,⟨(R u93 Z1076 93),Z4704,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1824,Z5796,Z1824,Z1824⟩,⟨(R u113 Z2603 113),Z6680,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z4847 u8 8) u72 72),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z1990,Z6082,Z1990,Z1990⟩,⟨Z2784,Z6907,Z2784,Z2784⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4014 u8 8) u72 72),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1408,Z5176,Z1408,Z1408⟩,⟨(R u108 Z2219 108),Z6256,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u113 Z2939 113),Z7218,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4380,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1556 29),Z5528,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2421 109),Z6486,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3284 64),Z7372,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,Z7742,(R u1 Z39 1)⟩,⟨Z1124,(R (R Z4770 u8 8) u72 72),Z1124,Z1124⟩,⟨(R u108 Z1853 108),Z5958,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u124 Z2659 124),Z6760,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R Z294 u72 72),Z3811,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1281 93),(R (R (R Z4868 u8 8) u72 72) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2053 u8 8),Z6124,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R Z2835 u127 127),Z7012,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z556,(R (R Z4043 u8 8) u72 72),Z556,Z556⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5254,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2299 45),Z6358,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2984 124),Z7249,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u84 Z922 84),Z4456,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u64 Z1624 64),Z5592,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2506 113),Z6526,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3357,Z7512,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,Z7774,(R u65 Z71 65)⟩,⟨Z1149,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1149,Z1149⟩,⟨(R Z1920 u103 103),Z5996,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2713 113),Z6829,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z340,Z3855,Z340,Z340⟩,⟨Z1330,(R (R Z4890 u8 8) u72 72),Z1330,Z1330⟩,⟨(R u109 Z2110 109),Z6172,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 Z2851 64),Z7086,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4182,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1491 93),Z5418,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),Z6408,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3035 124),Z7280,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u84 Z971 84),Z4531,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1723,Z5654,Z1723,Z1723⟩,⟨(R u49 Z2523 49),Z6570,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3452,Z7543,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3708,Z7844,(R u65 Z118 65)⟩,⟨Z1184,(R (R Z4826 u8 8) u72 72),Z1184,Z1184⟩,⟨Z1966,Z6040,Z1966,Z1966⟩,⟨Z2762,Z6852,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3980 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1362,Z5120,Z1362,Z1362⟩,⟨Z2171,Z6212,Z2171,Z2171⟩,⟨Z2878,Z7165,Z2878,Z2878⟩⟩,⟨⟨Z724,Z4248,Z724,Z724⟩,⟨(R u29 Z1507 29),Z5474,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2362 109),Z6450,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R Z3183 u61 61),Z7335,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u84 Z1028 84),Z4608,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1774,(R Z5725 u103 103),Z1774,Z1774⟩,⟨(R u113 Z2555 113),Z6614,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3496,Z7625,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3569,Z7703,(R u65 Z25 65)⟩,⟨Z1091,(R (R Z4754 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1831,Z5812,Z1831,Z1831⟩,⟨(R u113 Z2613 113),Z6692,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z247,Z3764,Z247,Z247⟩,⟨Z1231,(R (R Z4852 u8 8) u72 72),Z1231,Z1231⟩,⟨Z2001,Z6090,Z2001,Z2001⟩,⟨(R u63 Z2792 63),Z6913,(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u12 Z513 12),(R (R (R Z4020 u8 8) u72 72) u103 103),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1412,Z5224,Z1412,Z1412⟩,⟨(R u108 Z2225 108),Z6264,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2956,Z7227,Z2956,Z2956⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4390 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5534 u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6498,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3319,Z7390,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,Z7746,(R u1 Z43 1)⟩,⟨Z1135,(R (R Z4775 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1857,Z5966,Z1857,Z1857⟩,⟨(R u124 Z2665 124),Z6770,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z298,Z3818,Z298,Z298⟩,⟨(R u93 Z1293 93),(R (R Z4872 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2068,Z6134,Z2068,Z2068⟩,⟨(R (R Z2839 u103 103) u127 127),Z7037,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R Z561 u76 76),Z4134,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z5260 u103 103),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6368,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u124 Z2988 124),Z7257,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z927,Z4472,Z927,Z927⟩,⟨(R u80 Z1646 80),Z5601,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2510 113),Z6538,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3372,Z7522,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3661,Z7789,(R u1 Z90 1)⟩,⟨Z1158,(R (R Z4811 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1936,Z6008,Z1936,Z1936⟩,⟨Z2734,Z6834,Z2734,Z2734⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3868,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1348,(R (R Z4899 u8 8) u72 72),Z1348,Z1348⟩,⟨(R u109 Z2128 109),Z6184,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 Z2855 64),Z7092,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4202,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1495 93),Z5431,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2332 45),Z6416,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7308,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R u84 Z1016 84),Z4553,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1734,Z5673,Z1734,Z1734⟩,⟨(R u49 Z2527 49),Z6582,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3458,Z7554,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3715,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1197,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1197,Z1197⟩,⟨Z1971,Z6054,Z1971,Z1971⟩,⟨Z2771,Z6858,Z2771,Z2771⟩⟩,⟨⟨Z466,(R (R Z3990 u8 8) u72 72),Z466,Z466⟩,⟨Z1370,Z5131,Z1370,Z1370⟩,⟨(R u108 Z2178 108),Z6220,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z2888 u128 128),Z7178,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u80 Z756 80),Z4319,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1527 93),(R Z5484 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),Z6458,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3208 u128 128),Z7345,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u84 Z1032 84),(R Z4636 u103 103),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1791,Z5739,Z1791,Z1791⟩,⟨Z2575,Z6624,Z2575,Z2575⟩,⟨Z3503,Z7646,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3534,Z7662,(R u1 Z4 1)⟩,⟨(R u84 Z1037 84),Z4667,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1814 u103 103),(R Z5753 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2586 49),Z6662,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3724,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1203,(R (R Z4836 u8 8) u72 72),Z1203,Z1203⟩,⟨Z1976,Z6064,Z1976,Z1976⟩,⟨Z2776,Z6870,Z2776,Z2776⟩⟩,⟨⟨Z491,(R (R Z3998 u8 8) u72 72),Z491,Z491⟩,⟨Z1382,Z5158,Z1382,Z1382⟩,⟨Z2204,Z6242,Z2204,Z2204⟩,⟨Z2893,Z7185,Z2893,Z2893⟩⟩,⟨⟨(R u80 Z807 80),Z4336,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1532 93),Z5512,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6472,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R u64 (R u63 Z3266 63) 64),Z7356,(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,Z7718,(R u65 Z31 65)⟩,⟨Z1107,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1107,Z1107⟩,⟨(R u108 Z1846 108),Z5864,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2626,Z6751,Z2626,Z2626⟩⟩,⟨⟨(R Z269 u8 8),Z3793,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u84 Z1240 84),(R (R Z4859 u8 8) u72 72),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2035,Z6106,Z2035,Z2035⟩,⟨Z2803,Z6951,Z2803,Z2803⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4030 u8 8) u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u12 Z1425 12),Z5238,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6278,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R Z2972 u60 60),Z7235,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z904 u20 20),Z4422,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1581 93),Z5549,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2492 49),Z6512,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3333,Z7493,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,Z7759,(R u65 Z64 65)⟩,⟨Z1142,(R (R Z4780 u8 8) u72 72),Z1142,Z1142⟩,⟨(R u108 Z1862 108),Z5982,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u84 Z2673 84),Z6798,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z316,Z3842,Z316,Z316⟩,⟨Z1316,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1316,Z1316⟩,⟨(R (R Z2080 u72 72) u103 103),Z6148,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2844,Z7055,Z2844,Z2844⟩⟩,⟨⟨(R u12 Z568 12),Z4147,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1484 93),Z5279,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),Z6382,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3015,Z7263,Z3015,Z3015⟩⟩,⟨⟨(R Z958 u20 20),Z4506,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5618,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),Z6552,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3382,Z7534,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3679,Z7806,(R u1 Z101 1)⟩,⟨Z1167,(R (R Z4817 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1948,Z6020,Z1948,Z1948⟩,⟨Z2750,Z6843,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z408 1),Z3881,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1354,Z5100,Z1354,Z1354⟩,⟨Z2156,Z6194,Z2156,Z2156⟩,⟨(R u64 Z2860 64),Z7128,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4224 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1500,Z5441,Z1500,Z1500⟩,⟨(R u45 Z2337 45),Z6430,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7314,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R u84 Z1021 84),Z4574,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1759,Z5691,Z1759,Z1759⟩,⟨(R u49 Z2532 49),Z6592,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3465,Z7592,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3545,Z7680,(R u1 Z18 1)⟩,⟨(R u84 Z1041 84),Z4688,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1819,Z5777,Z1819,Z1819⟩,⟨(R u49 Z2590 49),Z6674,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z194,Z3738,Z194,Z194⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z4843 u8 8) u72 72),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1984,Z6072,Z1984,Z1984⟩,⟨Z2781,Z6887,Z2781,Z2781⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4008 u8 8) u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1404,(R Z5170 u103 103),Z1404,Z1404⟩,⟨(R Z2213 u44 44),Z6250,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u113 Z2927 113),Z7206,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4356,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1536 93),Z5522,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6480,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨(R u64 (R u63 Z3273 63) 64),Z7364,(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,Z7736,(R u1 Z36 1)⟩,⟨Z1114,(R (R Z4764 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1850,Z5942,Z1850,Z1850⟩,⟨(R (R Z2652 u20 20) u60 60),Z6756,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z290,Z3799,Z290,Z290⟩,⟨Z1254,(R (R Z4863 u8 8) u72 72),Z1254,Z1254⟩,⟨Z2042,Z6118,Z2042,Z2042⟩,⟨Z2817,Z7007,Z2817,Z2817⟩⟩,⟨⟨Z550,(R (R Z4035 u8 8) u72 72),Z550,Z550⟩,⟨(R u124 Z1443 124),Z5247,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6288,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z2978,Z7242,Z2978,Z2978⟩⟩,⟨⟨Z908,Z4442,Z908,Z908⟩,⟨(R u93 Z1593 93),Z5587,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2499 49),Z6520,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3351,Z7503,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,Z7771,(R u65 Z68 65)⟩,⟨Z1146,(R (R Z4802 u8 8) u72 72),Z1146,Z1146⟩,⟨(R u45 Z1886 45),Z5990,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2687 49),Z6820,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3849,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1327,(R (R Z4885 u8 8) u72 72),Z1327,Z1327⟩,⟨(R u45 Z2084 45),Z6162,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 Z2848 64),Z7083,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4167,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 Z1488 93),Z5294,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),Z6402,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3029 124),Z7269,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u84 Z967 84),Z4526,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5636,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),Z6560,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3432,Z7540,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3690,Z7815,(R u65 Z115 65)⟩,⟨Z1175,(R (R Z4821 u8 8) u72 72),Z1175,Z1175⟩,⟨Z1961,Z6034,Z1961,Z1961⟩,⟨Z2757,Z6848,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z434 65),Z3889,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1358,Z5116,Z1358,Z1358⟩,⟨(R Z2162 u44 44),Z6202,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2872,Z7143,Z2872,Z2872⟩⟩,⟨⟨(R u80 Z710 80),Z4240,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1504 29),Z5462,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2358 109),Z6440,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7324,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z1025 84),(R Z4592 u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1763,Z5718,Z1763,Z1763⟩,⟨(R u113 Z2552 113),Z6608,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3491,Z7607,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,Z7695,(R u65 Z22 65)⟩,⟨(R u93 Z1077 93),Z4715,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1825,Z5798,Z1825,Z1825⟩,⟨(R u113 Z2604 113),Z6681,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3758,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z4849 u8 8) u72 72),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z1994,Z6084,Z1994,Z1994⟩,⟨Z2785,Z6909,Z2785,Z2785⟩⟩,⟨⟨Z510,(R (R Z4015 u8 8) u72 72),Z510,Z510⟩,⟨Z1409,Z5188,Z1409,Z1409⟩,⟨(R u108 Z2220 108),Z6258,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2942,Z7219,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4384,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5530,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6488,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨(R u64 (R Z3290 u60 60) 64),Z7374,(R u64 (R Z3290 u60 60) 64),(R u64 (R Z3290 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,Z7743,(R u1 Z40 1)⟩,⟨Z1131,(R (R Z4772 u8 8) u72 72),Z1131,Z1131⟩,⟨Z1854,Z5960,Z1854,Z1854⟩,⟨(R u84 Z2661 84),Z6762,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z295 u72 72),Z3813,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1286 93),(R (R Z4869 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2054 u8 8),Z6128,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R Z2836 u103 103),Z7013,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z557,(R (R Z4044 u8 8) u72 72),Z557,Z557⟩,⟨(R u84 Z1450 84),Z5256,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2302 45),Z6360,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z2985 124),Z7251,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u84 Z923 84),Z4462,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1627 u16 16),Z5596,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2507 113),Z6528,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3359,Z7513,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z87,Z3649,Z7782,Z87⟩,⟨Z1151,(R (R Z4807 u8 8) u72 72),Z1151,Z1151⟩,⟨Z1924,Z5998,Z1924,Z1924⟩,⟨(R u113 Z2714 113),Z6830,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z343,Z3857,Z343,Z343⟩,⟨Z1337,(R (R Z4892 u8 8) u72 72),Z1337,Z1337⟩,⟨(R u109 Z2115 109),Z6178,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2852,Z7087,Z2852,Z2852⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4184,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1492 93),Z5420,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2329,Z6410,Z2329,Z2329⟩,⟨(R Z3051 u127 127),Z7285,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u84 Z972 84),Z4540,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1729,Z5656,Z1729,Z1729⟩,⟨(R u49 Z2524 49),Z6572,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3454,Z7544,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3710,Z7846,(R u65 Z125 65)⟩,⟨Z1193,(R (R Z4827 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1967,Z6046,Z1967,Z1967⟩,⟨Z2763,Z6853,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3982 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1365,Z5121,Z1365,Z1365⟩,⟨(R u108 Z2174 108),Z6214,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2882,Z7175,Z2882,Z2882⟩⟩,⟨⟨(R Z747 u16 16),Z4314,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1508 29),Z5476,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2363 109),Z6452,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3205 u128 128),Z7337,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u84 Z1029 84),Z4616,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1786,(R Z5728 u103 103),Z1786,Z1786⟩,⟨(R u113 Z2556 113),Z6616,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3498,Z7635,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,Z7706,(R u65 Z26 65)⟩,⟨Z1095,(R (R Z4755 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1834,(R Z5819 u103 103),Z1834,Z1834⟩,⟨(R u113 Z2614 113),Z6694,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z255,Z3765,Z255,Z255⟩,⟨(R u84 Z1232 84),(R (R Z4853 u8 8) u72 72),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2030,Z6092,Z2030,Z2030⟩,⟨(R u63 Z2795 63),Z6915,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z4022 u8 8) u72 72),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1413,Z5225,Z1413,Z1413⟩,⟨Z2235,Z6270,Z2235,Z2235⟩,⟨Z2965,Z7228,Z2965,Z2965⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4392 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1567 29),Z5535,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6500,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3320,Z7489,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,Z7754,(R u1 Z44 1)⟩,⟨Z1137,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1137,Z1137⟩,⟨(R u108 Z1858 108),Z5968,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u84 Z2667 84),Z6771,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R Z299 u72 72),Z3821,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1299 93),(R (R Z4874 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2070,Z6136,Z2070,Z2070⟩,⟨Z2840,Z7039,Z2840,Z2840⟩⟩,⟨⟨(R Z562 u76 76),Z4136,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1470 29),Z5261,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2314 109),Z6369,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2991,Z7259,Z2991,Z2991⟩⟩,⟨⟨Z934,Z4476,Z934,Z934⟩,⟨(R u80 Z1649 80),Z5604,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2511 113),Z6540,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3373,Z7523,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3671,Z7794,(R u1 Z91 1)⟩,⟨Z1160,(R (R Z4813 u8 8) u72 72),Z1160,Z1160⟩,⟨Z1937,Z6010,Z1937,Z1937⟩,⟨Z2742,Z6837,Z2742,Z2742⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3874,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1349,Z5062,Z1349,Z1349⟩,⟨Z2133,Z6186,Z2133,Z2133⟩,⟨Z2856,Z7093,Z2856,Z2856⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4206,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),Z5434,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2333 45),Z6418,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7309,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R u84 Z1017 84),Z4556,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1735,Z5674,Z1735,Z1735⟩,⟨(R u49 Z2528 49),Z6584,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3460,Z7555,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1198,(R (R Z4831 u8 8) u72 72),Z1198,Z1198⟩,⟨Z1972,Z6056,Z1972,Z1972⟩,⟨Z2772,Z6859,Z2772,Z2772⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z3991 u8 8) u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1374,Z5132,Z1374,Z1374⟩,⟨Z2180,Z6222,Z2180,Z2180⟩,⟨Z2889,Z7179,Z2889,Z2889⟩⟩,⟨⟨(R u80 Z757 80),Z4330,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1528 93),(R Z5486 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2384 45),Z6460,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3209,Z7347,Z3209,Z3209⟩⟩,⟨⟨(R u84 Z1033 84),(R Z4644 u103 103),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1799,Z5741,Z1799,Z1799⟩,⟨(R u49 Z2576 49),Z6654,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3505,Z7648,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3536,Z7663,(R u1 Z6 1)⟩,⟨(R u84 Z1038 84),Z4679,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1815,Z5757,Z1815,Z1815⟩,⟨(R u49 Z2587 49),Z6664,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3733,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1205,(R (R Z4838 u8 8) u72 72),Z1205,Z1205⟩,⟨Z1978,Z6066,Z1978,Z1978⟩,⟨Z2777,Z6871,Z2777,Z2777⟩⟩,⟨⟨Z502,(R (R Z4000 u8 8) u72 72),Z502,Z502⟩,⟨Z1383,Z5161,Z1383,Z1383⟩,⟨Z2209,Z6244,Z2209,Z2209⟩,⟨(R u49 Z2895 49),Z7202,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4338 u103 103),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1533 93),Z5517,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2395 45),Z6474,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 (R u63 Z3267 63) 64),Z7357,(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3581,Z7725,(R u65 Z32 65)⟩,⟨Z1108,(R (R Z4761 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1847,Z5874,Z1847,Z1847⟩,⟨Z2628,Z6753,Z2628,Z2628⟩⟩,⟨⟨(R Z270 u8 8),Z3794,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1242,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1242,Z1242⟩,⟨Z2036,Z6108,Z2036,Z2036⟩,⟨(R u63 Z2805 63),Z6953,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z524,(R (R Z4031 u8 8) u72 72),Z524,Z524⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5239 u103 103),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6280,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u124 Z2973 124),Z7238,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z905 u20 20),Z4426,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1582 93),Z5552,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2494 49),Z6514,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3335,Z7495,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,Z7760,(R u65 Z65 65)⟩,⟨Z1143,(R (R Z4782 u8 8) u72 72),Z1143,Z1143⟩,⟨(R u108 Z1864 108),Z5984,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6809,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z320,Z3843,Z320,Z320⟩,⟨Z1321,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1321,Z1321⟩,⟨(R (R Z2081 u72 72) u103 103),Z6150,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u64 Z2845 64),Z7057,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u12 Z573 12),Z4155,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1485 93),Z5283,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),Z6386,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u63 Z3018 63),Z7266,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z959 u20 20),Z4508,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5621,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2516 113),Z6554,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3384,Z7535,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3682,Z7808,(R u1 Z102 1)⟩,⟨Z1170,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1170,Z1170⟩,⟨Z1951,Z6022,Z1951,Z1951⟩,⟨Z2754,Z6844,Z2754,Z2754⟩⟩,⟨⟨(R u1 Z414 1),Z3882,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1355,Z5104,Z1355,Z1355⟩,⟨(R Z2157 u44 44),Z6196,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2867,Z7129,Z2867,Z2867⟩⟩,⟨⟨(R Z695 u16 16),Z4227,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1501 29),Z5455,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),Z6432,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7318,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u84 Z1022 84),Z4576,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1760,Z5694,Z1760,Z1760⟩,⟨(R u113 Z2549 113),Z6594,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3467,Z7597,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,Z7688,(R u65 Z19 65)⟩,⟨Z1042,Z4694,Z1042,Z1042⟩,⟨Z1821,Z5784,Z1821,Z1821⟩,⟨(R u49 Z2591 49),Z6676,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3739,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1223 u20 20),(R (R Z4844 u8 8) u72 72),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1987,Z6078,Z1987,Z1987⟩,⟨Z2782,Z6901,Z2782,Z2782⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4010 u8 8) u72 72),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1406,Z5172,Z1406,Z1406⟩,⟨(R Z2214 u44 44),Z6252,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u113 Z2928 113),Z7207,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4363,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1554 29),Z5523,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2409 109),Z6482,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 (R u63 Z3274 63) 64),Z7368,(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,Z7738,(R u1 Z37 1)⟩,⟨Z1119,(R (R Z4766 u8 8) u72 72),Z1119,Z1119⟩,⟨Z1851,Z5954,Z1851,Z1851⟩,⟨(R (R Z2653 u20 20) u60 60),Z6758,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z291,Z3800,Z291,Z291⟩,⟨(R u29 Z1255 29),(R (R Z4864 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2044,Z6120,Z2044,Z2044⟩,⟨Z2820,Z7010,Z2820,Z2820⟩⟩,⟨⟨Z551,(R (R Z4036 u8 8) u72 72),Z551,Z551⟩,⟨(R u84 Z1444 84),Z5249,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6350,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z2982,Z7243,Z2982,Z2982⟩⟩,⟨⟨(R u84 Z920 84),Z4446,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1604 u127 127),Z5589,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2503 49),Z6522,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3352,Z7504,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,Z7772,(R u65 Z69 65)⟩,⟨Z1147,(R (R Z4803 u8 8) u72 72),Z1147,Z1147⟩,⟨Z1894,Z5992,Z1894,Z1894⟩,⟨(R Z2705 u61 61),Z6821,(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R Z324 u8 8),Z3850,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1328,(R (R Z4887 u8 8) u72 72),Z1328,Z1328⟩,⟨(R u45 Z2090 45),Z6164,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u64 Z2849 64),Z7084,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4175,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u93 Z1489 93),Z5299,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),Z6404,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3033 124),Z7270,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u84 Z968 84),Z4527,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5648,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),Z6562,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3434,Z7541,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3691,Z7833,(R u65 Z116 65)⟩,⟨Z1180,(R (R Z4822 u8 8) u72 72),Z1180,Z1180⟩,⟨Z1962,Z6036,Z1962,Z1962⟩,⟨Z2758,Z6850,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3978 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1359,Z5117,Z1359,Z1359⟩,⟨(R u108 Z2164 108),Z6204,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2873,Z7147,Z2873,Z2873⟩⟩,⟨⟨Z715,Z4246,Z715,Z715⟩,⟨(R u29 Z1505 29),(R Z5465 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2359 109),Z6442,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3158,Z7333,Z3158,Z3158⟩⟩,⟨⟨(R u84 Z1026 84),Z4595,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1765,Z5721,Z1765,Z1765⟩,⟨(R u113 Z2553 113),Z6610,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3493,Z7610,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,Z7697,(R u65 Z23 65)⟩,⟨(R u93 Z1082 93),Z4716,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1828,Z5800,Z1828,Z1828⟩,⟨(R u113 Z2605 113),Z6682,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3759,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1228 84),(R (R Z4850 u8 8) u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1995,Z6086,Z1995,Z1995⟩,⟨Z2786,Z6911,Z2786,Z2786⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4016 u8 8) u72 72),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1410,Z5211,Z1410,Z1410⟩,⟨(R u108 Z2223 108),Z6260,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2946,Z7221,Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4386,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1564 29),Z5532,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,Z6494,Z2435,Z2435⟩,⟨Z3317,Z7375,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,Z7744,(R u1 Z41 1)⟩,⟨Z1133,(R (R Z4773 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u108 Z1855 108),Z5962,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6766,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R Z296 u72 72),Z3816,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1287 93),(R (R Z4870 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2055 u8 8),Z6130,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7022,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z559 u76 76),Z4123,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u124 Z1452 124),Z5258,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2306 45),Z6362,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z2986 124),Z7252,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u84 Z924 84),Z4463,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u80 Z1638 80),Z5599,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2508 113),Z6534,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3365,Z7514,Z3365,Z3365⟩⟩⟩,⟨⟨⟨Z88,Z3651,Z7784,Z88⟩,⟨Z1154,(R (R Z4808 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1925,Z6000,Z1925,Z1925⟩,⟨(R u113 Z2719 113),Z6831,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3861,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1341,(R (R Z4894 u8 8) u72 72),Z1341,Z1341⟩,⟨(R u109 Z2121 109),Z6180,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2853,Z7089,Z2853,Z2853⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4194,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1493 93),Z5422,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),Z6412,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3080 124),Z7287,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z980,Z4546,Z980,Z980⟩,⟨Z1730,Z5659,Z1730,Z1730⟩,⟨(R u49 Z2525 49),Z6578,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3455,Z7552,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3712,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1195,(R (R Z4828 u8 8) u72 72),Z1195,Z1195⟩,⟨Z1968,Z6050,Z1968,Z1968⟩,⟨Z2764,Z6854,Z2764,Z2764⟩⟩,⟨⟨Z459,(R (R Z3983 u8 8) u72 72),Z459,Z459⟩,⟨Z1368,Z5125,Z1368,Z1368⟩,⟨(R u108 Z2176 108),Z6216,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2885,Z7176,Z2885,Z2885⟩⟩,⟨⟨(R Z748 u16 16),Z4316,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1509 29),Z5477,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2364 109),Z6454,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3206 u128 128),Z7343,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u84 Z1030 84),(R Z4627 u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1788,(R Z5730 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2557 113),Z6618,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3500,Z7643,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,Z7707,(R u65 Z27 65)⟩,⟨Z1096,(R (R Z4757 u8 8) u72 72),Z1096,Z1096⟩,⟨Z1837,(R Z5833 u103 103),Z1837,Z1837⟩,⟨(R u113 Z2615 113),Z6696,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z256,Z3767,Z256,Z256⟩,⟨(R u84 Z1234 84),(R (R Z4854 u8 8) u72 72),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2031,Z6094,Z2031,Z2031⟩,⟨(R u63 Z2796 63),Z6946,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u12 Z517 12),(R (R Z4023 u8 8) u72 72),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1414,Z5226,Z1414,Z1414⟩,⟨Z2241,Z6272,Z2241,Z2241⟩,⟨(R Z2967 u60 60),Z7229,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4408,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5538,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6502,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3325,Z7490,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,Z7755,(R u1 Z45 1)⟩,⟨Z1138,(R (R Z4777 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u108 Z1859 108),Z5974,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z6773,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z300,Z3823,Z300,Z300⟩,⟨Z1304,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1304,Z1304⟩,⟨Z2073,Z6138,Z2073,Z2073⟩,⟨Z2841,Z7045,Z2841,Z2841⟩⟩,⟨⟨(R Z563 u76 76),Z4138,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1473 29),Z5264,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),Z6372,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2997,Z7260,Z2997,Z2997⟩⟩,⟨⟨Z936,Z4490,Z936,Z936⟩,⟨(R Z1654 u128 128),Z5608,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2512 113),Z6546,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3375,Z7525,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3672,Z7803,(R u1 Z92 1)⟩,⟨Z1161,(R (R Z4814 u8 8) u72 72),Z1161,Z1161⟩,⟨Z1940,Z6012,Z1940,Z1940⟩,⟨Z2743,Z6839,Z2743,Z2743⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3875,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1350,Z5071,Z1350,Z1350⟩,⟨Z2136,Z6188,Z2136,Z2136⟩,⟨(R u64 Z2857 64),Z7096,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4210,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),Z5436,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),Z6420,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7310,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨(R u84 Z1018 84),(R Z4558 u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1736,Z5678,Z1736,Z1736⟩,⟨(R u49 Z2529 49),Z6586,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3462,Z7559,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3718,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1199,(R (R Z4832 u8 8) u72 72),Z1199,Z1199⟩,⟨Z1973,Z6058,Z1973,Z1973⟩,⟨Z2773,Z6860,Z2773,Z2773⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z3992 u8 8) u72 72),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1375,Z5141,Z1375,Z1375⟩,⟨Z2182,Z6224,Z2182,Z2182⟩,⟨(R Z2890 u128 128),Z7180,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z768,Z4332,Z768,Z768⟩,⟨(R u93 Z1529 93),Z5504,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6462,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R u64 (R u63 Z3216 63) 64),Z7348,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨(R u84 Z1034 84),Z4651,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1811,Z5743,Z1811,Z1811⟩,⟨(R u49 Z2577 49),Z6656,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3506,Z7652,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3540,Z7665,(R u1 Z8 1)⟩,⟨(R u84 Z1039 84),Z4686,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1817 u103 103),(R Z5766 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2588 49),Z6666,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3735,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1210,(R (R Z4839 u8 8) u72 72),Z1210,Z1210⟩,⟨Z1982,Z6068,Z1982,Z1982⟩,⟨Z2778,Z6872,Z2778,Z2778⟩⟩,⟨⟨Z504,(R (R Z4006 u8 8) u72 72),Z504,Z504⟩,⟨Z1394,Z5163,Z1394,Z1394⟩,⟨(R Z2211 u44 44),Z6246,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2916 u61 61),Z7203,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u80 Z819 80),(R Z4340 u103 103),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1534 93),Z5519,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6476,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨(R u64 (R u63 Z3268 63) 64),Z7360,(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3582,Z7733,(R u65 Z34 65)⟩,⟨Z1111,(R (R Z4762 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1848,Z5886,Z1848,Z1848⟩,⟨(R (R Z2650 u20 20) u60 60),Z6754,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R Z273 u8 8),Z3795,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u84 Z1245 84),(R (R Z4861 u8 8) u72 72),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2038,Z6113,Z2038,Z2038⟩,⟨(R u63 Z2807 63),Z6992,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z528,(R (R Z4032 u8 8) u72 72),Z528,Z528⟩,⟨Z1440,Z5243,Z1440,Z1440⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6284,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 Z2975 124),Z7239,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z906 u20 20),Z4430,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1590 93),Z5555,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2496 49),Z6516,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3337,Z7501,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,Z7761,(R u65 Z66 65)⟩,⟨Z1144,(R (R Z4799 u8 8) u72 72),Z1144,Z1144⟩,⟨Z1867,Z5986,Z1867,Z1867⟩,⟨Z2681,Z6810,Z2681,Z2681⟩⟩,⟨⟨(R Z321 u8 8),Z3847,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1322,(R (R Z4883 u8 8) u72 72),Z1322,Z1322⟩,⟨(R Z2082 u72 72),Z6154,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2846,Z7066,Z2846,Z2846⟩⟩,⟨⟨(R u12 Z579 12),Z4156,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1486 93),(R Z5288 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),Z6392,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3023 u60 60),Z7267,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z960 u20 20),Z4516,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5623,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2517 113),Z6556,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3385,Z7536,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3684,Z7809,(R u1 Z103 1)⟩,⟨Z1172,(R (R Z4819 u8 8) u72 72),Z1172,Z1172⟩,⟨Z1956,Z6024,Z1956,Z1956⟩,⟨Z2755,Z6845,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z415 1),Z3884,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1356,Z5105,Z1356,Z1356⟩,⟨(R Z2158 u44 44),Z6198,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2869,Z7132,Z2869,Z2869⟩⟩,⟨⟨(R u80 Z708 80),Z4231,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1502 29),(R Z5456 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2339 45),Z6434,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7322,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u84 Z1023 84),Z4584,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1761,Z5696,Z1761,Z1761⟩,⟨(R u113 Z2550 113),Z6596,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3488,Z7599,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,Z7689,(R u65 Z20 65)⟩,⟨(R u29 Z1044 29),Z4696,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1822,(R Z5792 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2602 113),Z6678,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z218,Z3741,Z218,Z218⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z4845 u8 8) u72 72),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z1989,Z6080,Z1989,Z1989⟩,⟨Z2783,Z6906,Z2783,Z2783⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4012 u8 8) u72 72),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1407,Z5174,Z1407,Z1407⟩,⟨(R u108 Z2217 108),Z6254,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u113 Z2933 113),Z7209,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4364,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1555 29),Z5525,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2412 109),Z6484,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3279 64),Z7371,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3594,Z7739,(R u1 Z38 1)⟩,⟨Z1120,(R (R Z4769 u8 8) u72 72),Z1120,Z1120⟩,⟨(R u108 Z1852 108),Z5956,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6759,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z293,Z3803,Z293,Z293⟩,⟨(R u29 Z1261 29),(R (R Z4866 u8 8) u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2047,Z6122,Z2047,Z2047⟩,⟨(R (R Z2834 u103 103) u127 127),Z7011,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z555,(R (R Z4042 u8 8) u72 72),Z555,Z555⟩,⟨(R u124 Z1446 124),(R Z5250 u103 103),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2298 45),Z6354,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z2983 124),Z7248,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u84 Z921 84),Z4455,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1606,Z5591,Z1606,Z1606⟩,⟨(R u49 Z2505 49),Z6524,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3353,Z7506,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,Z7773,(R u65 Z70 65)⟩,⟨Z1148,(R (R Z4804 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u109 Z1905 109),Z5994,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2708 113),Z6825,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3854,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1329,(R (R Z4889 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u45 Z2095 45),Z6170,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2850,Z7085,Z2850,Z2850⟩⟩,⟨⟨Z618,Z4176,Z618,Z618⟩,⟨(R u93 Z1490 93),Z5308,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),Z6406,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3034 124),Z7278,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u84 Z969 84),Z4530,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1712,Z5653,Z1712,Z1712⟩,⟨Z2522,Z6564,Z2522,Z2522⟩,⟨Z3451,Z7542,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3707,Z7835,(R u65 Z117 65)⟩,⟨Z1181,(R (R Z4824 u8 8) u72 72),Z1181,Z1181⟩,⟨Z1963,Z6038,Z1963,Z1963⟩,⟨Z2760,Z6851,Z2760,Z2760⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3979 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1360,Z5118,Z1360,Z1360⟩,⟨(R u108 Z2165 108),Z6210,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2876,Z7150,Z2876,Z2876⟩⟩,⟨⟨Z722,Z4247,Z722,Z722⟩,⟨(R u29 Z1506 29),Z5471,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2361 109),Z6444,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3169 64),Z7334,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u84 Z1027 84),Z4599,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1770,Z5723,Z1770,Z1770⟩,⟨(R u113 Z2554 113),Z6612,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3495,Z7618,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,Z7699,(R u65 Z24 65)⟩,⟨(R u93 Z1083 93),(R (R Z4753 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1830,Z5805,Z1830,Z1830⟩,⟨(R u113 Z2612 113),Z6684,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z244,Z3763,Z244,Z244⟩,⟨Z1229,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1229,Z1229⟩,⟨Z1996,Z6088,Z1996,Z1996⟩,⟨Z2787,Z6912,Z2787,Z2787⟩⟩,⟨⟨Z512,(R (R (R Z4018 u8 8) u72 72) u103 103),Z512,Z512⟩,⟨Z1411,Z5213,Z1411,Z1411⟩,⟨(R u108 Z2224 108),Z6262,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2953,Z7224,Z2953,Z2953⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4388,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1565 29),Z5533,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6496,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3318,Z7383,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3614,Z7745,(R u1 Z42 1)⟩,⟨Z1134,(R (R Z4774 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1856,Z5964,Z1856,Z1856⟩,⟨(R u84 Z2664 84),Z6769,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z297 u72 72),Z3817,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1292 93),(R (R Z4871 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2056 u8 8),Z6132,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7029,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z560 u76 76),Z4130,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5259,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2308 45),Z6366,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z2987 124),Z7255,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u84 Z925 84),Z4470,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u80 Z1640 80),(R Z5600 u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2509 113),Z6536,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3366,Z7516,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3656,Z7785,(R u1 Z89 1)⟩,⟨Z1155,(R (R Z4809 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1931,Z6006,Z1931,Z1931⟩,⟨Z2731,Z6833,Z2731,Z2731⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3866,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1347,(R (R Z4896 u8 8) u72 72),Z1347,Z1347⟩,⟨(R u109 Z2122 109),Z6182,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z2854 64),Z7091,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4196,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1494 93),(R Z5423 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2331 45),Z6414,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7307,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z988,Z4548,Z988,Z988⟩,⟨Z1733,Z5661,Z1733,Z1733⟩,⟨(R u49 Z2526 49),Z6580,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3456,Z7553,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3713,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1196,(R (R Z4829 u8 8) u72 72),Z1196,Z1196⟩,⟨Z1969,Z6052,Z1969,Z1969⟩,⟨Z2768,Z6857,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z3984 u8 8) u72 72),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1369,Z5127,Z1369,Z1369⟩,⟨(R u108 Z2177 108),Z6218,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z2887 u128 128),Z7177,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u80 Z755 80),Z4318,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1510 29),Z5479,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2365 109),Z6456,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3207 u128 128),Z7344,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u84 Z1031 84),(R Z4628 u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1789,Z5734,Z1789,Z1789⟩,⟨(R u113 Z2558 113),Z6620,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3501,Z7644,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,Z7709,(R u65 Z28 65)⟩,⟨Z1101,(R (R Z4758 u8 8) u72 72),Z1101,Z1101⟩,⟨(R Z1842 u44 44),Z5848,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u113 Z2616 113),Z6704,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z267,Z3773,Z267,Z267⟩,⟨Z1236,(R (R Z4855 u8 8) u72 72),Z1236,Z1236⟩,⟨Z2032,Z6096,Z2032,Z2032⟩,⟨Z2797,Z6949,Z2797,Z2797⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4027 u8 8) u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u12 Z1416 12),Z5228,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u108 Z2269 108),Z6274,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z2968 u60 60),Z7230,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4415,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5540,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2490 49),Z6504,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3326,Z7491,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,Z7756,(R u65 Z62 65)⟩,⟨Z1140,(R (R Z4778 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1860,Z5978,Z1860,Z1860⟩,⟨(R u124 Z2671 124),Z6774,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z314,Z3830,Z314,Z314⟩,⟨Z1307,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1307,Z1307⟩,⟨(R (R Z2078 u72 72) u103 103),Z6140,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u64 Z2842 64),Z7047,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z564,Z4142,Z564,Z564⟩,⟨(R u29 Z1477 29),Z5266,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),Z6377,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2999,Z7261,Z2999,Z2999⟩⟩,⟨⟨Z953,Z4492,Z953,Z953⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5610,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),Z6548,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3378,Z7531,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3674,Z7804,(R u1 Z99 1)⟩,⟨Z1165,(R (R Z4815 u8 8) u72 72),Z1165,Z1165⟩,⟨Z1943,Z6014,Z1943,Z1943⟩,⟨Z2748,Z6840,Z2748,Z2748⟩⟩,⟨⟨(R Z352 u103 103),Z3879,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1351,Z5089,Z1351,Z1351⟩,⟨Z2145,Z6190,Z2145,Z2145⟩,⟨(R u64 Z2858 64),Z7105,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z671,Z4211,Z671,Z671⟩,⟨(R u93 Z1498 93),Z5438,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2335 45),Z6426,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3093 124),Z7311,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u84 Z1019 84),(R Z4560 u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1737,(R Z5683 u103 103),Z1737,Z1737⟩,⟨(R u49 Z2530 49),Z6588,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3463,Z7588,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z141,Z3719,Z141,Z141⟩,⟨Z1200,(R (R Z4833 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1974,Z6060,Z1974,Z1974⟩,⟨Z2774,Z6861,Z2774,Z2774⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z3994 u8 8) u72 72),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1377,Z5148,Z1377,Z1377⟩,⟨Z2187,Z6228,Z2187,Z2187⟩,⟨(R Z2891 u128 128),Z7182,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z776,Z4333,Z776,Z776⟩,⟨(R u93 Z1530 93),Z5509,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2386 45),Z6464,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 (R u63 Z3218 63) 64),Z7353,(R u64 (R u63 Z3218 63) 64),(R u64 (R u63 Z3218 63) 64)⟩⟩,⟨⟨(R u84 Z1035 84),Z4659,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1812 u103 103),Z5745,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2578 49),Z6658,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3527,Z7658,Z3527,Z3527⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34652 ok34652)
