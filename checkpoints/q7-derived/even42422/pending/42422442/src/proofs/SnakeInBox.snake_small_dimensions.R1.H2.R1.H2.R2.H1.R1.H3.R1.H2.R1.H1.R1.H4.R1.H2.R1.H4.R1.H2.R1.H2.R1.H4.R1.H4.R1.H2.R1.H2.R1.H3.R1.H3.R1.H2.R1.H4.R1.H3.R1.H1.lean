import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s30028 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260743) (lf 57349) (lf 57349)) (node (lf 1044931881714614408) (lf 94568469331996) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 48933166948361) (lf 936838890701586468) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925315) (lf 6125057705276382412822) (lf 1925315) (lf 1925315))) (node (node (lf 4899086345) (lf 3187075) (lf 4899086345) (lf 4899086345)) (node (lf 62125695688749) (lf 100067101294636) (lf 62125695688749) (lf 62125695688749)) (node (lf 121509793800333) (lf 7674674271766769500168) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057873101) (lf 7231916401692590342182) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3422724115) (lf 12080144436) (lf 3422724115) (lf 3422724115)) (node (lf 34638307581975) (lf 7527136372163099492404) (lf 34638307581975) (lf 34638307581975)) (node (lf 51132995510293) (lf 8560027917512914272268) (lf 51132995510293) (lf 51132995510293)) (node (lf 134706483601589) (lf 7969885260326791331908) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 85837127663780156267462668) (lf 900805692213133328) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575921) (lf 9298167925027583557696) (lf 4362575921) (lf 4362575921)) (node (lf 778333) (lf 7674638246268285353998) (lf 778333) (lf 778333)) (lf 3522841))) (node (node (node (lf 1335443) (lf 3539279) (lf 1335443) (lf 1335443)) (node (lf 59926403964965) (lf 7527136358968959959068) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502125705) (lf 8707493781512778776584) (lf 119310502125705) (lf 119310502125705)) (node (lf 6778560549) (lf 8560172038198548529174) (lf 6778560549) (lf 6778560549))) (node (node (lf 42333143932939) (lf 112155286855696) (lf 42333143932939) (lf 42333143932939)) (node (lf 12953460911) (lf 112161729380396) (lf 12953460911) (lf 12953460911)) (node (lf 12322848423588720590862) (lf 8707800026287440527368) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 9298240007368016167084) (lf 7969885243834116915238) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5704687637) (lf 109956397858883) (lf 5704687637) (lf 5704687637)) (node (lf 4362543159) (lf 1008905279020580916) (lf 4362543159) (lf 4362543159)) (node (lf 121510330671253) (lf 8707655913298387664908) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007723) (lf 8560262136579375169606) (lf 1007723) (lf 1007723))) (node (node (lf 319523) (lf 11543085072) (lf 319523) (lf 319523)) (node (lf 46734412161093) (lf 13690847308) (lf 46734412161093) (lf 46734412161093)) (node (lf 14765670602) (lf 7969930266636251168782) (lf 14765670602) (lf 14765670602)) (lf 3309863))) (node (node (node (lf 11074084997) (lf 3440987) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125901) (lf 9298077833243826683932) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560262142083443769480) (lf 7674512142180183867400) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282160193960349040712) (lf 8560036937906308562980) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 918828892453707908) (lf 878307490923020316) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16308953267) (lf 8264952088618760306734) (lf 16308953267) (lf 16308953267)) (node (lf 62127843418129) (lf 7674485122781442850828) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584161841) (lf 9002839867066505691184) (lf 7584161841) (lf 7584161841))) (node (node (lf 5838659603) (lf 131954482479182) (lf 5838659603) (lf 5838659603)) (node (lf 1007659) (lf 105565330604086) (lf 1007659) (lf 1007659)) (node (lf 12617969311018801217558) (lf 8560181039900245147660) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 211114554949728)) (node (node (lf 15369412773) (lf 1135007169977434128) (lf 15369412773) (lf 15369412773)) (node (lf 8412670170696942895236) (lf 14362001486) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14832804045) (lf 7305658332095684329492) (lf 14832804045) (lf 14832804045)) (lf 3375413))) (node (node (node (lf 2617434119) (lf 3211625) (lf 2617434119) (lf 2617434119)) (node (lf 25841409253391) (lf 7822203208151649861676) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344237589254090412032012) (lf 6789149491433807593480) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925291) (lf 7969876235535350530084) (lf 1925291) (lf 1925291))) (node (node (lf 26939175854093) (lf 900814488306286627) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702322573461) (lf 11677581358) (lf 134702322573461) (lf 134702322573461)) (node (lf 131956429430984) (lf 9002677717688710758412) (lf 131956429430984) (lf 131956429430984)) (node (lf 2007283) (lf 7969876246530466807864) (lf 2007283) (lf 2007283))) (node (node (lf 5972860937) (lf 15033720928) (lf 5972860937) (lf 5972860937)) (node (lf 8389107741) (lf 7896107289032050409536) (lf 8389107741) (lf 8389107741)) (node (lf 53332287348809) (lf 6051207674188580175886) (lf 53332287348809) (lf 53332287348809)) (lf 3293449)) (node (node (lf 11879637129) (lf 1135019264605519888) (lf 11879637129) (lf 11879637129)) (node (lf 117661100425350) (lf 138552827412566) (lf 117661100425350) (lf 117661100425350)) (node (lf 15101305041) (lf 7305793440084505690132) (lf 15101305041) (lf 15101305041)) (lf 3375425)))) (node (node (node (node (lf 1106053) (lf 3408201) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 95667980976156) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 936857582399258694) (lf 57729796874249) (lf 57729796874249)) (node (lf 1597603) (lf 8560027923010472411158) (lf 1597603) (lf 1597603))) (node (node (lf 109960357789828) (lf 3539325) (lf 109960357789828) (lf 109960357789828)) (node (lf 35737416605713) (lf 8265006130714777223212) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707800064226900869260) (lf 7674728314962298044424) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307900154029) (lf 8560081975002093977638) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013707411) (lf 13087719478) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 8855301945472603127860) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726246480931749908) (lf 6789149493632830849036) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 134705544077493) (lf 7969930296323065118788) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12684861581) (lf 1008892084880637968) (lf 12684861581) (lf 12684861581)) (node (lf 12953559217) (lf 112163608428616) (lf 12953559217) (lf 12953559217)) (node (lf 778323) (lf 7674674275065304383502) (lf 778323) (lf 778323)) (lf 3473693))) (node (node (node (lf 872488965) (lf 3293521) (lf 872488965) (lf 872488965)) (node (lf 59926672416781) (lf 8855301932278463594524) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912455598217) (lf 7231763262812585050120) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 8560181045397803286550) (lf 15638241445) (lf 15638241445))) (node (node (lf 42334217805837) (lf 116561319460880) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686381) (lf 11543363628) (lf 16174686381) (lf 16174686381)) (node (lf 53331750412365) (lf 9002983960264349253640) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007367613317292) (lf 8560226090190170095654) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117110136283283) (lf 13422362691) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416639157) (lf 8855392017465150701620) (lf 12416639157) (lf 12416639157)) (node (lf 8117540287063797563540) (lf 7674674273965792755724) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389566525) (lf 9003056051943247773766) (lf 8389566525) (lf 8389566525))) (node (node (lf 1466531) (lf 1008901980485435408) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 116561923440716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8389402717) (lf 9002983963562884136974) (lf 8389402717) (lf 8389402717)) (lf 3457325))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (node (lf 130304812884133) (lf 8265096193911231774748) (lf 130304812884133) (lf 130304812884133)) (node (lf 7181295691) (lf 9002677715489687502856) (lf 7181295691) (lf 7181295691)) (node (lf 1621357445551800392) (lf 7674638258362913259556) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 25839664226311) (lf 954852741669879836) (lf 25839664226311) (lf 25839664226311)) (node (lf 64324987412517) (lf 7379562416274619760686) (lf 64324987412517) (lf 64324987412517)) (node (lf 101553901350691461298487368) (lf 9002650696090946486284) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16175177961) (lf 8560172052492199690288) (lf 16175177961) (lf 16175177961))) (node (node (lf 14429642899) (lf 138546787237955) (lf 14429642899) (lf 14429642899)) (node (lf 1466539) (lf 954863182198456374) (lf 1466539) (lf 1466539)) (node (lf 119311441748119) (lf 8560226075896518934540) (lf 119311441748119) (lf 119311441748119)) (lf 3162371)) (node (node (lf 56628540203047) (lf 1080969471201902608) (lf 56628540203047) (lf 56628540203047)) (node (lf 47833655336967) (lf 16107044942) (lf 47833655336967) (lf 47833655336967)) (node (lf 14832738461) (lf 8707610881700160389140) (lf 14832738461) (lf 14832738461)) (lf 3424567))) (node (node (node (lf 10134560903) (lf 3342697) (lf 10134560903) (lf 10134560903)) (node (lf 11142112670088899674126) (lf 95669054717996) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 100344827939109294114897932) (lf 8707610875103090622472) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 59930564993069) (lf 7969885242734605287460) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 44533509398543) (lf 1080958479508570156) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702591025301) (lf 9298113871936450363438) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430150867) (lf 7674521151578461880332) (lf 14430150867) (lf 14430150867)) (node (lf 1990835) (lf 7969885253729721565240) (lf 1990835) (lf 1990835))) (node (node (lf 1261056275651919880) (lf 1135030264486920288) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 16980123837) (lf 918839882334961728) (lf 16980123837) (lf 16980123837)) (node (lf 5973385289) (lf 7231862345302922264590) (lf 5973385289) (lf 5973385289)) (lf 3211535)) (node (node (lf 15637733513) (lf 1135023662652096528) (lf 15637733513) (lf 15637733513)) (node (lf 57729259987013) (lf 138554572243056) (lf 57729259987013) (lf 57729259987013)) (node (lf 876645) (lf 8707745989688981749780) (lf 876645) (lf 876645)) (lf 3506497)))) (node (node (node (node (lf 1597573) (lf 3440973) (lf 1597573) (lf 1597573)) (node (lf 11611234443) (lf 7527082315773431414812) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614661) (lf 6124949611188743929864) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852597349) (lf 6789194535126662774806) (lf 7852597349) (lf 7852597349))) (node (node (lf 9597722763) (lf 3277185) (lf 9597722763) (lf 9597722763)) (node (lf 11215908654132681342992) (lf 7527172396562072010796) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 44535523139655) (lf 9002893888271801679880) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104396091597) (lf 7674674288259443916838) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14161436819) (lf 1080969474624847936) (lf 14161436819) (lf 14161436819)) (node (lf 12416639127) (lf 8265042163909842763828) (lf 12416639127) (lf 12416639127)) (node (lf 134704470319301) (lf 8560036924712169029644) (lf 134704470319301) (lf 134704470319301)) (node (lf 1103514964915290292) (lf 8560262135479863541828) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1237135) (lf 783720896249823248) (lf 1237135) (lf 1237135)) (node (lf 581699) (lf 116561655005256) (lf 581699) (lf 581699)) (node (lf 680011) (lf 7674728318260832927758) (lf 680011) (lf 680011)) (lf 3195173))) (node (node (node (lf 1409392645) (lf 3359063) (lf 1409392645) (lf 1409392645)) (node (lf 90673421184014633310388236) (lf 900805692616146972) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128107668971721) (lf 8559928836122088685576) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547845) (lf 8560262110191096102934) (lf 16443547845) (lf 16443547845))) (node (node (lf 95118293049477) (lf 131954482479120) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 116559775957036) (lf 1466419) (lf 1466419)) (node (lf 44535523123217) (lf 5460875833932270125068) (lf 44535523123217) (lf 44535523123217)) (node (lf 1925295) (lf 8707836071577133973542) (lf 1925295) (lf 1925295))) (node (node (lf 810733704834072708) (lf 1080976068271767619) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516157) (lf 117659824472116) (lf 516157) (lf 516157)) (node (lf 9003002018649834291348) (lf 9002839847275296391180) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104597409980) (lf 8707908152260916215888) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 10773348927599370608674) (lf 900818886352863248) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 112713432342661) (lf 8855446073854818779212) (lf 112713432342661) (lf 112713432342661)) (node (lf 6241820701) (lf 6125057704176870785044) (lf 6241820701) (lf 6241820701)) (lf 3408175))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (node (lf 8707655931444491223180) (lf 117658213859356) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 9002686722688942260232) (lf 1679437) (lf 1679437)) (node (lf 15638241481) (lf 9002803831672416895012) (lf 15638241481) (lf 15638241481))) (node (node (lf 9961593089371192508422) (lf 1080949679992627228) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 64324987297813) (lf 8855301942174068244526) (lf 64324987297813) (lf 64324987297813)) (node (lf 101553901350691461164236816) (lf 6493920523659648335884) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175145137) (lf 8707755012281399296048) (lf 16175145137) (lf 16175145137))) (node (node (lf 963870385950048390) (lf 1080980471888609364) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575917) (lf 8855392018564662329398) (lf 4362575917) (lf 4362575917)) (node (lf 14430134471) (lf 8707836057283482812428) (lf 14430134471) (lf 14430134471)) (lf 3293443)) (node (node (lf 10847144912192639614982) (lf 109956397858832) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98530627489893313900199942) (lf 117661971955796) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6510338127) (lf 7674638249566820237332) (lf 6510338127) (lf 6510338127)) (lf 3277113))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 11879702671) (lf 7822230229749414133804) (lf 11879702671) (lf 11879702671)) (node (lf 130305886871749) (lf 7305703361494888349704) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792429645) (lf 7969930278730879074340) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 44533509398537) (lf 1135001675037114412) (lf 44533509398537) (lf 44533509398537)) (node (lf 9002857885867424759972) (lf 9298167915131978907694) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 9002686724887965515788) (lf 14430134419) (lf 14430134419)) (node (lf 68727329169461) (lf 7969930289725995352120) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 237595) (lf 16107724912) (lf 237595) (lf 237595)) (node (lf 12684992669) (lf 963875879145553984) (lf 12684992669) (lf 12684992669)) (node (lf 119311441764553) (lf 8560027918612425900046) (lf 119311441764553) (lf 119311441764553)) (lf 3457297)) (node (node (lf 15637880997) (lf 16107044880) (lf 15637880997) (lf 15637880997)) (node (lf 44535120453641) (lf 972854493581082636) (lf 44535120453641) (lf 44535120453641)) (node (lf 876647) (lf 8707754996888236507156) (lf 876647) (lf 876647)) (lf 3195205)))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 8264961085922410414108) (lf 1417261) (lf 1417261)) (node (lf 119311039013063) (lf 7305541231908302716936) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315693637) (lf 7674674279463350894614) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624270987) (lf 94562496643088) (lf 13624270987) (lf 13624270987)) (node (lf 11216124835161333661712) (lf 9298059827641410191404) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 52232104501263) (lf 8707754990291166740488) (lf 52232104501263) (lf 52232104501263)) (node (lf 139104127590573) (lf 8560172046994641551398) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5704425491) (lf 13087801408) (lf 5704425491) (lf 5704425491)) (node (lf 828762948696850582) (lf 8265060178308352278580) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 134704738771141) (lf 7305703363693911605260) (lf 134704738771141) (lf 134704738771141)) (node (lf 1761463) (lf 7969930297422576746566) (lf 1761463) (lf 1761463))) (node (node (lf 1843393) (lf 918828887084204048) (lf 1843393) (lf 1843393)) (node (lf 1630403) (lf 131954818023496) (lf 1630403) (lf 1630403)) (node (lf 104576584825608356753915930) (lf 9002893891570336563214) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3326245))) (node (node (node (lf 4630683653) (lf 3539287) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 7822338307344378200092) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262142083443769540) (lf 6124985639985762959368) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047274567) (lf 7231871364596804927524) (lf 7047274567) (lf 7047274567))) (node (node (lf 774704907278172292) (lf 138549404860432) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282405043) (lf 123156845821996) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418185) (lf 6493893502061884063756) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722695761) (lf 7674674293757002055728) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7822230220957683957892) (lf 13691805772) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516147) (lf 131953475846196) (lf 516147) (lf 516147)) (node (lf 52232641372183) (lf 8560172032700990390284) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389533793) (lf 9003074076237361938520) (lf 8389533793) (lf 8389533793))) (node (node (lf 12148121765) (lf 12080021520) (lf 12148121765) (lf 12148121765)) (node (lf 125908377182341) (lf 9298239989218691383372) (lf 125908377182341) (lf 125908377182341)) (node (lf 15101305045) (lf 7674584206371291693076) (lf 15101305045) (lf 15101305045)) (lf 3178801))) (node (node (node (lf 4764803079) (lf 3195235) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 131951865233436) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 7674584199774221926408) (lf 44535388872717) (lf 44535388872717)) (node (lf 13355992207901063725098) (lf 8560118002699601379364) (lf 13355992207901063725098) (lf 13355992207901063725098))) (node (node (lf 11745222795) (lf 1134996726765027356) (lf 11745222795) (lf 11745222795)) (node (lf 93091568025198314593222676) (lf 7896125293534955274286) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 132506252353737) (lf 7674512144379207122956) (lf 132506252353737) (lf 132506252353737)) (node (lf 132506789224625) (lf 8560262124484747264048) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3825393673) (lf 1135023667417153620) (lf 3825393673) (lf 3825393673)) (node (lf 4094074909) (lf 9298167919530025418806) (lf 4094074909) (lf 4094074909)) (node (lf 972895731106496662) (lf 6051198666989325418510) (lf 972895731106496662) (lf 972895731106496662)) (lf 3514795)) (node (node (lf 819750800901554310) (lf 1135017065582231568) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117661167575234) (lf 8855446079352376918102) (lf 117661167575234) (lf 117661167575234)) (node (lf 6510288977) (lf 9002803822876323872788) (lf 6510288977) (lf 6510288977)) (lf 3440955))) (node (node (node (lf 13356032135) (lf 3195253) (lf 13356032135) (lf 13356032135)) (node (lf 792729753094504590) (lf 9297969755648862617644) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 130306155323589) (lf 8707655911099364409352) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016382146554406048989228) (lf 8560262117887677497380) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10035389090457605750792) (lf 11678277678) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 9002857885867424645268) (lf 7822239241346715402292) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972369477) (lf 7231862344203410636812) (lf 48933972369477) (lf 48933972369477)) (node (lf 13724904574675183108148) (lf 8560262128882793775160) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10478020865789331144716) (lf 16913031292) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592311) (lf 9298113881832055013440) (lf 4362592311) (lf 4362592311)) (node (lf 123159866687700) (lf 8707610878401625505806) (lf 123159866687700) (lf 123159866687700)) (lf 3375385)) (node (node (lf 15637815433) (lf 7379472334386467536924) (lf 15637815433) (lf 15637815433)) (node (lf 48933703852101) (lf 738668406630473742) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990885) (lf 9002947938064399990804) (lf 1990885) (lf 1990885)) (lf 3342661))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 90117) (lf 90117)) (node (lf 1044936279761125512) (lf 9297933718055750565916) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729259970569) (lf 828759092217905179) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925283) (lf 6493992586751244533782) (lf 1925283) (lf 1925283))) (node (node (lf 9740205138888510980100) (lf 3219847) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 35737416622097) (lf 7379562415175108132908) (lf 35737416622097) (lf 35737416622097)) (node (lf 130305886822541) (lf 7969822176946659196936) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873069) (lf 7305703377987562766374) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5570207763) (lf 1080963977066709046) (lf 5570207763) (lf 5570207763)) (node (lf 93694038668630720082395158) (lf 864790089736650804) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 8707601870102859120652) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461525) (lf 8560181070686570725444) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10537312397) (lf 918820090991050768) (lf 10537312397) (lf 10537312397)) (node (lf 4362543153) (lf 131954281152576) (lf 4362543153) (lf 4362543153)) (node (lf 761939) (lf 7969786151448175050766) (lf 761939) (lf 761939)) (lf 3375389))) (node (node (node (lf 1597587) (lf 3178833) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 7822284264148849655836) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147913) (lf 5460875831733246869512) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906709733) (lf 8707745990788493377558) (lf 15906709733) (lf 15906709733))) (node (node (lf 24740957921293) (lf 112163272884240) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686383) (lf 9298077842039919706156) (lf 16174686383) (lf 16174686383)) (node (lf 12322848423038629232654) (lf 9002947931467330224136) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 8855504637150434525356) (lf 8707755006783841157158) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 46732801187861) (lf 109964249645128) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543157) (lf 12080234548) (lf 4362543157) (lf 4362543157)) (node (lf 134705007206549) (lf 9002803818478277361676) (lf 134705007206549) (lf 134705007206549)) (node (lf 2072701) (lf 8707836089169320017990) (lf 2072701) (lf 2072701))) (node (node (lf 1351843) (lf 1135001672419213328) (lf 1351843) (lf 1351843)) (node (lf 97926681115943860034904130) (lf 7896161338824648720460) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1810525) (lf 8707800029585975410702) (lf 1810525) (lf 1810525)) (lf 3326247))) (node (node (node (lf 13221568645) (lf 3473755) (lf 13221568645) (lf 13221568645)) (node (lf 103915728511117) (lf 1008892084881047580) (lf 103915728511117) (lf 103915728511117)) (node (lf 8560262142083443753096) (lf 7969660047360073564168) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621357445551800420) (lf 6789194542823244169252) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1171471) (lf 900827138327379996) (lf 1171471) (lf 1171471)) (node (lf 16308920467) (lf 98967723868206) (lf 16308920467) (lf 16308920467)) (node (lf 53331750363153) (lf 7969633027961332547596) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129454063665) (lf 7305793455477668479024) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5838921751) (lf 1335374) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558540946620442) (lf 109963377180726) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 12617996333166656798742) (lf 8707754992490189996044) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 211114554949696)) (node (node (lf 125906229502117) (lf 900825483422728208) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 1080987063388209230) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16980353237) (lf 7674593213570546450452) (lf 16980353237) (lf 16980353237)) (lf 3391797))) (node (node (node (lf 4764917767) (lf 3228009) (lf 4764917767) (lf 4764917767)) (node (lf 34637770711055) (lf 7895990184446622285868) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827885064449117683724) (lf 7231871349203642138632) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15772246187) (lf 8560172045895129923620) (lf 15772246187) (lf 15772246187))) (node (node (lf 44531361898509) (lf 954857684640227372) (lf 44531361898509) (lf 44531361898509)) (node (lf 103916265447573) (lf 1135002771931119662) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167571) (lf 6051207673089068548108) (lf 5839167571) (lf 5839167571)) (node (lf 16443662547) (lf 8560172056890246201400) (lf 16443662547) (lf 16443662547))) (node (node (lf 5973155861) (lf 15033172035) (lf 5973155861) (lf 5973155861)) (node (lf 12953559221) (lf 8265042170506912530496) (lf 12953559221) (lf 12953559221)) (node (lf 6510288983) (lf 6125057700878335901710) (lf 6510288983) (lf 6510288983)) (lf 3326217)) (node (node (lf 15637815463) (lf 638992) (lf 15637815463) (lf 15637815463)) (node (lf 1646665) (lf 131956428636256) (lf 1646665) (lf 1646665)) (node (lf 15101272273) (lf 7674728321559367811092) (lf 15101272273) (lf 15101272273)) (lf 3408193)))) (node (node (node (node (lf 1138821) (lf 3539273) (lf 1138821) (lf 1138821)) (node (lf 3154485291) (lf 9297942725255005323292) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745161) (lf 5239505895649074839560) (lf 57730333745161) (lf 57730333745161)) (node (lf 1089999767986520226) (lf 7231871356900223533078) (lf 1089999767986520226) (lf 1089999767986520226))) (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 62126769446957) (lf 8855301941074556616748) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707854109071898132620) (lf 7969876220142187741192) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091621) (lf 8707655927592038826022) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14161191059) (lf 105564055650368) (lf 14161191059) (lf 14161191059)) (node (lf 12416639155) (lf 105565196386356) (lf 12416639155) (lf 12416639155)) (node (lf 119311307530437) (lf 7231871351402665394188) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135041812513980628) (lf 8560226106682844512324) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14832345229) (lf 1080949679992307728) (lf 14832345229) (lf 14832345229)) (node (lf 12953526449) (lf 963880277192065096) (lf 12953526449) (lf 12953526449)) (node (lf 778315) (lf 7969822180245194080270) (lf 778315) (lf 778315)) (lf 3490077))) (node (node (node (lf 1409359877) (lf 3391829) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 105563585773596) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906181) (lf 7305550239107557474312) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443613413) (lf 7969930271034297679894) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293049483) (lf 123156241842192) (lf 95118293049483) (lf 95118293049483)) (node (lf 132504104607917) (lf 1135001672419491884) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843434573) (lf 8707908112678497615880) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974507) (lf 8707800042780114944038) (lf 1974507) (lf 1974507))) (node (node (lf 99516339626117) (lf 13423370312) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526455) (lf 116560312827956) (lf 12953526455) (lf 12953526455)) (node (lf 9003002018649834406036) (lf 7969822179145682452492) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 114852565098911132447113276) (lf 8560262142076933308496) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1351717) (lf 1080959575597105168) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 8265105227498765598796) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6510321693) (lf 6493929535256949604372) (lf 6510321693) (lf 6510321693)) (lf 3506477))) (node (node (node (lf 11074183301) (lf 3375457) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 8855392004271011168284) (lf 130303739076749) (lf 130303739076749)) (node (lf 15772262603) (lf 6493929528659879837704) (lf 15772262603) (lf 15772262603)) (node (lf 1621357445551784008) (lf 7969786163542802956324) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 43433863553039) (lf 954870333855924252) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339638464533) (lf 7822284274044454305838) (lf 31339638464533) (lf 31339638464533)) (node (lf 101553310987325458780586000) (lf 5534689831825006821388) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175177937) (lf 7674737344151785357360) (lf 16175177937) (lf 16175177937))) (node (node (lf 12282159239) (lf 138551552344142) (lf 12282159239) (lf 12282159239)) (node (lf 12617924778) (lf 1008906378532208694) (lf 12617924778) (lf 12617924778)) (node (lf 14564384967) (lf 8707800028486463782924) (lf 14564384967) (lf 14564384967)) (lf 3187075)) (node (node (lf 10846928735012479320070) (lf 12885426192) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687948871) (lf 1135039055815114830) (lf 56630687948871) (lf 56630687948871)) (node (lf 16980353181) (lf 6789194534027151147028) (lf 16980353181) (lf 16980353181)) (lf 3473719))) (node (node (node (lf 11208302727) (lf 3506539) (lf 11208302727) (lf 11208302727)) (node (lf 11142112669538808283150) (lf 9297942734051098345516) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912724082885) (lf 9002758780282980319240) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930637) (lf 8560181053094384680996) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 26939175837705) (lf 11544059948) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702859460757) (lf 117659421818926) (lf 134702859460757) (lf 134702859460757)) (node (lf 16309199059) (lf 7969669056758351577100) (lf 16309199059) (lf 16309199059)) (node (lf 16309182643) (lf 8560181064089500958776) (lf 16309182643) (lf 16309182643))) (node (node (lf 1261056277933637652) (lf 16107044899) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12685058221) (lf 7896125303430559924288) (lf 12685058221) (lf 12685058221)) (node (lf 6510288969) (lf 7305649321597894688782) (lf 6510288969) (lf 6510288969)) (lf 3244303)) (node (node (lf 12416589989) (lf 14362001424) (lf 12416589989) (lf 12416589989)) (node (lf 40136939708425) (lf 666609712476880908) (lf 40136939708425) (lf 40136939708425)) (node (lf 942181) (lf 7674737328758622568468) (lf 942181) (lf 942181)) (lf 3522881)))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 1138823) (lf 1138823)) (node (lf 15772000427) (lf 8264952078723155656732) (lf 15772000427) (lf 15772000427)) (node (lf 119310502125765) (lf 6493884492663606050824) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047258181) (lf 7969786155846221561878) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476770955) (lf 3342721) (lf 11476770955) (lf 11476770955)) (node (lf 11216124835161333678124) (lf 900814488709169196) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 52232238784583) (lf 7674737322161552801800) (lf 52232238784583) (lf 52232238784583)) (node (lf 139104396091565) (lf 7305793449980110340134) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 945853788350218387) (lf 1080971125838446656) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12282388647) (lf 109963242962996) (lf 12282388647) (lf 12282388647)) (node (lf 117112149942421) (lf 8707610877302113878028) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135041811574325428) (lf 8707836088069808390212) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1228942) (lf 810742494416699408) (lf 1228942) (lf 1228942)) (node (lf 614467) (lf 117661166649416) (lf 614467) (lf 614467)) (node (lf 1007699) (lf 7969876223440722624526) (lf 1007699) (lf 1007699)) (lf 3227941))) (node (node (node (lf 2483134469) (lf 3424599) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238059478307651596) (lf 7822320292945868685340) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119311039013001) (lf 8707502788712033533960) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443547813) (lf 8707836062781040951318) (lf 16443547813) (lf 16443547813))) (node (node (lf 112710479093893) (lf 1335312) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691421747) (lf 9298113870836938735660) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192783) (lf 5534662810227242549260) (lf 62128917192783) (lf 62128917192783)) (node (lf 16108044462) (lf 9002983976757023670310) (lf 16108044462) (lf 16108044462))) (node (node (lf 954848892909928580) (lf 1080976073842098252) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 499755) (lf 8855446060660679245876) (lf 499755) (lf 499755)) (node (lf 1761367) (lf 7305793435686459179020) (lf 1761367) (lf 1761367)) (node (lf 139104597278908) (lf 9003056057440805912656) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 10773348923200854310916) (lf 918833285130780688) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111478853765) (lf 123158993305676) (lf 117111478853765) (lf 117111478853765)) (node (lf 8389369933) (lf 6493992585651732906004) (lf 8389369933) (lf 8389369933)) (lf 3457327))) (node (node (node (lf 1006706695) (lf 3514795) (lf 1006706695) (lf 1006706695)) (node (lf 8707709976289488486540) (lf 8855446047466539712540) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388921925) (lf 6125057697579801018376) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175145161) (lf 7231952429390097743908) (lf 16175145161) (lf 16175145161))) (node (node (lf 81605370723237347941498886) (lf 1080971123422527516) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93089501971846011145191444) (lf 105564793733166) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123709085556937) (lf 6789068428839538032652) (lf 123709085556937) (lf 123709085556937)) (node (lf 16174948529) (lf 7969930285327948841008) (lf 16174948529) (lf 16174948529))) (node (node (lf 1543675913) (lf 14227767363) (lf 1543675913) (lf 1543675913)) (node (lf 4362575901) (lf 116560447045686) (lf 4362575901) (lf 4362575901)) (node (lf 118211661586583) (lf 9002983962463372509196) (lf 118211661586583) (lf 118211661586583)) (lf 3350935)) (node (node (lf 12282355879) (lf 954873077803057168) (lf 12282355879) (lf 12282355879)) (node (lf 98531217785703672605851654) (lf 123159530176596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6376054863) (lf 7969786154746709934100) (lf 6376054863) (lf 6376054863)) (lf 3309881))) (node (node (node (lf 13355835527) (lf 3457393) (lf 13355835527) (lf 13355835527)) (node (lf 11745452199) (lf 8264952087519248678956) (lf 11745452199) (lf 11745452199)) (node (lf 112713566560397) (lf 7674638242969750470664) (lf 112713566560397) (lf 112713566560397)) (node (lf 59930162339885) (lf 8560226089090658467876) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 10035244958226898321416) (lf 864786796906020910) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 9002857885867424759956) (lf 131953073193006) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309182611) (lf 6125057699778824273932) (lf 16309182611) (lf 16309182611)) (node (lf 64328208916533) (lf 8560226100085774745656) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 221203) (lf 1135039060579942512) (lf 221203) (lf 221203)) (node (lf 16980091053) (lf 1008911876090347584) (lf 16980091053) (lf 16980091053)) (node (lf 123709622509769) (lf 8707601871202370748430) (lf 123709622509769) (lf 123709622509769)) (lf 3490065)) (node (node (lf 15637717129) (lf 1135039055815114768) (lf 15637717129) (lf 15637717129)) (node (lf 57730333745223) (lf 1044912086343442444) (lf 57730333745223) (lf 57730333745223)) (node (lf 843843) (lf 7969930269934786052116) (lf 843843) (lf 843843)) (lf 3227973)))) (node (node (node (node (lf 1204363) (lf 3408207) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 8855256896282189807644) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035271) (lf 7674476113383164837896) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693605) (lf 7305793441184017317910) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624500363) (lf 105564055535632) (lf 13624500363) (lf 13624500363)) (node (lf 11879702701) (lf 7822338316140471222316) (lf 11879702701) (lf 11879702701)) (node (lf 12322848423588720623686) (lf 9002902895471056437256) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 130307497500845) (lf 8707745999584586399782) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 29139004465171) (lf 1135012670153392192) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515577) (lf 112162266251316) (lf 1515577) (lf 1515577)) (node (lf 119311307415701) (lf 7674638245168773726220) (lf 119311307415701) (lf 119311307415701)) (node (lf 16242098358) (lf 8560226107782356140102) (lf 16242098358) (lf 16242098358))) (node (node (lf 15101075613) (lf 954857684640038928) (lf 15101075613) (lf 15101075613)) (node (lf 1663171) (lf 138551887888456) (lf 1663171) (lf 1663171)) (node (lf 1810643) (lf 7674737325460087685134) (lf 1810643) (lf 1810643)) (lf 3162407))) (node (node (node (lf 4630814725) (lf 3277145) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577771) (lf 7896125283639350624284) (lf 130304007577771) (lf 130304007577771)) (node (lf 7969930299079227113608) (lf 6493920521460625080328) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047274535) (lf 7305658340891777351716) (lf 7047274535) (lf 7047274535))) (node (node (lf 918820095354028164) (lf 138546787147792) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12148170899) (lf 9298167914032467279916) (lf 12148170899) (lf 12148170899)) (node (lf 44535388905489) (lf 6789041407241773760524) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129722695729) (lf 7969822198936891752496) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 954862087519248516) (lf 1135019264605519939) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 516139) (lf 138550545711156) (lf 516139) (lf 516139)) (node (lf 12617996333166656897094) (lf 8707745985290935238668) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 8389533761)) (node (node (lf 11611185285) (lf 1135006070465789968) (lf 11611185285) (lf 11611185285)) (node (lf 8412670172896167502018) (lf 138552156323916) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101305037) (lf 7969732111551181389844) (lf 15101305037) (lf 15101305037)) (lf 3211569))) (node (node (node (lf 1543626759) (lf 3309923) (lf 1543626759) (lf 1543626759)) (node (lf 26941189349415) (lf 138548935098396) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162573) (lf 7969732104954111623176) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941739) (lf 8707691955289546227748) (lf 1941739) (lf 1941739))) (node (node (lf 11745222791) (lf 1134992876326379548) (lf 11745222791) (lf 11745222791)) (node (lf 101716973740197) (lf 8265060175009817395246) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159329734856) (lf 7969660049559096819724) (lf 123159329734856) (lf 123159329734856)) (node (lf 1085497268139327664) (lf 8707836077074692112432) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5972877321) (lf 14362001475) (lf 5972877321) (lf 5972877321)) (node (lf 8389107765) (lf 131953610063926) (lf 8389107765) (lf 8389107765)) (node (lf 1777753) (lf 7674512145478718750734) (lf 1777753) (lf 1777753)) (lf 3547567)) (node (node (lf 12416508069) (lf 1008918473160097808) (lf 12416508069) (lf 12416508069)) (node (lf 963880284776317062) (lf 123159664394326) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 12986944728738600517712) (lf 7674674278363839266836) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3473723))) (node (node (node (lf 7305658333200028598407) (lf 3277173) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1450033) (lf 7527091331768779194412) (lf 1450033) (lf 1450033)) (node (lf 114912724033677) (lf 9002803816279254106120) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016824881924623630434348) (lf 8707836070477622345764) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10035389090457605734408) (lf 11677491246) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1499191) (lf 8264961099116549947444) (lf 1499191) (lf 1499191)) (node (lf 46734814781461) (lf 7305649320498383061004) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936101521842143284) (lf 8707836081472738623544) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10478164980977407000588) (lf 783712100156669968) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592303) (lf 8855401031261475225664) (lf 4362592303) (lf 4362592303)) (node (lf 119311374647496) (lf 6789194530728616263694) (lf 119311374647496) (lf 119311374647496)) (lf 3408153)) (node (node (lf 15637880969) (lf 7895981168451274506268) (lf 15637880969) (lf 15637880969)) (node (lf 57729796874309) (lf 738668412469018638) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876163) (lf 8560262109091584475156) (lf 1876163) (lf 1876163)) (lf 3162439))))) (node (node (node (node (node (lf 548871) (lf 3342663) (lf 548871) (lf 548871)) (node (lf 1044936280432230536) (lf 7527055294175667142684) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57730333810761) (lf 828759096714264624) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990851) (lf 7305649325995941199894) (lf 1990851) (lf 1990851))) (node (node (lf 13490004103) (lf 3416479) (lf 13490004103) (lf 13490004103)) (node (lf 62126769446959) (lf 7822284272944942678060) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707854109071898132676) (lf 9002839845076273135624) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639757) (lf 7674638259462424887334) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 82814444134824463330082835) (lf 12215148598) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11437260579666835947558) (lf 7822284277342989189172) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 102762089264516544363790356) (lf 9002749775282748817420) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664461493) (lf 8707755023276515573828) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12684861589) (lf 85767141687312) (lf 12684861589) (lf 12684861589)) (node (lf 11806208975238779568176) (lf 9298239982621621616704) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 761931) (lf 8560081961807954444302) (lf 761931) (lf 761931)) (lf 3391773))) (node (node (node (lf 7158066364012550996100) (lf 3211601) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416805) (lf 7896071240443822080028) (lf 59926672416805) (lf 59926672416805)) (node (lf 119311039013061) (lf 6493893499862860808200) (lf 119311039013061) (lf 119311039013061)) (node (lf 16443580645) (lf 7674737329858134196246) (lf 16443580645) (lf 16443580645))) (node (node (lf 42333143965709) (lf 13086867472) (lf 42333143965709) (lf 42333143965709)) (node (lf 132504104607919) (lf 1008900880974069804) (lf 132504104607919) (lf 132504104607919)) (node (lf 1712209) (lf 8560262102494514708488) (lf 1712209) (lf 1712209)) (node (lf 9298240007368015970476) (lf 9002902911963730853926) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 99516339626131) (lf 1080973874818842696) (lf 99516339626131) (lf 99516339626131)) (node (lf 1405158271937331252) (lf 1135006070466002996) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 134704470204565) (lf 7231952416195958210572) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566573) (lf 9002983994349209714758) (lf 8389566573) (lf 8389566573))) (node (node (lf 1368227) (lf 864786790262095888) (lf 1368227) (lf 1368227)) (node (lf 97926090784102505085681668) (lf 8265096220299510841420) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510321749) (lf 8560262105793049591822) (lf 6510321749) (lf 6510321749)) (lf 3375405))) (node (node (node (lf 10000375941) (lf 3490139) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577741) (lf 10469621788) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 8559955857719852957704) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040712) (lf 7231916400593078714404) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 25839664226315) (lf 918841536836894748) (lf 25839664226315) (lf 25839664226315)) (node (lf 8929043885775664726162) (lf 8264961095818015064110) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843385361) (lf 8559928838321111941132) (lf 62127843385361) (lf 62127843385361)) (node (lf 7583965233) (lf 7674728336952530599984) (lf 7583965233) (lf 7583965233))) (node (node (lf 47832446984211) (lf 639043) (lf 47832446984211) (lf 47832446984211)) (node (lf 1548467) (lf 8265060179407863906358) (lf 1548467) (lf 1548467)) (node (lf 119311441748167) (lf 9002902897670079692812) (lf 119311441748167) (lf 119311441748167)) (lf 1729450434148171840)) (node (node (lf 8412526040113556504708) (lf 954868679756480528) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 15033172046) (lf 1630279) (lf 1630279)) (node (lf 14832803997) (lf 7969741118750436147220) (lf 14832803997) (lf 14832803997)) (lf 3424565))) (node (node (node (lf 4765048839) (lf 3260777) (lf 4765048839) (lf 4765048839)) (node (lf 11142112670088899674150) (lf 8264925065921484406828) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 100344827939109294114947084) (lf 7674593206973476683784) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 8707745998485074772004) (lf 1941613) (lf 1941613))) (node (node (lf 26939175854089) (lf 1008900885470511148) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702859493557) (lf 8265096203806836424750) (lf 134702859493557) (lf 134702859493557)) (node (lf 7718232147) (lf 6124994649384040972300) (lf 7718232147) (lf 7718232147)) (node (lf 16443662515) (lf 8707746009480191049784) (lf 16443662515) (lf 16443662515))) (node (node (lf 5973155849) (lf 15033983072) (lf 5973155849) (lf 5973155849)) (node (lf 12953559213) (lf 109964048269376) (lf 12953559213) (lf 12953559213)) (node (lf 5973401673) (lf 6493992582353198022670) (lf 5973401673) (lf 5973401673)) (lf 3457291)) (node (node (lf 12416508041) (lf 1080980466318344208) (lf 12416508041) (lf 12416508041)) (node (lf 44535120453701) (lf 9298240000213807661152) (lf 44535120453701) (lf 44535120453701)) (node (lf 123709823844560) (lf 7969876226739257507860) (lf 123709823844560) (lf 123709823844560)) (lf 3440961)))) (node (node (node (node (lf 1204357) (lf 3375437) (lf 1204357) (lf 1204357)) (node (lf 3020251147) (lf 7084360458003596869660) (lf 3020251147) (lf 3020251147)) (node (lf 99135164195684672269221896) (lf 5460866824533992112136) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876069) (lf 7305658333195195957270) (lf 1876069) (lf 1876069))) (node (node (lf 1006739467) (lf 3211649) (lf 1006739467) (lf 1006739467)) (node (lf 62125695672337) (lf 105564659515436) (lf 62125695672337) (lf 62125695672337)) (node (lf 8707854107422429315212) (lf 8560172030501967134728) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057823949) (lf 7231952430489609371686) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12013723795) (lf 1008911880586788928) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 9298023803242437673012) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771155) (lf 7305658327697637818380) (lf 134704738771155) (lf 134704738771155)) (node (lf 1135041812513980596) (lf 8707800059272789360708) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 121506572181645) (lf 10469212176) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115490054320) (lf 1008916274136858696) (lf 106115490054320) (lf 106115490054320)) (node (lf 1007711) (lf 9002839848374808018958) (lf 1007711) (lf 1007711)) (lf 3522845))) (node (node (node (lf 2483101701) (lf 3424597) (lf 2483101701) (lf 2483101701)) (node (lf 90671650296583557193433100) (lf 9298023790048298139676) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 119310502109321) (lf 7674485120582419595272) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676933) (lf 8560226081394077073430) (lf 15906676933) (lf 15906676933))) (node (node (lf 112710479093899) (lf 131952334995472) (lf 112710479093899) (lf 112710479093899)) (node (lf 16174817457) (lf 8265096202707324796972) (lf 16174817457) (lf 16174817457)) (node (lf 44535523155985) (lf 9003056017858387312648) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175161519) (lf 9002947947960004640806) (lf 16175161519) (lf 16175161519))) (node (node (lf 117108525670533) (lf 112163272900684) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526453) (lf 9298113875234985246772) (lf 12953526453) (lf 12953526453)) (node (lf 9002984002601856041108) (lf 8560117989505461846028) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664527069) (lf 8707836094666878156880) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 29140078338053) (lf 11677319184) (lf 29140078338053) (lf 29140078338053)) (node (lf 117111747322053) (lf 8855401037858544992332) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241820749) (lf 7674521155976508391444) (lf 6241820749) (lf 6241820749)) (lf 3522861))) (node (node (node (lf 13221666949) (lf 3408225) (lf 13221666949) (lf 13221666949)) (node (lf 6936768500368374268044) (lf 116558702215196) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980235) (lf 7674521149379438624776) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388489) (lf 8560081973902582349860) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 43433863536651) (lf 1008895937198424092) (lf 43433863536651) (lf 43433863536651)) (node (lf 64325255864357) (lf 7896071250339426730030) (lf 64325255864357) (lf 64325255864357)) (node (lf 101553901283135817486237712) (lf 6051198665889813790732) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175177905) (lf 7969885249331675054128) (lf 16175177905) (lf 16175177905))) (node (node (lf 14429642887) (lf 963886874261880899) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 12214452278) (lf 1548349) (lf 1548349)) (node (lf 119311441649815) (lf 9002947933666353479692) (lf 119311441649815) (lf 119311441649815)) (lf 3195139)) (node (node (lf 10847144912193109418018) (lf 1135012667535654928) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 47834057990151) (lf 16912449614) (lf 47834057990151) (lf 47834057990151)) (node (lf 9298167940976408625308) (lf 7231916391796985692180) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3506487))) (node (node (node (lf 13355786375) (lf 3195245) (lf 13355786375) (lf 13355786375)) (node (lf 97318524477583) (lf 7084360466799689891884) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323595) (lf 6789194527430081380360) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930605) (lf 8707755005684329529380) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44531361882121) (lf 11543273516) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322458773) (lf 8855446057362144362542) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916691) (lf 8559964867118130970636) (lf 14295916691) (lf 14295916691)) (node (lf 2007157) (lf 8707755016679445807160) (lf 2007157) (lf 2007157))) (node (node (lf 1261056277933637640) (lf 16107462768) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 12685058205) (lf 8265060184905422045248) (lf 12685058205) (lf 12685058205)) (node (lf 12691792317210438565960) (lf 7674584203072756809742) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3375377)) (node (node (lf 11879620745) (lf 15033171984) (lf 11879620745) (lf 11879620745)) (node (lf 48933703852103) (lf 666609718919331852) (lf 48933703852103) (lf 48933703852103)) (node (lf 827459) (lf 7969885233938512265236) (lf 827459) (lf 827459)) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3490125) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 98966515908636) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147973) (lf 6789032397843495747592) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258149) (lf 8707655918795945803798) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624254603) (lf 85766403489808) (lf 13624254603) (lf 13624254603)) (node (lf 11216124826914795126800) (lf 8265042159511796252716) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 44535523106831) (lf 7969885227341442498568) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057627309) (lf 7674728331454972461094) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1220629) (lf 12886237248) (lf 1220629) (lf 1220629)) (node (lf 12282388631) (lf 9298059832039456702516) (lf 12282388631) (lf 12282388631)) (node (lf 134705007239381) (lf 6789194529629104635916) (lf 134705007239381) (lf 134705007239381)) (node (lf 1990871) (lf 9002983993249698086980) (lf 1990871) (lf 1990871))) (node (node (lf 1581213) (lf 864785690750451728) (lf 1581213) (lf 1581213)) (node (lf 680003) (lf 123158724870216) (lf 680003) (lf 680003)) (node (lf 1007691) (lf 8560172033800502018062) (lf 1007691) (lf 1007691)) (lf 3260709))) (node (node (node (lf 4630618117) (lf 3473751) (lf 4630618117) (lf 4630618117)) (node (lf 90673421238057828838834188) (lf 109961632350236) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128107132035209) (lf 9002650693891923230728) (lf 128107132035209) (lf 128107132035209)) (node (lf 15369543845) (lf 6494001601647080685604) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552835717) (lf 548880) (lf 112711552835717) (lf 112711552835717)) (node (lf 7717953587) (lf 117659287601196) (lf 7717953587) (lf 7717953587)) (node (lf 53331750412305) (lf 6051171644292049518604) (lf 53331750412305) (lf 53331750412305)) (node (lf 1974385) (lf 7231952435987167510576) (lf 1974385) (lf 1974385))) (node (node (lf 954862087519248530) (lf 13691543628) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 499739) (lf 123157382692916) (lf 499739) (lf 499739)) (node (lf 48934106587207) (lf 7674728317161321299980) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104060407996) (lf 9003074071839315427408) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 10773348927598900822020) (lf 98961281417232) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125908377247941) (lf 9298167931624653324364) (lf 125908377247941) (lf 125908377247941)) (node (lf 6241755165) (lf 7231862348601457147924) (lf 6241755165) (lf 6241755165)) (lf 3506479))) (node (node (node (lf 1543577607) (lf 3539297) (lf 1543577607) (lf 1543577607)) (node (lf 8707709974640019669132) (lf 123155772080156) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 42336231399437) (lf 6493992579054663139336) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957033566408) (lf 7305739405685070168100) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 9961593105863934074886) (lf 10940022812) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 93091568025198314593337380) (lf 8265042160611307880494) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132505178579145) (lf 7231790286609372577804) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856721) (lf 8707800048277673082928) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3825393685) (lf 1135023665269669972) (lf 3825393685) (lf 3825393685)) (node (lf 8389140541) (lf 8855446061760190873654) (lf 8389140541) (lf 8389140541)) (node (lf 14430134423) (lf 8707908114877520871436) (lf 14430134423) (lf 14430134423)) (lf 3449251)) (node (node (lf 11745419399) (lf 1008916274136809488) (lf 11745419399) (lf 11745419399)) (node (lf 98531217821732469624815622) (lf 131955623329876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1843297) (lf 8560081965106489327636) (lf 1843297) (lf 1843297)) (lf 3359035))) (node (node (node (lf 11208417415) (lf 3482023) (lf 11208417415) (lf 11208417415)) (node (lf 11745452175) (lf 8855247897879028072492) (lf 11745452175) (lf 11745452175)) (node (lf 130305886871693) (lf 7969786148149640167432) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792233005) (lf 8707800041680603316260) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10035389073414974177288) (lf 1008901984982138926) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9002839869819446395028) (lf 138550143057966) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8929188018558074372242) (lf 6493992581253686394892) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936101522781798452) (lf 8707800052675719594040) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 221195) (lf 16912769148) (lf 221195) (lf 221195)) (node (lf 16980091037) (lf 12885540928) (lf 16980091037) (lf 16980091037)) (node (lf 123709622493385) (lf 9002749776382260445198) (lf 123709622493385) (lf 123709622493385)) (lf 3522833)) (node (node (lf 12416589961) (lf 16912449552) (lf 12416589961) (lf 12416589961)) (node (lf 48933166964745) (lf 1044912087619141644) (lf 48933166964745) (lf 48933166964745)) (node (lf 106994141370981130044981282) (lf 8560226080294565445652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260741)))) (node (node (node (node (lf 1335435) (lf 3440975) (lf 1335435) (lf 1335435)) (node (lf 59926672416811) (lf 100066027552796) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912455614601) (lf 7969624018563054534664) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852564549) (lf 7674728322658879438870) (lf 7852564549) (lf 7852564549))) (node (node (lf 909820592747806859) (lf 109962102112272) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 106114751783085) (lf 7896125292435443646508) (lf 106114751783085) (lf 106114751783085)) (node (lf 100948774286038799349235726) (lf 7969930263337716285448) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127393965) (lf 9002893904764476096550) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3557007381) (lf 1135014321366990912) (lf 3557007381) (lf 3557007381)) (node (lf 35737953558581) (lf 9298077846437966217268) (lf 35737953558581) (lf 35737953558581)) (node (lf 134704738771093) (lf 7969786150348663422988) (lf 134704738771093) (lf 134704738771093)) (node (lf 1024123) (lf 8707800060372300988486) (lf 1024123) (lf 1024123))) (node (node (lf 15033958556) (lf 1008900880973791248) (lf 15033958556) (lf 15033958556)) (node (lf 1728707) (lf 963882476215320652) (lf 1728707) (lf 1728707)) (node (lf 1810635) (lf 7969885230639977381902) (lf 1810635) (lf 1810635)) (lf 3211559))) (node (node (node (lf 9463472261) (lf 3359067) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 8265060165114212745244) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560226109437932765320) (lf 7231790284410349322248) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 6912794663) (lf 7674593222366639472676) (lf 6912794663) (lf 6912794663))) (node (node (lf 918828891447050372) (lf 138551552344080) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308936883) (lf 131952938975276) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192781) (lf 7231763265011608305676) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194609) (lf 8560118009296671146032) (lf 7584194609) (lf 7584194609))) (node (node (lf 1237015) (lf 1135019269370642508) (lf 1237015) (lf 1237015)) (node (lf 1007679) (lf 8265006136212335362102) (lf 1007679) (lf 1007679)) (node (lf 103366625961301253300994070) (lf 7674737324360576057356) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 8389402689)) (node (node (lf 15369347237) (lf 918834384642424848) (lf 15369347237) (lf 15369347237)) (node (lf 7822338331541218279556) (lf 1080980466318344270) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16980386013) (lf 8560027921910960783380) (lf 16980386013) (lf 16980386013)) (lf 3244337))) (node (node (node (lf 2617368583) (lf 3342691) (lf 2617368583) (lf 2617368583)) (node (lf 34637904994343) (lf 7084333445201925619756) (lf 34637904994343) (lf 34637904994343)) (node (lf 59928551661581) (lf 8707601867903835865096) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 7305793448880598712356) (lf 15906726091) (lf 15906726091))) (node (node (lf 95667109314694) (lf 1135014318951071772) (lf 95667109314694) (lf 95667109314694)) (node (lf 101716973740181) (lf 112161863598126) (lf 101716973740181) (lf 101716973740181)) (node (lf 131955422757064) (lf 8559955859918876213260) (lf 131955422757064) (lf 131955422757064)) (node (lf 1990771) (lf 7305793459875714990136) (lf 1990771) (lf 1990771))) (node (node (lf 5973155863) (lf 1080987066810892384) (lf 5973155863) (lf 5973155863)) (node (lf 4094009373) (lf 9298239977124063477814) (lf 4094009373) (lf 4094009373)) (node (lf 53332287348821) (lf 8559955861018387841038) (lf 53332287348821) (lf 53332287348821)) (lf 3178761)) (node (node (lf 11208532105) (lf 1080976068271767568) (lf 11208532105) (lf 11208532105)) (node (lf 109964519030918) (lf 9298167937122211463254) (lf 109964519030918) (lf 109964519030918)) (node (lf 123709890961617) (lf 8707691946493453205524) (lf 123709890961617) (lf 123709890961617)) (lf 3506491))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 35737416622125) (lf 8264961094718503436332) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306155323533) (lf 7231952413996934955016) (lf 130306155323533) (lf 130306155323533)) (node (lf 110016824881924623227781164) (lf 9003056033251550101540) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1204243) (lf 954862082686738484) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 100067638165556) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327403610181) (lf 7674584201973245181964) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664576213) (lf 9002983986652628320312) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10478164998020038606868) (lf 810733698323546128) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228309039) (lf 117660629778496) (lf 4228309039) (lf 4228309039)) (node (lf 123159866687688) (lf 7231916388498450808846) (lf 123159866687688) (lf 123159866687688)) (lf 3424537)) (node (node (lf 828759099600830600) (lf 8264916049926136627228) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535120437257) (lf 792714906532446228) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876131) (lf 8707836061681529323540) (lf 1876131) (lf 1876131)) (lf 3211591))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375433) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044936280432214152) (lf 8264925057125391384604) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 48933703852041) (lf 1044942873944719428) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990819) (lf 7674584207470803320854) (lf 1990819) (lf 1990819))) (node (node (lf 13490004101) (lf 3473789) (lf 13490004101) (lf 13490004101)) (node (lf 62125695688721) (lf 7896071249239915102252) (lf 62125695688721) (lf 62125695688721)) (node (lf 8117504253868195217548) (lf 7305793433487435923464) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639725) (lf 7969786164642314584102) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10134659219) (lf 12214362166) (lf 10134659219) (lf 10134659219)) (node (lf 11437260579666835947542) (lf 8265006135112823734324) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 102762974726248130400632852) (lf 6494001588452941152268) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664330421) (lf 9002902928456405270596) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14832345237) (lf 954848888546885648) (lf 14832345237) (lf 14832345237)) (node (lf 12953559225) (lf 138551351017536) (lf 12953559225) (lf 12953559225)) (node (lf 1007709) (lf 7231952417295469838350) (lf 1007709) (lf 1007709)) (lf 3440925))) (node (node (node (lf 1089541) (lf 3244369) (lf 1089541) (lf 1089541)) (node (lf 59927477755949) (lf 8265006121918684200988) (lf 59927477755949) (lf 59927477755949)) (node (lf 128107132035269) (lf 6789041405042750504968) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 7969885235038023893014) (lf 15638241477) (lf 15638241477))) (node (node (lf 42334217707533) (lf 116553870237712) (lf 42334217707533) (lf 42334217707533)) (node (lf 12953460909) (lf 1080958476085739564) (lf 12953460909) (lf 12953460909)) (node (lf 44535523156041) (lf 8707836055084459556872) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298226494919463764140) (lf 7969930279830390702118) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117108525670547) (lf 13423108168) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115288719541) (lf 8265096207105371308084) (lf 106115288719541) (lf 106115288719541)) (node (lf 9003002018649834406084) (lf 7305739392490930634764) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8389566557) (lf 8707908146763358076998) (lf 8389566557) (lf 8389566557))) (node (node (lf 1400995) (lf 900815587817930768) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 8855392030659290234956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510321741) (lf 8707836058382994440206) (lf 6510321741) (lf 6510321741)) (lf 3391789))) (node (node (node (lf 11074117765) (lf 3539291) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 1134992876326469660) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302231115) (lf 8707529810309797806088) (lf 5302231115) (lf 5302231115)) (node (lf 1621353597059760200) (lf 7305703376888051138596) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 43431850270731) (lf 107212853329948) (lf 43431850270731) (lf 43431850270731)) (node (lf 1482805) (lf 100067235512366) (lf 1482805) (lf 1482805)) (node (lf 62128917192721) (lf 8707502790911056789516) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312604388730732592) (lf 7969876242132420296752) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12282159251) (lf 1597518) (lf 12282159251) (lf 12282159251)) (node (lf 1548459) (lf 112162400469046) (lf 1548459) (lf 1548459)) (node (lf 14564384979) (lf 7969930265536739541004) (lf 14564384979) (lf 14564384979)) (lf 211113749512256)) (node (node (lf 1368103) (lf 1008911876090232848) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 1135030259721961550) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980353229) (lf 8560036929110215540756) (lf 16980353229) (lf 16980353229)) (lf 3359031))) (node (node (node (lf 9597689991) (lf 3309929) (lf 9597689991) (lf 9597689991)) (node (lf 11142049619144025096206) (lf 8855220876281263800364) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 100344827939107644646129676) (lf 7969741112153366380552) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792478797) (lf 7674737337554715590692) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 44531361898505) (lf 1008913530458210348) (lf 44531361898505) (lf 44531361898505)) (node (lf 101716973625493) (lf 116559910174766) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839151123) (lf 6493929530858903093260) (lf 5839151123) (lf 5839151123)) (node (lf 1990867) (lf 7674737348549831868472) (lf 1990867) (lf 1990867))) (node (node (lf 1261038683465875464) (lf 1135030262339436640) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12953559197) (lf 9298059838636526469184) (lf 12953559197) (lf 12953559197)) (node (lf 6510288981) (lf 6789140487533087719438) (lf 6510288981) (lf 6510288981)) (lf 3162383)) (node (node (lf 15637880999) (lf 14227767312) (lf 15637880999) (lf 15637880999)) (node (lf 48933166964805) (lf 138553498501216) (lf 48933166964805) (lf 48933166964805)) (node (lf 843877) (lf 8560172037099036901396) (lf 843877) (lf 843877)) (lf 3473729)))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 7379508363183486566428) (lf 11745468587) (lf 11745468587)) (node (lf 99135754527527676485861384) (lf 5534653800828964536328) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315726437) (lf 8560036930209727168534) (lf 7315726437) (lf 7315726437))) (node (node (lf 80396297311661228071944203) (lf 3244417) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 62126769446929) (lf 9298023798844391161900) (lf 62126769446929) (lf 62126769446929)) (node (lf 8707854109071898083468) (lf 8707745983091911983112) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057823917) (lf 7305739406784581795878) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14161207443) (lf 1008913531800387648) (lf 14161207443) (lf 14161207443)) (node (lf 12416639143) (lf 7822320306140008218676) (lf 12416639143) (lf 12416639143)) (node (lf 119311307530389) (lf 7969741114352389636108) (lf 119311307530389) (lf 119311307530389)) (node (lf 1135041812513849524) (lf 9002947964452679057476) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 990895282651824268) (lf 1134992876326060048) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 565315) (lf 13422411848) (lf 565315) (lf 565315)) (node (lf 778267) (lf 7305793436785970806798) (lf 778267) (lf 778267)) (lf 3178789))) (node (node (node (lf 4630585349) (lf 3539285) (lf 4630585349) (lf 4630585349)) (node (lf 90673421238059478307651620) (lf 7527172387765978988572) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128106595131529) (lf 7969633025762309292040) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676901) (lf 8707800033984021921814) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835723) (lf 131948912074768) (lf 112711552835723) (lf 112711552835723)) (node (lf 1080969475564880044) (lf 8855392013067104190508) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 62127843434569) (lf 9003074032256896827400) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974447) (lf 8560262118987189125158) (lf 1974447) (lf 1974447))) (node (node (lf 117110136348821) (lf 1008918479804039244) (lf 117110136348821) (lf 117110136348821)) (node (lf 105565532897460) (lf 8265105214304626065460) (lf 105565532897460) (lf 105565532897460)) (node (lf 9003002017000365523092) (lf 8707691942095406694412) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104597410012) (lf 9002983999846767853648) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 55528894341157) (lf 1135002771930857488) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840344261) (lf 117661435084876) (lf 125907840344261) (lf 125907840344261)) (node (lf 8389369941) (lf 8559964871516177481748) (lf 8389369941) (lf 8389369941)) (lf 3359023))) (node (node (node (lf 13221798021) (lf 3473761) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486564) (lf 9298113862040845713436) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1053954476615417994) (lf 8707538817509052563464) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16175145189) (lf 8707655926492527198244) (lf 16175145189) (lf 16175145189))) (node (node (lf 9961448974183116652550) (lf 1008913529384468508) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 64325255864341) (lf 8265006131814288850990) (lf 64325255864341) (lf 64325255864341)) (node (lf 101553901350691461298454544) (lf 6124985642184786214924) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175145169) (lf 8560181059691454447664) (lf 16175145169) (lf 16175145169))) (node (node (lf 14429905047) (lf 1008922877850550356) (lf 14429905047) (lf 14429905047)) (node (lf 4362575925) (lf 8265096208204882935862) (lf 4362575925) (lf 4362575925)) (node (lf 14564384919) (lf 8560262104693537964044) (lf 14564384919) (lf 14564384919)) (lf 3219847)) (node (node (lf 10847144907794593103878) (lf 918844280247222288) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217821735768226848834) (lf 8855401042256591503444) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6510338135) (lf 7305703368091958116372) (lf 6510338135) (lf 6510338135)) (lf 3178809))) (node (node (node (lf 10134610055) (lf 3244397) (lf 10134610055) (lf 10134610055)) (node (lf 11879702695) (lf 7527082324569524437036) (lf 11879702695) (lf 11879702695)) (node (lf 114912724082829) (lf 7231916385199915925512) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129722466349) (lf 9002902910864219226148) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 44533509398541) (lf 13087637548) (lf 44533509398541) (lf 44533509398541)) (node (lf 6936804533563976614036) (lf 123156980039726) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309215443) (lf 8707538819708075819020) (lf 16309215443) (lf 16309215443)) (node (lf 68727329300533) (lf 9002902921859335503928) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1261056277933621256) (lf 16107044931) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 16980091061) (lf 112163071557696) (lf 16980091061) (lf 16980091061)) (node (lf 123709622509781) (lf 7969732108252646506510) (lf 123709622509781) (lf 123709622509781)) (lf 3408145)) (node (node (lf 12416491657) (lf 1135030259721961488) (lf 12416491657) (lf 12416491657)) (node (lf 57729796874311) (lf 792710508485935116) (lf 57729796874311) (lf 57729796874311)) (node (lf 827427) (lf 8560181044298291658772) (lf 827427) (lf 827427)) (lf 3178821)))) (node (node (node (node (lf 1335431) (lf 3539277) (lf 1335431) (lf 1335431)) (node (lf 8633859947400709554314) (lf 9297969746852769595420) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 110514274869385) (lf 7231754255613330292744) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852630117) (lf 9002803823975835500566) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476787339) (lf 94568939094032) (lf 11476787339) (lf 11476787339)) (node (lf 11216124835161333678096) (lf 109962706092076) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 43435743043599) (lf 8560181037701221892104) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127590605) (lf 7969876236634862157862) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1946329107) (lf 12885450816) (lf 1946329107) (lf 1946329107)) (node (lf 12282290327) (lf 7822338320538517733428) (lf 12282290327) (lf 12282290327)) (node (lf 121510599237781) (lf 7231916387398939181068) (lf 121510599237781) (lf 121510599237781)) (node (lf 1990839) (lf 8707908145663846449220) (lf 1990839) (lf 1990839))) (node (node (lf 1843357) (lf 900814488306286608) (lf 1843357) (lf 1843357)) (node (lf 1614019) (lf 9298167929425630068808) (lf 1614019) (lf 1614019)) (node (lf 614427) (lf 8707745986390446866446) (lf 614427) (lf 614427)) (lf 3309861))) (node (node (node (lf 2483200005) (lf 3490135) (lf 2483200005) (lf 2483200005)) (node (lf 90673421238059478307602444) (lf 918820091125661724) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128107668906121) (lf 6051198663690790535176) (lf 128107668906121) (lf 128107668906121)) (node (lf 9003074085041038983332) (lf 6789149506826970382372) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552966797) (lf 1597456) (lf 112711552966797) (lf 112711552966797)) (node (lf 7717969971) (lf 8855446056262632734764) (lf 7717969971) (lf 7717969971)) (node (lf 62127843434513) (lf 6124958620587021942796) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584194665) (lf 7305739412282139934768) (lf 7584194665) (lf 7584194665))) (node (node (lf 954862087049461892) (lf 13690830915) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1007677) (lf 9298167918430513791028) (lf 1007677) (lf 1007677)) (node (lf 48934106488855) (lf 7969876222341210996748) (lf 48934106488855) (lf 48934106488855)) (node (lf 1139544861982818492) (lf 8707908156658962727000) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 88255274414894044026257412) (lf 954862082686615568) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111747289221) (lf 131955086458956) (lf 117111747289221) (lf 117111747289221)) (node (lf 8389369885) (lf 7305649324896429572116) (lf 8389369885) (lf 8389369885)) (lf 3522863))) (node (node (node (lf 2617319431) (lf 3162467) (lf 2617319431) (lf 2617319431)) (node (lf 8707709976289488437388) (lf 9298167905236374257692) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928820162629) (lf 7305649318299359805448) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742795) (lf 7674674287159932289060) (lf 7315742795) (lf 7315742795))) (node (node (lf 9961593105863866925062) (lf 10469531676) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 93091568025198314593337364) (lf 109962840309806) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132506252353741) (lf 7305577262904345001996) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856689) (lf 9002947953457562779696) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5972877333) (lf 1135023662652096579) (lf 5972877333) (lf 5972877333)) (node (lf 4094074925) (lf 123157516910646) (lf 4094074925) (lf 4094074925)) (node (lf 14430036119) (lf 9003056020057410568204) (lf 14430036119) (lf 14430036119)) (lf 3482023)) (node (node (lf 12282290311) (lf 13422362640) (lf 12282290311) (lf 12282290311)) (node (lf 118210990497927) (lf 138552693194836) (lf 118210990497927) (lf 118210990497927)) (node (lf 6510338137) (lf 8707655917696434176020) (lf 6510338137) (lf 6510338137)) (lf 3391803))) (node (node (node (lf 13355901063) (lf 3473779) (lf 13355901063) (lf 13355901063)) (node (lf 11745419407) (lf 98967589650476) (lf 11745419407) (lf 11745419407)) (node (lf 121510062301381) (lf 8560081958509419560968) (lf 121510062301381) (lf 121510062301381)) (node (lf 110016824881924623630630988) (lf 9002947946860493013028) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10035389090457605750796) (lf 1008913530592428078) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 9002857884217955877012) (lf 7527091336166825705524) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 6789140486433576091660) (lf 1744981) (lf 1744981)) (node (lf 13724936101522781667380) (lf 9002947957855609290808) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1286173) (lf 16912449603) (lf 1286173) (lf 1286173)) (node (lf 9298023808193998979228) (lf 116561118134336) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1008925627905638600) (lf 7231871352502177021966) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3358995)) (node (node (lf 15637881009) (lf 6420241642551826022428) (lf 15637881009) (lf 15637881009)) (node (lf 57729259986953) (lf 1062926485121359884) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925349) (lf 8707800032884510294036) (lf 1925349) (lf 1925349)) (lf 3293509)))) (node (node (node (node (lf 1597579) (lf 3457359) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 9297978754052024352796) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906183) (lf 8559919828922833928200) (lf 128107668906183) (lf 128107668906183)) (node (lf 7852564517) (lf 7969876227838769135638) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 109964249595920) (lf 1155085) (lf 1155085)) (node (lf 132503030849709) (lf 8265060173910305767468) (lf 132503030849709) (lf 132503030849709)) (node (lf 12322848423588720623630) (lf 8560226073697495678984) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 9298240007368016167116) (lf 7674737338654227218470) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5704491029) (lf 918844288233209928) (lf 5704491029) (lf 5704491029)) (node (lf 3825655861) (lf 954862082686828596) (lf 3825655861) (lf 3825655861)) (node (lf 134705007206597) (lf 8560081960708442816524) (lf 134705007206597) (lf 134705007206597)) (node (lf 1007731) (lf 9002947965552190685254) (lf 1007731) (lf 1007731))) (node (node (lf 303139) (lf 1080958476085461008) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 1008918473160114252) (lf 1613893) (lf 1613893)) (node (lf 1728715) (lf 8560181040999756775438) (lf 1728715) (lf 1728715)) (lf 3227943))) (node (node (node (lf 10000343173) (lf 3391835) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125925) (lf 112160655638556) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262138234951729288) (lf 7305577260705321746440) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 7969741127546529169444) (lf 1908841) (lf 1908841))) (node (node (lf 918828892453707914) (lf 864780749122306076) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12282388627) (lf 138550008840236) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395921) (lf 7305550241306580729868) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584161873) (lf 8707691961886615994416) (lf 7584161873) (lf 7584161873))) (node (node (lf 3691175955) (lf 116553870327875) (lf 3691175955) (lf 3691175955)) (node (lf 352283) (lf 8855301946572114755638) (lf 352283) (lf 352283)) (node (lf 12617996333166656897046) (lf 7969885229540465754124) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 7584096321)) (node (node (lf 12148056197) (lf 12214255632) (lf 12148056197) (lf 12148056197)) (node (lf 8412634141899923931268) (lf 14227767374) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101304989) (lf 6494001592850987663380) (lf 15101304989) (lf 15101304989)) (lf 3309873))) (node (node (node (lf 4764852231) (lf 3178857) (lf 4764852231) (lf 4764852231)) (node (lf 26941189316623) (lf 7379481350381815316524) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947140) (lf 9002749773083725561864) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1925323) (lf 7674728330355460833316) (lf 1925323) (lf 1925323))) (node (node (lf 9346855575561) (lf 864785697394393132) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025331) (lf 1008901980485697582) (lf 134702591025331) (lf 134702591025331)) (node (lf 131956429430988) (lf 8707529812508821061644) (lf 131956429430988) (lf 131956429430988)) (node (lf 13651140117478999998514) (lf 7674728341350577111096) (lf 13651140117478999998514) (lf 13651140117478999998514))) (node (node (lf 3825377289) (lf 1080987068958376032) (lf 3825377289) (lf 3825377289)) (node (lf 8389107757) (lf 138550679928886) (lf 8389107757) (lf 8389107757)) (node (lf 5973401685) (lf 9002677718788222386190) (lf 5973401685) (lf 5973401685)) (lf 3211529)) (node (node (lf 12416589991) (lf 13690830864) (lf 12416589991) (lf 12416589991)) (node (lf 963880284776317062) (lf 131955757547606) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15101305049) (lf 9002839851673342902292) (lf 15101305049) (lf 15101305049)) (lf 3350935))) (node (node (node (lf 1140924421) (lf 3449251) (lf 1140924421) (lf 1140924421)) (node (lf 26941189365777) (lf 8855256905078282829868) (lf 26941189365777) (lf 26941189365777)) (node (lf 130306960629957) (lf 7305739390291907379208) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091627) (lf 6789194543922755797030) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1543675923) (lf 12080930868) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 9297978767246163886132) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972254741) (lf 7969732107153134878732) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664576181) (lf 7674737355146901635140) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10478164998020038606860) (lf 819740897712504848) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1581121) (lf 123158187999296) (lf 1581121) (lf 1581121)) (node (lf 123159866671304) (lf 7305703364793423233038) (lf 123159866671304) (lf 123159866671304)) (lf 3490073)) (node (node (lf 1044936280432230564) (lf 8855211860285916020764) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 57730333745221) (lf 936838887815544859) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990891) (lf 9002983966861419020308) (lf 1990891) (lf 1990891)) (lf 3227975))))))
set_option maxRecDepth 524288 in
private def p30028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x224c3d08ff907aa423c0e881cf0a721b7437082ff0602097c12d85f51cee195c24f881f0e4a21d437a87430fb60d3c1a140cd8c7a068402c83910a9e4264188815101fa041c6dc802b01063f8c3af8761110621243a687a1000e073c066905ea13318f40d080591cae426417d81d10f3622043ae808302be009c01790491b72397c0c1851b1f89426672b854f02be05440838db8a12f07dc72450958da24232849c3d5100606444248d6d0f42424612f81cea11f0e440d0863d03a20f5417d85330e35422673a908f2111423631e81a107221d8c3b087df109220143d083d5039e14cc12c908d0e35423e4eb865303ee27c435e8e48a11b17fc359508b83ce4226738908782ca395a842c183008a3f12841ce3d0342404c83f81f51c92097c35d904d039d41fe8098e3d1c0e395c17e907f2071420635b8642a05b0684816507f8d6e413682687a2a0fb002400c86310a320f0283dc1611b71090e0c18009002a146c0994239848608e41a5507982860f5283bcf770ff941d673b85031b7141ce0ac8e06a0e30ba409b506f90921e82835c80320d61902836c60f0c8d15262a485a0a0d7212443350698c8e3fdc833cfd710bd419603a8e3d00ee399c31e806f1ada000c000903e8a2700ac6dc8107005e397c8248027030604cc2898521075a02ec04a85a0a0c717fc3855061871e187427e83a8a0bf06446b6505d8d62182a82dc0791f25416637086310c15415e27f83a8a0ab18c428c8fde9e930e5c7a4505380aa00bc1d3808308a2054c07280eb1b7235b48278cfca0a30114827c183200541363ef88690c85412e1f184130c8e184c72f5049805a00a467e504790921d82822c06d07bd410e01e900ca083016c04680069f97067c7e55039834240e281fc1a104be073c067903d8f3e1dae43e876aa07715341ef50398c7601840e843d987320f6217cc07307b90bd617c834505e940de0a38025042a036413c50358a960f62819c4270c4e1952536d033161a0d7c536503386aa0d3c1a88a788e27041c098470f8de22932354c7130bf21c3a352c6a90bee1a92818c4d30b76123a3d4c8750f511eb63f687aca05f18e4323502d8f361fec0e780cb1ff140ae1058268a05318d40e25027862e0c440ff50258a261682811c6e10e19408637086310e19407e0a3810d05ee0cba80ec30b0695406e33784c1014e352a80cc4b7098e13045cf5017814e28f280ac7df10d1404e31c863b1d3d40460838136a01f196c353500d812202f2805c6e10e21402606e821101220952803c3970b7216ec1e147c990fe1f22802c24f04ae084405d5003812202ea800c2dd02613ffe0d3821100493f8e02c8fe29ffb09643594ffb802e182a7fcc63d1fef0e441e94ff5872201941ea4ff38f2a21ee438887a9fe30ae41a54fef809a04ca7f6c1a50c151e463c888830ebd3fae43e87bc9fd31fac42f4829909220a27f3c8810f713f967eb88229fc70e441e980830ff622043ae4fe1841e09e2416c87f10593f7e1cb842d00860f027eec42b0ca93f6e0cf8f71036d3f661c783a699ab00cc01d8cd4879f0e441e74fd791021fea0d9c19f03653f5603480889fa70e3c30983fb074d3f463598fcf841e0d2a7e6c6e30b413f2e1658615006e06d27e4c61307fe191a7e3c7070e653f160838132817f02fc00580c09f8717041d684869f831c0c37e860a88d30da42de87350cb63ef2231c4630b0a11a27dfc5c70e693ef639987350dc218ac3054135826a003409d4fbb809a0ef23a7c0070e9e1d327dcc65f089d3ede00d80951f6b05447cbc5550b410f8603b83e08efb21fc3be43e18732155c1f0451f8c4e0eea288c5110a3e1682002c00500023e5a160c2c106953ece2e0848a9f63013409b4faf8a9a0f827d6c88110bd3eae79d8a3f1f53029c5004fa7820e05423e8c8710fa13e9627485a09f4718b423f83c29f4318d402783be8fef21243fb4f9f832a0aba7cec8830f213e6e370871a9f330b1c197479988363e4a3a9c7530f313e5e30986471ed60ea24ffc0a5014e27fa7cac44f0b4120ee438883a87b70e641ed4f9387320f727c8c1bb00493e3e1b1838c9f1b05dc0ce48199032222c4254f8b825a049c0124f8986961ba438d4f878b8214a27c2c39907c13e0e0d281d89f03222c40c486f90fa21ba7bfc6e10e153df62dd84869ef721f44474f798b7a0dbc39a4f7791061fc2418c88b10613dd63b9884c8eaf1d5c40f47a7910a1e9a41bc853106d1d563aa88329ee70a841c64f718fee21243cb4f6f86ca3d927b6c7c510fe1e1a7b5c7f1110621827b4c20f0d3606f412748738eae21ca7b3c1a703520d2a7b2c20f04a53d8e22685a09e970de47a54f6181861d5c3b880f68f0b1f8c3b9c8850f091d663ac87729ebf0dac107829b03723d7423e824e9ebb06e41b5824c9eb70b5c3f187c3910a1f0a7acc39b073a16827abc4e30a7d3d5603b83dc9ea719b41194f51841e0dac1a54f4f82e216dc0be4f45822a05aa2c0c5811e893d361b581b904a93d2e15983069e9318c41e048578f1e1fae440879a8eb71d6c3f547b78eb61eda3a5c74b10ae17d23d9c8750f651ebe44587ae9e8f13a42954f458b0a127a7a1c36b049d3d060b880a302fe3cfe07b8f3d8f0a22143b74f3b9e762a8405289a09e77028c05489de896712cc5db84a9179112ce25984bd1741) (ReplayFast.packedGroup 6 0x144c846503785fa426a066ce73019a316429890c9019a316473981fb1cce395c86b8e07072207a40fc8e3d1c920684032863d20be022421b865321b240dc8495099a132073a81bc5331c7a0194083815105f6426c3d187df100a3fe43cd88810f9e39240c88d6d0196038467e81830e260b1c192828f12da25c481b8af2a1b3395c73881631b71417e01e8cfd01c2417a86bc063072207a471e863d05fa426c3d187df100a0f5429b8e71086e4356044803f02aa36e2864c0cd18b239cc86485318732108c1ee451d8a3a15fa296c52d0b3614c2869c03f011143460ae8e70a193033462c8e7303f64322867c2291ce943361cb83c0a193399c72b81e903f238f472480650c7a275c21b80871ce205740b18e071b72041c45988b7004a433467e90c920bd43360458e491c7a024481f8d6ca0a7426c17d9052a19717dc35950c98c7a0194862c08d207d42a60e782971fcf3f9c3cd50a7868e09e21efc03d0111033673983df019917b617e81d089070e5c024848287bf0f7c73881650bd90f7e1ef85ed9cae17b484b43df87be05640af8e071b72144c84290a88a27146c28e85131cbd423e306908e8bdb03946b690a701d633f40728d6d07be18342f68e57211f413c72f861d1cee1b848628db902a6423a862c2e90a3a1c4216ec2e305ba0d2a85dc0e520bd42ce0c180baa0770e6481d50898bbe145c2bf503b883e40ea837d06f1005120e24183be8bdb056484743df87be399c2f69088a147120485545eda14617b2856c5510b41422672480e51ada0f7c7339089214f39c40ad908ea0a7153c0a843df87be414c72481f71cae42841ef8e3d20a639240fb8e5702b2381c85390a999fa064406f8d6ca14f0c041c88057214a426c17d82fd216542963ce88830fe205640af8e071b72041c0228183211a04ca829ce3d00fa09ec07280eb03fa35b467e90531ce218f41c88057034242f412c81cf0f461f7c40283d50a6e423e0c88e06a0a703ac67e80e51ada024431e805703420c048278e5f20a641d40e7908b84b2037283ac0eb19fa0e443ce87a311061f7c3f88805074e0ea41ea84510a661f4c7cd9074a0e7140c73b50538722015c17d83112136381c3ce879b110622043f8875d20a6054c0228db8a09f0e5c313842b00920efc1e0848108e63f7628585a0903f41cc72b47d3808a03948278d6c87bf078c72480e501d635b41ef8cfc8c2f060c02280ba8bdf0da439843df834a0f7c13b81d887bf02440e980dc819b39cc1ef80cc8a27187473b43df8bce185c28990891ce217bc40f8e3d00ae1f4c1ef481fa14e428c28946ef86260d2a2f6c1f71cad144e73386170bda39c48458e3d0dde397c1cb80590c1a207c041815b004e412470384830a260efa40fc5ef0bce1f4e3b088490f4242ec0e747bf8d9242da377c059005e187404190a91ced17b602c86170c1a17b42f3830101061d8c3b087df1092201444987a10fa61efc1ea85330dde38f484786e11cee187472f86c91fb91bbe85381a50c1a078c72490ad1cee187472f8fdd0d6a207c857825903b21d0c17d86ef0649185e73a86191cbe0e5c8528e6700b239d430c8e5f0c2e39dc2f685e7218a39c486390a98dc242a2863c08302ca056c0b080272092395c7038db903060ba438950a98bda179c3b187610fbe212440287a107aa423c2998537215238f2862c059060210ac28c80830ec61f7c40283d5218714cc2bd4859910621642fa50c182a6381a85fc52505d21c4285ec09101b942760ad8e70819b39cc84e80cca1771b2485cc259216d42d632d86a285230e3c01783a8819b03347398291216a38f285bc65b0d6542d67338623216a009c01790490602397c738839709060efc0ad85131c0d42d602c80830ec61d843ef8849100a1e8431e81a1039e096485a50b18a66242617d8150852339cc85390a11ce606940668e6700b20e44311830101061d7c3b0888310921fc43df890905f607640f182591c9242bc7ee8e5f074e114412c83830cb60a4410c86a2a15f1ad432b49099cce016418080830ebe220c3f883910602069431190af03b224245a1842b1cbe0ea485b8e770a0636e40ac90b11c0d42de370905c903f1b5c40f4539872e14e285ad08f0bfe1b2435950b382be381c6dc90b18a9e3e9a857c31720e542b6370815921531c6c18b8e06819b39cc066909da11239c48548e3d00ae428c72b83df0ebe220c3f88f93082a397c1c7909c87bf0e640418161004e00bc8248db91cbe105431383c1077e0f7c2748521215711cc2d0509d805e0ea483084ff213a39dc1748db8a153428c853c1e71cad429620a83dca1474224850c1651ce1427e0179060a13b00bc1d4906109ee39dc312900aa1130e6420f83dc819b39d47398e67019a422229cc04d0a71426e0d0863d03a1426612f905ea11b13dc28d83a91cbd207e1c18e48819b016418080830ec221243df80cd1c7a4234703881f061e056472b5095910a21342ed481f834a07640f181e704b2392440f8e56a11b06940f383171cae07640f182591c92207e35e865787060a5a180c027005e00ac32b40cd8c7a068402c80cd1c0e207c3b0830110920bec3d081d0903f020c0a98027005e195e6dc8e5f0a360e5c313853988560f02180c63d03420e446008bff0ebe1d8c3b0908d212a220c3ef88490d6a392442c8879100a)) (q (ReplayFast.packedGroup 6 0x80c09d8e4904de03323aeccfd2092037c041426f84de076603a81a5062e076209dcc59027640ec299875d1cce056c84ac5571c0d1d7603d840b072218e402c83d510061fec424888102ca056c0b088670eba395c7038db9020e421c73b82e9218e03ac67e80452113060c09850878c2240ba83dd08718b140ee03d8c59027609ec31f903b20f6080283ec5b90bc941ee83d815b1c0e41ce03a830d1f4d413e29b83d4a0773164843813b827639c2420c51b0af520ce419887f108140b631d82429fbf01cc7c24faf8d8219227aad09510551f4e3708631217d1526360807a827709ec03d863f040204ec70380750a920e647d7454984f601ec31f82070276381c1008075034a316473383910c720fdc02c8f55087a0e5c81685330ae20f543fd88810eba3f7c6dc8107009a1f4c7e28025010641240c680950a9140b602c830d00ea06940a8801b001a041c0868db91fbe1d740c888811ada1d9c07281d904b209cc067834b011a0e1c67e832f03123d4405c501584820d2a7aac07b07ee3d527efc05900f60fdc01590bb01053d560c88d6d01ca275a09dc27b00f618fc100813b0a960b3e03c8f84827731640a98db900aa09ec03d863f040e080473383910c720fdc167843d0a3601347aa85330ae60f543fd88810eba04ea3e9c04d072e069407280eb1ada33f403880910fa6009424084730216168209dc04d0a36151c7ef80832092060c09d8fe7865a06727efc0eb19fa428c3e94f5580f609ec2bc85df0d820e5c03d863f061e1c6c7cd85f90dce39dc1e185a108e239d436d872f1ce71c945f442cf9cce144c84485471eb21684167802f2092397c28d84731f750b3e03d863907220fdc289853307aa1fec440875d10062124433808301d633f43e98475059d144e03d83f7072215ec27b851b0a26397c01783a916c33dac817481f8ec6405432243dda02a1d8a167ce750c1e1aec322407b859e0e6403d83e3103e0f7462c485d8f4617d43ef885c912701dc81d450f8a1e168240fc07b07c60b3c4368e07103e4272436c3991ea9207e16783990f7201ea1eec06d07b91f3e29283c08f730f8c81a42cf9ce60b3c62c81fb0f9e1ee472447cf859e31640fc8e728f73395c5b080511cce0b3c62c80691c0e01ac71e90370f461f7c4498e730f7218943118e771cea0e0c35e87250e851ee65b082cf18b2014473380691c0e01ac71e90370f3622043e780671ada097c17e863d0012005403d83e31ce6195435a8383064a3f7c0aa82c701c236e48278130859f399c03d83eb1cbe0fd47388b6100320024739862707c60f0428583bf0b8214e46dc80510caa1ad4167907303ce392471e863d02a6381c0378d6d04be0394121879b11021ee414a85a108e611c48678cfc8daf220c43642cf96c200640048e731cce01ec1f58e5f0c4e0f8c1e083bf0b820fd473885391b7241f473b8e5705ea0b3c40f86d71cea1cbc3928b3a903f2d848168075103d2d86733807b1ce62d847f38e7107ea07ec62c4fe7a0e63f9a848c8810ecd41ce0fb8e729fcf39cc0fd8fe6a07f02340674fe798b2392481f90bb1c92316481f8e7300f60f8c1f58e5f0c4e079c71e863d0caa1ad402c8fe7009233f40c890c51ad93f9e31e839700b20efc1e085c10a161684239847119fa39d411481911ada097c1218fe7052940fe739807b07d6397c29c90c11b712d867338b61207d41961f18088a07f01ec1f18e7107ce397c1fa907518b13f7e0d090a896c3399c7398b611fbe07e462c4fdf9cce395c03d8e7307d6397c7ef85398c4e14e25b0cb611c7a18f403281a1072201ec1f18e731c9240b462c9065215e17ec2fe86270c46397c73a90a11ada097c84b81cf0f3a220c3f8909120e636e4083803f004a022c81f50c9842a09e2839c6271cbe183483980390755424622e9090a15f2d848168c591c7a395c724863d00ca068403d83e31ce642846b6825f039e1e6c44087b9212e42bc32a505380ca414a850c19120c9425e070909187be33f2847ce5f20eb010c04450659c0e395c5b0902d18b201ec1f190d4a05b01f40fe4fdf82be36e25b0cfdf16c239c27efc07b1ce60fd47ef4b6180f639cc5b086271cbe0fac7efc1e918b12d867398e5700f607a462c83eb1cbe057c6dc85398a3614e23eac88b0faa0d0a066ce071cae056462c407b9ce6033403d806d18b201dc7038019213a107c81a407b819a39cc81681fb00f50c062898fdf1cbd01ee73980cd1cce428471e863d18b240b403d909700de35b402880e504861e6c440875d20ca020a121c1a1212101ee62c8e0702b639c418081531b72428403d8e671c7a18f40d0902d00a2002400a81f71c92432404180eb19fa423c0c18243026204cc72f8329065a41d40ce909b039e15bc2ba814305062d82864c63d07221d8c3b087df109220143d083d50286426a839c6270c4a41cc72f50a183ce40b2827c18319f940b673390a11cae01a470390d100d638f431e80671ada01a47038e57072201440048015002610dc0aa8db903f2275c8168e49110203843f78cfd209e060c72f8133017613dc28984510745428672b8e6718b2428472b80510012207c03a806f1c7a35b431e83010722057c6dc90c901be40b467e8881210a1fbc82f50c986020e44041875f1106153c3f8905f1f8a065c2bc50938c46196c36486a2a0bf) (ReplayFast.packedGroup 6 0x3e4c02a807b082e3f2472f43a98182015401f806d00f618ec0d081f51c9202241f184171cbe184c2a4864510c2217c44188810fe21e6c0e7825901ba015401f807b0c260e3c00d809119fa00d41d4906109ee41c473b43c180aa01841e047b99c0e38f4030875d1ce2381c0ae8e568f17060c098801b01711d7602a83c185d60302180c06d1f250bae21083990a96411209fc65b0d3d03fe83b8ff68183015407f8e71078203046dc816303ea395a060c0550602381c034807b1cce03fc73883f3018218e401f81070eba18443098e771cbe14941cb813705d6412c440885f1ece04fa3aec3011c0e041c02a806900f6399c07f8e7107e603043a6c63920963eb481743c180f6399c07f8e7107e618e472483c1018201ec72483011c0e399c0d086390f710f06440885f1f5d0c0603d8e6701fe39c41f980c102ae05741e98db91cae18443098e770fa6397a07fc055060207d472483c101fe36e2241c62d090503fe3ae83e300aa01ec73383e91cbe010c7ea8e0701fe030403d80551cce1d741f48e5f00860f8c82b81c7034218e41c8808900ce35b412f9083039e39d43ce862d0906220c67e874d006241021e0c0c100f6392402a8e670eba0fa472f8043072e0f8c82b81a10c7218fc28d83c10bee18b473a86bb0c86217c440879b039e096436d86b28ebb015418088790eba381c82b80c1034201ec7338639205e217c44087b88ebb415c060807b1cce0f4e0d08639072240bc42f88810f361fec83c81d0860303040e38e6700aa01ec72b830107c60fa472f804307a636e40aa875c87a70154021839720ae01ec28d83c10c5a39d4812907e860301ec0608e5720ae156c733863900aa30045ff8f95205e36e442f81551102381c27d879b00d2414c72f800d085a0222060c07b1cce015471e806b01820f8c1f4908e82771e2c1a188530fb9030671e813b0182079402a40c180aa36e47338e57018239c40ae8e07020e40ec401884910ce3164824807a8183395c02a8c591b720c0403d8e670c720e44817886110be218c441888110fa1fc43fd87bd111e0f541e985330a9203042ea876787061d1a060c30100aa00fc2bc84f70a36417c72f8035074633f4228818301820674801821906fe35b414c80cb05250c5e08383168277015471e81e500aa01ac733807b1cae05540b18e071ce2415c0ec825903c204ec8178e491cbe064442f842d1ada22041ef90970ece40fc67e505780aa01ec30886131cee415472f504f8fbe1e8a09fc07b07e618e409f504b83420e443cd87fb03a242c41ea50498c723eba81dc05500d601ec1f9863907220f542998317862e0542812c03f1fa94006226848a9f2b0c0402a807b0c72191c42f88810f3617b47038069020e414a62cc1e11c910c0602a807b0c1a184c180487983ea3922419c067011120ae00580dc8f9f3fa432247b98f3642623b0c65b0c15033601c8fc91ed603323aecfd51c0d0e9e01c83910f3a1e8c44187df0fe220141d344fb80720e44430885f110622043f887fb074f0e9c1d483d507a6140427d85d3088e1664419853e8a433fa4323413b80aa078403d863f0a9e409c01c807b0c2618e41c8864710c2220c3f883a90a063e6c73b405598b201ec02a84031cbe0e5c2058e7107ee1ee4733406f910a20aa02ac05500de1d8484a40cd871e184c82b405580de14cc02a8e7118b201ec31f8e6708820e4431c805907aa200c4248867210e058473b8db9205e3f243068e5f072e01343e7406f90f2148409d8e4918b20c447ca8db9020e3e9c009800900a201dc03a806f1cce38f46b680cd0eba060c800823901713e5602a8e7102c2316243cc7611c0d21063c283848ec30154738815b18b11bd61c8904e8a43015483d8e708a273f342d0810f09e909be2909024827f01ec323906d0c2239d473b865b20b103360d0807b0c721d8c3b087df109221a43d0906d0c92073c73a86b521710156066854b0276392462c8055027e015c37a413f819a04fc703807700aa04ec7248c5900f60c447cd81df1f4e39dc71e8db90c2218ec01586471ed601dc7d38db900f621b47cd84131cee397c308850304db0e3c1d4413f8a2638f462c80cd02a636e409f8e5f0826210209fc1531b7201ec31d81a107320e3c309802f0c8e218442f888311021fc43a6879b074e423481c84510af20bec09f85df0e36001c2ff86e701163e5202ace570276392462c8055019a09b462c807b02be05646dc8e0700ee21b4083841302a2064472f82fb062e35b41c78613005e38f43ae81a10c7642940e8426d8276392462c826f00ab015c02a80531c7a381c6b6826d03b109be066813b1c921d8c3ef886910f201ec436904b0c7609bc71e4f998342074243cc76110921e8403d8e070bda144c71e45ed834218ec2f64513859e033662c807b1cce0e4431c8059019a144c29983d510062124433902f0c22184c73b8e5f0fa636e40a9903a8e870dbc1a546f583be38f2289ce67019a316402c807b0c7204ec724851306221c6c7cd85ff0dba39dc308902f10c2217c4318883110221f443c879b111e09bc71e81a1039e096435986b50d9a39d439287430dea0dfc7cc45139cce033462c805900f618e41c8813b1c9218fc70381df1c7a054c6dc8513087a1f4c73b8611205e217c440879b0ff641e481c503b8a9e381a066c07b0c7e))) (q (q (ReplayFast.packedGroup 6 0x36e411c8e6b1c82398c1c8849500be21a40d08e7111161ff440282fb209e05440e780fd020e36f401c874f018a278a11cc055047238ec71c849500be18e47fb8fb99fae217c7dc42399ce2017402a823902a20bec7fc8f988473015400d810d020e3eec72e8db70c2600e432388611eee08e47ec845101793e7e35a82391f3e02e27fcc7a10fd6200c42f88691cba3ee635f8bfe9b730f8407f8031010a021c1f180551b7239ac720849511160bec7dc81509b730f8c02a8db91c76125402f85218c7214847fb4db99ce202141f180551b720bec7fc81509b7301746dc4ff9810e3ee600d810d021e3ee27ddc8690a433f5c2904fb9847202e405e818b21553e8e2dd84849b733e64484c7eb0a43217c7a040ff83ea00c404283e300aa3edc7dd901f0a4236e44848e3b01fe38e2484c1a11f7224241c78e5c9b7333ec6798cf910d2184c7eb885f205d2426046805d1ce23ee472e80351f4514861f18fbb010a021c2168ff902c6148467d8cf3199a1254083890911151486071808d0a4238ec24a805f0c7236e47fb452180ba3ee443c810702a20bec03d860d0c22183c7378e6d0a4a14841e184710a25407e72a8e371f7233da7fcce691c7e3ee467f4fbb9cd639046808fb980ba0234071849510d236e66dc87fe9f6f00c47d7c0851f093eb6309807a9f4721f43f787eb000e3e6407e890890531afc2ec84cf1052179a7d0c5d508a21342094c129022521f601a887c9f2b06645b24f698c3a09b27a9c14307a93d2e35f8644806300c40c94f418d7e179a73bc0431ceb189c1df4e718c7618f47354e678d86397e7fb90670bcd395e17e888a9c930aec0894e078b3e121a07fc639092a017c01a80ff10f9192e41387f28c93217c2f3c64b0bce192243fc5251e910276226809c874b11647ec40d39fb2179c7fb403180d23f54006815105f6034c70383db007e00f4021802700aa07e40f481fb006221fc24a8877196a35a46b18d671aca03bc22c87f10f3a058c7bb8d6f074a13dc08f8577032e260243fcd6b19f6391c71d80e910fd00c670381e903f23f54034800d02a20bec06983db007e00f402a80311116397c6b140319ad633ec071803081a701a470383db1faa00f4021800d00aa054417d8e4900d207e40f480d30962125467d8e3b1c8e21fe046805d04be21fa724cd6b07ca35a2069c0d301ab03a40718cf481a7034c1f28e4501aa38e2703cfd5007a010c013800d00d201540a882fb1c0e392472b8d711ad632d46b4863910fa1fbc7bb87eb10c21fc45ff8d630d8607846b24e579c9201540348fd5008600f4006815105f6381c72b84951116397e4e880e901c633d40f08cf29caf33ec07189d69c9301a41ed4e3d9ed62ffa703c3db0ed31da473583fb1cb936e63b580d09adb0254239875c99fb2ffc309803910c23ddc1364cd58c723fda62cc05d2059300631d81ce81ab18f406a48299052219a5ffc6130c89224631c86c31fee223e7f284ce81ab017412f81cf207a0352445c7a3110b41bc3f8488387060c92440c6230ca921fe067903d0395034e6b58cfb011a38ec723825f00ba00c406981070ed605443cf82fb039521f622c8fd290f339a40b18db68ed30fbc1f28e628be718b41df40319c8e35ac71d8db719f6068412f805d0062023406987690ed61e7c0e581cf05f617cc0a880fd0e9d21de0608db31ab236c443ac8690c7a097c402904f039d21c672386c31cd521ae083901e90b7004c7db45139eb2144a429c35d1e811e2e022878a90a318ec7d7484986be3d4a18bc075062d211e1f99086908b0e5c82c484380ca40da0bec17102f91cae38e872a8363067c0d841b7833e06da0dac19f036905fe0b8817e830305c40c0417982e205e20bdc17102f50e8e1c783a2874b0e3c1d243ab871e0eaa41fc31d1e95072e0d081ca87ab0e441ea41cf8342073a0e6c1a103991fb614d8f6887a30e441e8478d8fda1e323c0c7ed0f011dd63f687748fb3214c3ec481590a621423efc85310291dfe429877e8ec71f7c3b1475190921d42401c8491005023e43a808e902721d4409477190ea1dc23e2c87f0f891f5e44287d68e9322143a4480f910a203a3edc88b0fb5041644581048f8f222c3e3483d90e22242413c87d104d001e44080068dbf21dc36f465990d619622fac85b0be9166642385988fbb210c2cc47db907a16623ecc8450b311f5e41f859886871f741a147778fb20d0a3b2c7db06851d263eb8342820b1ddc082408f8eca023a003c749000d1d463a8800690d318f403287fb892a3fda3f8c06521351ef61cc904485f30e6417c47b9834640a23d1c0651ff11e6e01b8cd48ebb0e6c7dc4549872e3eea291c3971f45147e1cb851e842f069c10b444f8736113a0e2c1a303890ef61cb83bc87870e5c1e142c583520b1227ac39d09e90efe1cb83be87770e5c1dd407980f23e0a1e0c3971f41030602f80651ac501561e08e670182017c6b6819100a914860c385231f890f061f08054875301a483a40cd87fe033212bc55703a30c447cd407b8c76068429081d080ab0154703807b00d60ea472b81551b72434c1d48e571c0e0574738805508421d740318e6684a309441a38256875301540f2807b9c0e38f43dc83c11ce2055c6dc807b00aa0184060806d03ea39241e08e710c7606841d48d6d04be073c3d187df10d2) (ReplayFast.packedGroup 6 0x114426e43a3803604da198c27121790c96244859d091d051631e806503420e443f58fd705321fc41ea808b028a001a14cc63d00ca1fac14bd08b039d096e3098b6110f908d613b8f82822738f443e407b89e61ba408940318a2e143a002c07b00d6096c0028f851ad5001612d807b00620f8c02a81e903ca07846b88d650c721b0c2f3885f1fae00146b7826b046a3582135c0630de908d61928d6e800b00c412d807b00aa00140f48d71085a35a41f181e51ace07846b286c30bce218c7bd88611eee08d46b08063092612d43b3423581de32d436183e3046a12fc3b342358c260e8c7e984f7007242146ac400584b601ec01880551f6e35ac0028d6100c60f8c0f481e503c2021c6b88d671aca18e40ae86c31ade179c216886110be218c6b48f771fae209c309887d1fee32d443c81551ab2060c099801b2166114426885d50af1001612d8fb71ad62fe45fd807b00d6071c01883e300aa07a40f281e1010e35c46b38d650c721b0c2f3886110be218c4328f771fae3fac41387d1064a35bc2168d690c2621f465a800510f242146ac803919fa3f4c2288121046a09640e9829502a2086400d80bc846b3e0c17d8882800b1b0c31c83cf1fee133c26680050b9e169c22b845309c61f6c3ee87a50f660e0c14b8299041608d4198826a864b359c18b8ff884b701ec0f4807b03ca01543a7803107c6096c192842d0a42015424a88751c99034e01a8459099a20944118f771fae034a290c05f092a124e31c8ff71fae217c24986c30bcd124e3938e44864b1d3c12d805f00aa125401883e3064a03a42908e4c864b0c9472c8e7900f605747048163062e36f2192c25b00621d3c192805504b6125401883e310510c9602f8055092a0f8c32c425b80f6079401884930ab617b412d842100f601ac1f1805510ee078472388710bce21847bb887d19f600f407483e30bce21847bb88631fd639543098879064a0bec32b8f82864b0f8c2f388611eee21f467d88650fa2218c41385251b6e060c09a8133058e006c19290b306fe1fea43cc3e309ee15d41d184a913d914961f185e710ca1f444308f770c2600e4292826c90ef00c4249842100f601540f08e4710eb03a44f1452587060484192449380f607943a7807b00d600c41f1805509263e14735843910e2179c4318feb104e01ac7c28e4701d2010c72a83e30a4a195e12c86568ff73e840ce45259f0a391c0748e55034a3e0c43c87fb030617642688451216602fc00d813102660ae41b5852505e121a62b189ea8ff70e5c67d85d909a2116c736862d0cb61f6638b860a8e9f078403d47298a4a0f0a32cce4b0cb239e2393c6390c2641a232cc6391ccd19263308093042d17b62f68e6b086e39a22f6c421084639e2280cf6b0c8113ee2b18bde892739a41e9c06d1f090d0e22b8fd284b70d0c210825a868739a420b8e6084bb16ec2f240c18b7a1cba047c0610bd901ee01883e3010e021403d8437084607e432981fb00aa023c6b18e351c7603a424a89e2811f01540478d671ade35ac060825d02ba358212ecd6f0c7a359402a825d05f63e6444587a110060f5436289f1096a12b42af8be3176e2f542e085e484bb407c6b7408f811e03a412f825d116e22cc4d68e551cd221e40ae8e05020e4324012408f9c8e392c72184950ff6222c70182fb02a2041c0b1887680f700c402a807b011e0d0a1d3c5b90a510d0e1f18d711c82393412e8faf1cd5097602e887481ff16e42d0408f80f600c402a80ff011d096e2168e5c81ff0f8c7d780ff1ac635946b580610c761b0c2f3885f1fae13ec1e940ff80b603fc71a8e3b0d8612541d3408f80f600c402a808507c63ebc3248bfb17f235846b18d651ad6068431d86c3072203042f3886110be218c7bb87eb1fae3dec3f881cf0f460f5417d825b04ba12442498fa702a2356407e83431ade10b46b4887d007233f43a7850109c6023c3ee434385f60f541c88bf917f614d47cd8d750c2217643a087250e521c9c3ec83430cb20adc42c464981fe38d471d86c3092a017c1d3c6391cbd03fe07f8fbb1c8d03fe62c86c30fd6192203dc03107c601540fa80ff00f635c47208e590ff60e9c73547fb892a395a1d3c1f5084239e40ae8e5880f703fc0fa803107c60e9c6b18d6700c218ec2f682fd0f42200c03d84fb87c618443098d751ad2415420b8d6f0dea35aa1d3c0ff0062021402a83a709f618e47c28e3a89f707d471b84fb1c72184c02d83e30c8e217c7eb8faf0ff638ea27dc42d02ba38fa1d3c1f507c618ec27d83a71ca63ebc72a8fb910d10e9e02d83e3074d13ee0fa83e3082e13ec7dd8e5489f7016c1d3c9090bd903fe0188085010e0f8c02a80ff17f62fe46b08d631ae218ec7a08d6b018235cc65a8fad087235a42ad861300f60bec0a8801b021a041c6ac83a709f6073c2f382591f3d35ce31d83e31f5a35a443e87ef1eee1fac43081cf0bce096435a86b9216e35ca7d6c1f51ace3d046b5808507c610b46b78fad203f05440838ff982c635627d6c63b05f63e64445807b0fd61844307885f1aea35cc2f3865b096e22cc4224f418c7602141f18421082e35bc6b480cd1f92356443081071eee054443e82fb196a3eb400284f7210903fe01883e300aa03fc7048e011f5e38144348db99fae217c11cc3e31e8103fe0188085010e0f8c02a80ff07c2)) (q (ReplayFast.packedGroup 6 0x3fee35786c90d1e3fec11a81b90402021406e809701223d728a3c2bd069545161cb8399087144fe154913e974b292486e8ba4a28717e438d512f86d644ba7fdc36b05721c5c1a5821104263fec06e514180ea3e0a89fc3550d5e0dac18d8aef178a0a0c1bd80cb070a1f843d78269041244ba89ed009227a01cc220513d80ce402289dc01b02a144e68968b7ea26f1b9c30543d388860f4c21c5135875a1212899c097042d44c61478289156d44be12782db069544b639d8be2a257045409e8166a25304bc0c751278cea12b476a512586d6172405b818f05ce0942891c0a7224312b481d510b8cea442a88fc0a701ed447642b8f98a237032c1344fa186d606e41548fa0a233167c242511786d604bc05b818ea22b085471e51138b6e41da888c20f1e85443e1d78636a21b0d2412a510b814e08ca884c4a500fa03ea883c7df0f55441613491038f5e1f82880c18305dd43fe3d48232a1fb1ab43054909898a2422729c7b91ca5034e1f280d2a1f7171c43f50d787d2435a280c40b0a0117b607485ec939318ec4e444538b0a114a84ec35d2139096e1f7825a8fa318e43e8472787d21c9a873c5cf21cd433e30f90ce93230a0c4c8508b8952422a7d6c3591f593eee1b58fba8a1f018c28743a580660e92266c03b0999148601c852084870174121410582e6041236fc71f0dbd43e61ae90a4a1c70d84871482b807620aa71bc0651c6d427e200909ea06b0e6481a424b8c5e092a394c6310e51415e1b490569cef10bc73b47b9809e1ee2852c5b5214943de0eb8067040143d6096818ea1e716bc08f836102f943c60e98318a1df16ec26b85e4a1db0d441448384a1d716c483b50dd8b6a4372874c28d10a5439e2ae8f568b33111c2d68598a1cb0d241a281b9049d438e2db817ea1c3130407b50df80e23e0a34ec69d1f7d4376052817ea1b70bbc0928ffe8497011c12581c4a1b311c423f85a0a1af18e4309902f005e218442f8f771fae09b42af90b08e971c7c390874a866b0cdc19a87dc9803015c60045018c26140484f4729809a1ca286ac03b0c4209b2868c0691f4d433e16881b4a19300247c947cf8f9e073a6b9c621007635cc16885249ffb18f403287eb1ffa073a863c03b0c4206ca7fdc0191ff519663108658a18b048408f897ca18303940414f538fd63f5c7a987f0a17300fc09949b387c6020a4c9c993015226ca176c63105d942a601e80ba82270fec08940cfa122033a4e4c60f0c89269679d898c8bdb0fbc2f647bb9ac20a563dd829488ab11543ed49958c5a010c21490a885db109485c428185da26444ca82811391264613e8285133d0bb64c889ab05162692025c04b05d942fe38a860aa17702a44c850b98a320eea5fcc05917f142ce0268712a16301641ea50af8bc615fa854c479077d207e36784dc8d77016435d860f07ee18e440f47bb9f3a1eea7e3c5c306de3f1a852c0a902fd4286340868d0c15427625485a7015205fc72c908aa13718b431585268f931f243f250998cbe168284bc5ab1f5942560a4814d0049423e27485710a510bb61769066a11b0e5c1cd8484a117169c81d50878d1619fc30550838dfe1c14305507f8eae20d283dc0ad004941e62d5907690ab1dd442a42378166063a118c237066608c283bc35d014605fa838cf0b193e0fac78d506f8d9642d2834c3e507fa31fa81fc4e30abe141a5fdcbfb0b41221e2d98887207d40f62e5903ca0c30d4413e9060a0cf18cc0e244538b22114c2825061841608ca82fc6650e69416627187da8ddf1bbc10150578b7a1cd2829c6f105ad412e1b487348f6f09a43db849ea0931b9c27a421b84360b4a822c7af04d141061058281046540fe33a85b30e5540f61ba8734a077111c23250378e2e40ce34786830c1540b62de83730e6a1a1c7de4faf86e63eba814c1b905dd407e31690cc9ff3075c18c4faf8b7a3eba7f1c78d105d3eee0dc82f09f7313a42ac4fb7888e127a7d7c6930e693eb608e817c9f430bdc1a4824e9f3f0f0469d4f698a1a16827a0c2b30fa9399e72c84609cbf39640c047b78f6e208272cc8130f11395e22785a0910f221c40984649cab1dcc3bd4db7809636da729c6a90c660714386804b0dc614a271ec1d304f10f6e03b83da831b188437a4139808a04e40c685a09aeb01c46ba4e378c7a073a3a1c7110e160ae43a14e0996c20d2a11ac071046936f60a187f09b6f042c0984d7584ee03723b2c2690f661d92484c4b7098224226b9c5031ed135c624a8fe28903012424083be92133f6483b87a28c6b18d44844d6b8d9e40ca3c8c7910369359e1a586e58dca0b126b1c0490779358630a86f49ab318d402783c297f702543ae4bf98c720fdc0168615103d2d8633082169213013c866481f903e020a448c00b089d220e2a285a090ff11ac2d048798a36152243bc04d10fd21d62d684e310e3119440987dc904b189c4124829859a20a2415c6211fb120a630f81b4874b18841d2482788360be2412c415077d208e2ea819c8ff720ac04447d18d860fbc32247678bc615f23a7c5011fb11bd601982230365196601c82cb0369195e7ce88610c8917b624a88908a6300ec3108521059614963fc87530369148627f826c8a2f0f8c266450f8a6e0fb41ea44f380820222267c04104a1133631081b31ee209b2249c06d0a61123e7ce81b48913) (ReplayFast.packedGroup 6 0xa6c12751d39e7a03ea72ace5502dd473e2d891cea3a316c41a991cf823e05f28e6c06700d609e28e5c0df18d947261b591bf854e14728dcc11f207d45ce14e838ca11b004401181329f4302940bd4e1786c2437265cc3611e9d075e65c81d71f4246e270ac3e9192532e60eb829d06d61476196838c83af14745bf832d03ad222670b87251c291cae444872a98f731ec3928c7883af46fc28e836b211a243c48691730372472415c81d705de06740958cb8a39345948b9d08d237e06e40fe91730a3a2434487819d1972436e0338069032532e60dc836b197142368df836b071932e68468f5d0692436a612cc25197203b46c051c7984a304c0718c72a2e706e41b5803f007a45ca88bc5c5222d47168718f3d01e5470e3ac87b4a3831f1c3c14c35986a1c9461951bf8a3a0a9c5bf508d816242328dec08116c546ee0348150a37314745c0832d0a3a2e041b582a7071942361b581830156423417751b79a3a31d406f8d82a36b0f8c32351b3840e07fc0358f82a36300fc17a451d86fe14748964ff982963fe2484c6210076242228ec6af0a3946be058824c9eaf157c7ab51ab81962f1a28ec51d17cd45ce7ae834905dd1476163818b055206e40ce836b22e60ae41948fbb05de04bc28e8aef172a0a0c38c8081235a31d45ed8bc50f7a0f1c766519f816e467a8b9c2c703160d547fd917315de2e541418081070a1f9c3b891aaa35b15a45e951298b8a44a28d5cbc52353032c8d3c4b101f144b68968be6a34b3fcc37c51a386422d6233ec34905ed19ee42081788bd319f42f4867aa2db45b411651a1813e467a886c36b221a0bba8cfc1b9055209428cec6b1144d466e04f80a7031e17245da50b585ea18bc85a518d8f5e46328ccc4b7178d465e2568bc2975713045d551958d2640f27decf591f79464e0df82eea3231a447df51039576463488190eca31f0d4c86e518d95e22aec5e3820b2235462e52a90dd176546262cd859f0919461e22e8edea30b084c1a5518394ca444c503518185621f528bac0cb16e5456606d9158846f04ac11b516d83560bba8b4c0cb227b0df4891c20b04fe45d283dc07101b941860519113201b4184804c7a90f113ed6061819290d7281c86e8ada8b5f401400490088317067459a82db225a448c2d7886b22e6216c1b686ab03160d2c10b80130036025c04d8fb50325216e2e4900c83170af48b286ab06aa44fc7fd9173070a1f8c407818b10b619340e081ff0d9a1b4c80683af064940361aa913f2019216e1b68f6711ca4554305916d125d062e15d82bd06da3d9c0c58f590c1619340e08203010e021483d885aa20319d40538d2090d7067489e836b0696440410982111ece3eec42286e122d217ec347864d03861c2412882ef0da604940c3812b064a0094227886aa2fb3afc3928ec0a2d345a4305870b0b8a3d62880c36b047a440289ec6ab057a0d241b58f670e3644f48be89650c1544f61a486ab057a0dac7b3818b016202ac5fd8f59212a151c3059033032619340e1824f0da644f28bfc151032545f61b5868f038609525fdc18b016e2fea8bdc5cd0b4145e62af8bd2a29703740c945af8b5e452c0ce5177841645d68229112a2970ae41b68f6706961aac10b801f041244fc1aa8aef178a1c5c1bd80cb04d21ec43d3914b09aa172485082de8b5f1aac0ce82b906d60d2c1048f670e322bbc4b28bc517b61c5c141837b0fb2032c8b481c304d21bb438482ef0f622f4c08a806f0b5e40fa8b9c32116ad45c64099120a2df0eb4192516d8b662f12891c6af225916ce2d98675224545ae32d824ea2d30dac17882f30386061c7ac860aa2cf04bc0ce5165846a3e0c03a8192a2c7032c5e1516184120d2a8afc321168945761d783d2a2b70d241a382f0a2b303640125157888211e421f48e591ca239c305477f8efe1fa28a8c32114f925764ae895f0c15443e2d985b71479423615d8024944f0dac7a88f67057a182a435c5a109ea0f5c2a3843885b72cd489c886b211a1abc5678a8916e6032c35587df16da13544878a270d1a19341d786db064a19240f582db05ca443a513ca89159e09fc105890d121e45543ec8a27167a444c1be9045a08a1e0a3efc27f04160d7c2d98675014e442c3d587df22422dca846cb35227221ac84686af22a21a34340819d22ab0db42e48f671eb2182c15e86e70696454c2d051518d5e0c6c89f835522a1453e1e9800900863e14220508d86aa2cd489c886b0636453c13d86af06523fec1c287e30ee6423452a91131571454e225844d042d42368a984d50b9242341b686530d560b7c16dcf6705b60d2a8a9c355063609ec8a8c329201b3fec1c287e30f4e452a42dc0bd201a216c0c9514f966a44e44358fa1229d0b7e32482170136122a16dc2df05b60af4887860aa29f0d5418d83291ff644fc1c287e30f4e194c36d84d522972bbc55c8bb30416442a89fc28305122992892cb4b01962b127fdc37b1ff53e86357913890d721ac154913f121a243c8a58193033a44948978211062206e4128861701623e8484a8f9aa297452c8a6c6530db5452e357912f0422037403880670d9e45260dc8200a27f44fc435c6cd10d53fee1bc8ac490d71abc36586c906d63d9c7fd819306220f840ec81b9040202148a484390a9e3e6c4358150a2930c443418397108a40cc435871502a1)))) (q (q (q (ReplayFast.packedGroup 6 0xcac55c830582561abc59a8a5522261e2443987a90ee21e0c3e380a306be2d5c5f18bc5056619b414684b7171a08cc36380fb03560cec31f807d060a3fee0e382009fcf18a41284c25823a05e2602c4d522dd18de1da86368f931f2441f4c038246414a5f2c5b71f591f263e4838497870d642d8812302f92ec601f8130971b0d6c889811d16c71e1c3e282d295cb005409842a5854a0e32556c6250e191bee7b682d68def007400780ba8bd71bec2f586f692cf34a464080df1b11061e68a91cb1af504ae0958967030d25a630a81b492cf0dbc179490f895a36220c3c19d065a061a3f2c4df0fca02fc16d8d1a921b00240994187830e04ac1b78f7291ef36846a380df1939212626f8d1b0fcb40648cb8bb08f0b004c00480bc8e5b007c00880b88bff0f8c4154303a35a2e520b3c78521d904ae095816685ff130405380fa84cf0de41c2412b82560a840c3412b8256059e0c3816716fd04ae196812a846f17fc38d421594aa2f8c5569113201221220ebc57109d20eb47c3412b830e04ac0b3c6af225904ae5728f8f0256061c15c890f121a43c43ba8ff90322051c88a802482573e3c572818703ae2d8c1338abb16b22e041bc9131064243b43f087e70f8e1dc409582b106922f1c11b82790326071c09e830282573e3c1338b8116b20de40eb8abb064243b43f2877d0fc61e9c5b19131180630141a8896912ce2b941b681870696082410a874911ee34548cd8115025604948ac80251af6037c636816700d60bfc73f426796c63e3c89c423783ae2aec0c380c30e5a0aec0d48451046e099c8ac4b638d5e061a5b0cebf1c8608ac68a4ae59f1e067256fc4e90ae217041d6852695ab052c0a38024956f011402382f4955b2ae40518a54952b44b45bf49fd8b823e9216dc2db13fa029454f492f812e2d820c3c18706de0bcc4974a65a38e309406f80e71a35257e2e5818b2079216e2e38fbf0d0a3ef216dc0a3202d061e0c38329125e065416d885a929f04f47da485b830e075c4738abb17020d4418d8ffb070a46343f0472d8dfe2ed216dc187125e06540eb88e706da0c6c16382db0e5a47a4105835f10b63fec1c287e10f5e446c5e2485b925e06540eb88e7030e0b1c16d831b06da1cb48f4820b167a2d8c8de837d10b5172686d8088846f17241b6823690b745d45b98269238646a2396c8e714ca2b3c1af885b0e5924be7f38186919f13c42d0477586da04ac8c9476d8efa05aa133cf590b9224ba0c3c26706da061c179c5cb207a3d9c0c5c65b1f79061e4a7912d119e253c0eb88e704ce0db416386ab0eda061c8b2877503160bcc2e491550c9e070410190db046e0222396cadf15aa2b14396808109620c843f387e50ee21df407c80fb0186027c0c9912b031d1dd67fd91a322050bce0c58774830f1aac1b68f6705721c6438b834b0c92085c894801b003e026c27a860b0b42061c177c2ef0c660bca3bac77504160dec26d8aad04d2032c8928a95173e0c84366895f1d712ab61a887b10f661e9c3f3910b22be43b254ac4db019644945cf83210cea257c77a477595be2b6c56a85b3095a029c04088170eea03ea3b6c1d711ce0db41638abb14ca2a941aa818b06f6032c54a808123521db43b887af0fce09a41c282091fe245424afc4ad09762e324a7c8cf16fd23de1b6809f030645b2473d13f11ce2b3a467c19504cd1bfe256911e85e3454c1a54267833a075c37f836f04ce3f1c39887330b8e233c85a90930cb61a8c0e082f105720aec8b290b90405239e141827f1511239684880d6919f1bfc1b782670e621b341c64743a01208ca37fc6ff14a91cb67fd8ac50e570c841c246ff833a2f9c0eb8aef23ce47741b1826723d2028c105872b05720d7417882f30356045437f472b8416028c1ae81d723ba05c438e91130f061e243d4822d109206ac5aa82f106fa460237fd18302f116061be87d48a7f174c7c0883105c3127c2c8853e84cf06740eb836304ce1bfc3828f6705c2233c4fe876121063efc35580bf147a137c80d8a5285c3099c1b1838d04f63d9c38286ff0e0e075c2c091e705c2082c8f087af0e56032c35982690cc20df43a18b568e57028c1b18f670e0a1bfc383872b0ec22f0c7df80bf09be40645cf866f1a951cae00f801112be42347ac894f0172171c396811f125e19bc66f42e186c63d9c38286ff0e0e239c55688e5156e1d8408f8661154a3efc1a584b7017e137c54f82e1014a33622c0c7050dfe1c1c1b181d711ee299457287612106028c2d890eb15be3efc355878915b62bb4409866f2241099e52a81d70e56479c8ee91e90146099c5f291ab23323e045e384b70b0243a28f5c5c10909458e26280fa92bb1e1c3be816884cf1cac8f391e901460d7410581d723ba0d8c88987830f121ebc3d486e1109208b40d59163238a09a4133807d06fa071c1018b550c4a0ae44ae8661069547a60eb8ab8a3cf0ab47c751e5829e064a395c3630dda075c8ef872aa3c31e943c1835d0146478411986651f7d478e2568852a3c30d748758ba4a3bf0ab41c651998eda466407b51dd850e09fc55b5183a01208b2395caf1140e299457691830b6e0d84336878d0e55476e05191c4a3af1e243d48230984f03b461341d783ae475c2e5836b23b61a1c7b38fbca3b7075c81e91d6a3b312b406580f6a3af47240ce51d5841e) (ReplayFast.packedGroup 6 0x475c87c42ff815219bc17f5139a272064a8b0c5c31f821cca184c34b061209e28afcf710cb14556319870ca2a30cac19682c4a27f18bc0e25139a1fe0d2a704c01b057e3822084c10905e6065454a5137837646ba179c37505e544c608d90f48223044487a512b86220cba87fc31521fd449660d8d4702c233623e4c3790f91447e01e900285b7002c16d5109a30a1aca881cf59226e168287fc10d21eb1ba416250e18b8a0dc405890f4a17f02948e990dca16b047485a509185661bea80cc34f05ad21760d0885d03993ef63c283de9e9f12ec07d4f41824240fa3a4c0c321210e8e18f82d68593002c1d1422f8f4e1d24164822e816b06ec05a4be386e60d2a5d2c1bd04a1294e22586b28f930c743e44a49837a07fa3b0c24d0cb618bc34f46fb86b21bec5e1469d8132113a11ecf671e821cd208dc01b002a0372084c19d023604241b2820f06963d9c14e812b21fe447c10786b10dd2182c16287ed037a006c00680bb04990426084823d02350c1e18f8306847b3d3c2e183650d3a04ac15386c722ca04d411e8a491426281c0908a530d261d8439882110dc21c440de8fbc94a728f452982870982137c6e8423d82562cd41b282a70d8e45947a785c30d3a04ac5d287870f8a08f45f18aee847b0d641b282a7071a0c6c3638f4f0b861a7434987610e62084437686e1047a1c440d58fbd8c9e0944854820097c70d9434e8be29e9f0d947b3904b1e831a1c7de4be386b22ecc8c58be3014a1e24143877123b22f12084c11b1e9e042452a4dbf84d21edc3d8858f0e912d8e2e085a108e614ba084cbe702562cd45778365054e40642db871d021244fa576c37d1e8108f608e82d88213042414383651ece4594153812b17c61aac5768761042208f405d90a90022003400482012296193c85f81508ec31aac1b28f67054e0d2c898911f0d1e1d82576c365054e04241438be30d5616dc38e812b0d2a45448984109825644240848ac122562c6489287890ee247645904109a2122bb43c4877102122bc45da80a523b22f1a084c365054e406438e85b7227e44245768aef22ca027c89c87890ee20a9c09583650696447c158809f0b6e1c7480c83591ece2d5c5d99103023a2d8c1be8109035636fc12782610ec243843478be2a21304ac59a82a7221245545f35115823a0d640b88b6305a6161c88a47618dd21d827b6cf6d1f59455638e85b706ca406489fd13f22a308241ac817115de2d5c7d6837d056604ea89fc5b7049a0d2c0d582b116c70d6408e8b631f59442604f91090f0e1f145f3809f02562bbc89f9139841244e289fc3650696447c158871d20320d647b38b57023a0df416b81090e4a375c374869b0ec144e638e910386b22d5c1be9102a2633d9c1a5824f223e1ba40de860aa25b011409840b5816a0932601c35917863db460146eb8dd613c4162512b9426029458c51259426438c59b42c385860d2a88fc60500460b1288dc01b001a02ea576c35921ba2bb45da510986b2309287fc36505361b1a870c28721c12e961ac8bc3174942d60908a48a14b0dcc34e505f834606940ff5041888e12b424f46fb82461bea80dc1bb016a09427dac2a70d8d3d3e08d82a716670d94363410982e2027c022817902621e0c08491610fa92bb608e8f4e8237046c55c48cd8d221cba42dc3690d8d1f9633791710f1108c600e800f0171085626a914c82370674118821506d2046c15086af14a60a343f288cd10b5046e11886af023521262da91208237046c1468be2823708541188873017e028c1508848820b046c082487386d221ae7b3885a8f4b0da439946c786560e3216dc00901b908c60ce8ab9042a0da47b3885b017e0b6c09582310d563ef42d186c714262b0458c8b2104fe1bbe06591e28d8f04ac1b48f670d563ef42e186c7140e2924156827f026a048466846c795de0da409591df04fe082c377423195de04ac10a83691ece216c16d86c704620c6c1ab827f041621ac52991090656410450c87a505660df43d787c71f6a0c1a435c20b04fe04ac1b482db0d8e02fc377c38b20bd1b1e5098b33158242d458c835d05ff410480490a4846308541b4838d04f63d9c42d82db02560d5c87f8a0715da21ac56d901b0f1219bc2608ac50ee21ea4439823105fe08cc36381ab00fa082431f86eea1ff0854105835706d20e3413d8f6710b60b6c5f1918b17661e2433790fea0bf04741ae817919a21e2409a87a90b86417c11951158f8a1dda884c6650cde3efc51e510382e22d5c08e82b3027605e280dc2b306d20c7c08e81790f0e1f1416b86ed0e66171c80d50b58cca19bc7df8b18a03702fc2e1813519a51db63b68786a02f2e340c94215842a06725c6c271055d24be1bc90ec860b09d44974215842a2f9a10dc7c5043508561828a5515722e3480b8215055a2bbc88987890f521dc4051835f025609fc80d86530c9e42d4588808123522c8285ac20b22261e243d4835f014609fc1198665045a04ac38b870d22fa0b341658d230f16376210acaef04fe082c10a4fb5827a3ed41344db79b6e149a80dc27f041608b480d8232a02f0a841c68345068e43c40c88e3c860b405c1828ab8a12301f407a5053a1a6335a80dc66503561b6c8848206860b04ac59a82a1060a406618f8b56971b2e34195901794aa2ae45ab8bc522d22bba5c6c2a10636)) (q (ReplayFast.packedGroup 6 0x2fe40418cf5005e0f0468b41818ba60df436b860f0196221c10582690f6e1ecc2c88447089219dc42c8725056e1b7a025c50109ae02fc36786cb0da6136425286b5009621dc11385e300fa02fc15a899713a2273c4c0844706ba08041e0818121ae00bc35d8d50830316d42308d3b102e1aec3c6802b03010ad603e866921ae0b5414182b504020f04685466981ca18e402c8391242a343c30789c90f9e217c13f8fd71526221c7fa42d5a1ae0b5454889f915262a0c22385b508c2415c40b8a990f1a385a16ac27f056a344c6858225078233ca15ace370fd6217c428422789b2135c36586cf017e012c43b850100fa1b4c6aa8d110bc617846a78227056a0b5413f82251c6e34043ce87a107823ddc4018d391fea18642af829085ab355454182050402415c1968a991ca61c946ab42b585060a243578a5e844f02fc688863d1aaa0e4403e8997139e260411282270cd219d433990f9040a27643c1878706361cd482b872f0f8e1f141b789c30dda26c413e815b107e0b5415a885c90ef0fdc914404b89ae02fc36784d9009621dc7c983d9002600243ae89d31592353c20089a71a71274e201840b13a62b262ee888293a734dc4d3c3bd077e09bc44ec6311e8d21de6a085e3081634fa025c50100fa135c05f86cf0d961b4c26c84a50d6a21dc44e889f132e27444e78981088e2b2433a89d90b7a1cd482b872f068e0dbc4e189b104fa269c10086ad04f2012c7e082f919ae048c4e94ac98b6a1194470c8170f1a43e243bc0e510ee350c17c8cc690ef039403e887705f23e4c03b85e31966056c8fd48779a1a350402b860f0f9e09fc14181991505140626b80bf0d9e1b2c36984d920b648ac2808d191a86178c69f840b10ee0594693487791c203940ed8877152d23864cb81db044a33ea280c4d909ae1b4c36586cf017e1ad4915863907ee1404690860f0c8a217c7eb88e11b6e42c4299826b02c2339c8398cd091c334540b28db68a03136426b86d30d961b3c05f86b524560fdc31c8059072201f4252850101ca23847cf860f0c8a217c7eb8cd52162221c144822504fe2b242f191fb196a435c1e08cbc9593136413b819915913e7e03e921521ae3e7c10348e181ca0fdc4708cc7046a0cac54b828916c9238607283f70c7201641c8860f0c8a217c7eb8cd52162221c0ed8876910f174c322885f11c22a444fc874b088e16d4820817110361dcc40787d71f4211842718cfc90ef0a24112827f196a08d413b832b159114061fb86b517f2265c4e889cf088e14040ed8d030d7619d4017802b13b233e466685bd10ee1cba280c3f7139e01f410383c10a02270c44386bb005e0e0c6924887870634ba280c3f70c721ad482b89d90cea221c90a85011a7548ae82d8d551a8248a491581db1a5a178c0b28d4ea457347c03e82071a0208944cb80e5198a08d413b832b14be0a0c541522987ea41b62f18d4e9b6f178c68e42e789ae02fc36786cb0da6136461085e30bc2307c60e906d040a3044100863b0782305c0668c0d05ce04d40258db6a0db416c60c863907e641b442f8fd704d6303c913c6af03b1277691389f30cea2772913c66f0cda2782817c61307d240ba37cc4fd0c3a1be2323c63b0c8d381e2e08e070a5d1f3e31d87cea213047c3b691ce9fb718847ed4f5186d63d4488452258bc216827fac63d1fe938ae0ac8e2a8bd700ec27e82cd0bd620a290dc2d11bb53bee90d8efaa44731f427e8c84a44316e42934ba78e4a317a557caaf0cea2e9a90fcf2d1e6a13f4786521d8b82149a7edcfdb0755486e3928efc921b00544864f71807620a47b883aaa4333c543928f129fe7329c3928ca88bd73fcc2f5521782f63dd42ed4f558b4a173c7aa903ea42b35442f18d4a9e8f16e42b78f46a4270da48c852118b5626324afc37512bd3e862da8fa08bdb017c2f651f186a647c2887c5a9221d433e01b90cea12f0d6484b474d805a0152067c0650e99016e02d80ce8a9b15341ed520f99160fec652520d8ac62ad2905c35d02fd47c61ae91f0a41318c41e1520794ca039407080e91835302e07880ef1815481600980090171480e29585290e12480602483bea3ff47fc76951b7a36e47ee8fd8c2f01d6330a8ccd19923fe03c461751ffa33236828fed1e123c7322c8f18ca4a3f703840728c1ca3f3167c2ce852aa3ef006c00680bca3eb042c09951e78346479a8f9c43d072e0ebc30551f186c22a3a894c36d225104a62768128a3df100c78451ed8b56214a8f4c35302fd47868f08f1107d63c828f3c1a7049d478e1f48c94a3c30fdc2018f00a0c708941118d4a8d4f18ac83186a6a3bf189c8664b798b5216945bc51dd86a60d4450051bd8346069410142bb834646f2094c2bb0251475e2fe86030d4d472e02183bea38f16a42d585a714813da62b1856b1725145628a8f68a38716a42d585a5149d461e8c38ef4a37b06940fe51af9e323cac1fb8c9ca35b18b41dd4a0386a60d441aa8a02a357450c7bf51a98c621c2a8d1c63b0225462e8c58b7c9723159c2b58b90a33709fc566519981ca03a464e51979a3a08ac72551938ace2dda8c6c379158d462e2ae8b76a307384c63a81531ba546062b1856717a145f62e7853aa2eb158c5be51719b16320c06f8d2aa277004c89d48878cea0d7c443516f8c0a1c6a8b6c6050bf61c428b4c0a90cde) (ReplayFast.packedGroup 6 0x12b489241dd83ba12662de8f5883bb1aec30085fb0bca16ec34f85b909f212643028397114a22a445181dd09561c2c90f44f98022214400f84990d7617942dd80bb0c0217ec34f85b900460e5c27c894b11ba24f44ac84b7014a34d46a384ff0266336227cc011003e02ec27c8939096e19ac6a5873b014a066446044f98022007c05d88c7125a19ac05284c11a951266428894112e61c7446983610d7622c442888d302e20d0c492839900220e5c00f843b0bca01f42dc85bb12a224cc05d80a5095a437469a8d471a7a1e243c684f90ee2166424c80f490a316fc7ac483f853a3dba3e8c34312551f3e7688e47045634623d9c5bd0bc91e8e1b4836315591b7e11290c68caf215c7e5434386860f8c32b447d844635421a1c3e308fa1b7c1a1447d88fa0e5c1cc874b0d9e0d0a3a5d1e107ea102c2008f028cef0f9c1f98c8c88fb11f44b2874b06870d0c33b474b8e9615ac36787a28f4b00ec7ed47a387320e5c8f1474b88fa0f8c3a584e10ced1d2e1f183430dbf11f427046d787fe325a23ec6d70d760d0a122c47d048a02f236bc6770d770e6c1ce92248cef0e641cb8677191632541f28c9c8cef0e641cb867707e20ff4780467787320e5c78483eb1e310d0e1a18399072e19da33ec4031c2919de33b8c8707da322233bc3f907ce324a1a1c401068519ce1b581b90cfa3d72334c2b906d640a232bc0190022022230dc399072e136432984388a0302947334497822a32e2224c787105a14121c0c5df1eb10d0e1cc8397080e0fd477f42ed89aa4512041c05301ce102404142e780863d2215bc61b056d0a6630a87d0852716f43d242918d6e39ca135c9df096a2e82069c05f092a038c069422780be125466a417586863dac31c86b917fd05ce0b98175000d077645e866b114506c63098403052105165a1832116c9040e4428ff4819f1c942f4404b894a136426b86d30d961b3c05f804b019e355468f8bf517e6307c1808d4107220514662805f03ba34040cf861b044a06c44cb8a9113f22a4c22385b50932031c0cc8a8303260e0486e8fd508921e0c013803f0f1e1f6c003810319b906c605f8d551a3e3404112861b036234b41c1826b044e34e41df83bd0c6216e46ab872f0e4a0b345478f8f14f106c60d8826b8086089c69c41b18362079468841b19a3e18f4121879d1f3a06c40d990c7058e00dc69c8cdd15ca41d20eecd1f09ae13641e08d3903ba089e1f3906c83bb07746888041198a18f412187a11006178c7ea8ff51a9e14dc67641458d9e033c26b80bf09b2012c60f83011a821b4c68f86cb1aaa1294033822720ea34e430c85e31a9e051411284f31a0105161f380bf1a22019c1358d0100761124266878f09ee13fc0a2829919ba33b40058fc484d7019c279418180ca1f3a067c04b05ce135c05f804b019e1b2c26c86b506020a4c135806720ea06041768d431a2634ec31c86130c8a125c42f42ed8c1e02fc0c0806720ea178c176863b0c8a218442f8f77092e34cc69f852120a5125e033829900160222176c4a51a1a140431c84968303019c83a8180856f08940d9426b8526136418084d7017e012c06786cb0d6a09ac15b818100860efc176860d1a86344c31c82d4830306041f483f30cad060669983ff03010bb6307830105da343431d82d485db18e41f982ec8caf178c69b46418026113a176c5e31a1e0b568268c58856f32fc66383e907e632f466183c105da177465a872f1992089416a426b89ae02fc26c84a50d6a09ac30a85010c760adc3228cc710c208947ce84488a0318546898d0d044a18e432b844884d7135c26c86b504d6344c6638d03056e0f043098d3a84d71ad4307826b1a1a32fc15bc05d056d09ae30784d90d6a18e42808cb50082191442f8fd70bc63f54661826b1965140631c860f09b21ad402f82b7092f33cc020906b0bc63f54687826b19c90ade12f87ce8527136418084d7017e012c06786cb0d6a089c0ee82b7052618e424b8cb51a06017c30785e319fe190442f85011fae33e413580431faa338a280c86110be3ddc7eb83d50a6609ac2908ce3062e333224bc639072202fc252819f0c2a1914430885f1eee3e747eb874b089208945fb8cc700be33541ea84970932140401d826d10ea20aa280c06b20ea34ea224ca9113f22a4c0d881b3218e111c2da8359006e397c230429383ba350c65f8cfb044a179c4cb8a9310c6032c0f28feb1a4e0e0c14942b783ba0adc1f983ff1a8633ec699822500860efc1de86310b72351439782d58e4a2afa15bc1dd03020fa42f18d511a6e010c1df83bd0c6216e43978d530e4a2afc15ac22519fd06062f18d3e819f1b2c36984d709b21ad46098d210c1e0c0468c80cf1a0e01ac0c083e920ea345a0c0c6d309b20c0468c86b509ae1b2c690860f019e341c9138180844f01ac13b87fa830318e411340cf830236dc1808d190c760ad4320885f1fae09ac6738fd5001a033a15ac069044f339c2f18d1d20d609aa0c0c3011a320fa41f98d171a3a010c2ee8089077a004c285875d0b41012e26b80bf0d9e1b2c36984d90d6a14040258d1f1a0e34840c083f70806102c68c8d171a3a3e4c1ec856f00120ef20c0c1811a323e4c1ec801300ee1d746738ac902b634720c0c63b00ae272442f87eb1f32219c8238fd710c2183c3e781a1094a0e443d18ff50302))) (q (q (ReplayFast.packedGroup 6 0x5c00e83112295126625a84988577040c194823111d60a2415d819713a614c64e78960857723fc0078021003a02e44e888d50262047466841038462245445682bb20be08c40d281a311be0c844938653086e10bc2118435116625b429888e90206222c74248e99d96222e25b89428207222c3f88103096e1e7402a8ed31d8a3ddc2af90d491bf0aec82f8231034a003c00b81a30112194c2178423086a22cc4b685311d6a3adc7218e7f12123ae2456c2bb001e005c83248978a9e15f2298c53111d2225c14588ac8a63226c488828d11bd0d9e26a91348463069c0d4823106d20d2a118c8eb1ece0d9c1b18531046217f430381a30e1a2b24392897495932b2411582291ca12b2668282251a4514c629888b28e9f0fec3a74aad9cb63afc1118d2e8a633d9c5568531070e417a298c36706c627440fd800f003a02e430185fd002e00840d1808902620f8c3298437085e1a8469d8d031a5e35442988cde955b0e1c15d4a99834e06a41b2834a95270da47b348e985120a3c4744a918dda0b5a547c08904012a0e35780dc923f157c48f4a6594ca2a0c6f583fd1bc12a0e1f583f11bc5299661f8c3d07ca310252fc4d30bc908f61b9823c944f13642f249f9810227762b4861a8def003c00e80b9214a1bda4ecc63b0735274e1ba8f6693a3235405188ea939f24544e4c73d12e90c1e159830693870c7484849b194ca481c6058c2d01d633024ccc9dd1332267c33589a2934f269c6268e1902be36b24d3c9a7188205646ed49a782aa054c6404997825627524bcc677190d25ce0098009017525c62da811f02f60e843c48787102620b44b2c4610b22141242cc85921b9257e2e984b109430f1c2504903832e2d540ca8903167d25663128f7e92a31c54302494ba37600347ea494781461d0c83c490392061cf44af8b5c928314ac859852692730dbc39949198b7a062a45ec5b1024622f211fc23f04920d2a264c3ef09923f9466a418b83161cd2247c0370c8a33f44308121091d244e02990c081e703cc79e817e91df3fc438d465d8cba0254227401180224582469c01115a9232e0089158918f00448ce48c58022289a3ecc0110fb122de008903691470044819488f802243f243bc011212921460089086904b004485047d18022420a3ddc0111f151e8e008902c8ed3004482e469f80223ffa323c0111fd9182e0088fc088d3004423446058022182a012c011004918063cc80091049089e1f7888f044d17ee0738d708b9b010c1de4599820e422228ac4e90ade149a239c18f0a5214ac024863108e60efa0bdc11f02f5121e0088253049e02447c8445384461eea1cec76900a90e66008871720b90e5e1cb83991a8e115c69b439988b6117478443979e5a354422c8f1287030ab436341dd8456088c76a402387de10246434011802225941c081dc803f138c08f84530fb500662b3859880230064008839d116e2592008c3990702191c0ca8011073218042fd8023003e415c24386a2803f0e5c1cc8011032a007c01183690c0217ec43586a3211a15e42f7854f22da137c7178df7065a055477a4397873200440ca801f00460da43328fbf12ca232c2ad893911de0e5c3378773109a250424cc5d10bb50e5e1cb907921f2228a1cbc8d30cde2312011c3810045007e1cc8397003d121e1cc85e3090d007e00f89650b723d62011c965003f008c2e689728023004400f83710c021acc14e820f118d008e39c8970803f00444288646802318043598011003e145405d802309320e7448989648933126430086b30a2a007c00880bb0c8e008e10786010bf6008c3028365053a094c1a5869f22a2227a323c91912c914564b890a50a2a25942e6c73912f114562dd8f58873b0e041cc439b8c8e3fa40e6439787360e5c1ce80310a2a21da17fc35d05fd0e661cb87d10732251c21c843b03ba259401180110c0a24640fc81fb071a0d941b4836706c61e8c24381310a5a17347ac494783ba259448c84df12e207744b2873910e625e249ec66f21391cb614e8fe0890f18042fd839b072e1cb424383250b8e1a8248cc9190e7e25c207cc28f01f124762d5892492272474489873d12e5247639c873f1239232e2d585a5119524ce1fb8c888c37473c08f8e548c13204c42740198c1224cc4af861b003124ce00c892b86fe208a443c5670bb63dd48e742ed8eae213c2ed401980320ab448c4019923217ec00c8011003e0bb41b28363038a221c35780dd1256194c496d027032524ae3e885d5110e1c642be488780321abc7c182ed06c617ec1b28011038a0e1c00c801103fe07f4329808885db008c302838d0d8e45441a586af065a17544968019003e03740ca82ec8687032c82042ed8bf618143868397110e3d640c9916f0a9e0d0c296892b0b9a194c176492d8c02007c7ac86af0b86085c8b688c0924b176c7ba909692470ab446e48b7928e12d445b491f8286442246ec3271f1d231e1c680230c0a45441a548c38d2240f2460c3730d261cc245ecbc31fc6141a458c4ab207522a62e188a58d26412a44fc3690719221e0118011026121de2e1852e90eb170c294485da1ca3eea42cd0411f021e0a35dc6752139186e39e89788b33047c90b44f98d6a137a0eec4f90c36077227ccf590686248c1a185e10b76247c2df88c30b720064008801f113e02ec044908d014a) (ReplayFast.packedGroup 6 0x225439d88ba912b0e3c2de823d032e226444a80a90cde16d423188170f1a47a246dc90b1212119c26c84d311c5229e0a1871088cf119c45388f90f66065c46d48f9914e119c47c87b311750ece1d9908e91f3229c3d988a708ce17942dd85b9127623e44ab490583ee07d422148e3926e25bc2608500914f119c484855b0ae615d448588e3114d23f6482895291c724241a98395072224144ab894d0b7a1f4411e836f11c623f4051811d02f21e0c41889110a7524161c7839511fd229e1c78395114e23fe2d8811f08924742233c467121615d42ad890512a5119e48588ff0352242445a85b7071e0e541c98953023e47443c48787102620b428487250bca16ec49b80a508cd23fe485895b0b6e05c40cb907d12a625142e988fe9223174c49f490b832e235a484c199122d24162db838f072a047c22490f292073f8c8e74501871e0e4c8c785b50a0122be26c88ae91ff1c741ca83930fb61e0c87988d691f3047c2d1838f072602947d0878910261184256894891eb16ec52f48f38dda2b7a478c3631fe123ae15481bd0c9e081a469c5d10fc21fa47c08815093e16142ed4775825627ba094d12905720db419487751fe2024c46987690251234e15c83290eea3fe401248cb855206e48d948c99f5a470418348bf8d0a02da45cc31f06422c2a0eed06303b922de59a8bd30de22f9a459c5c3001d228e14d8e3c913709dc048907a90ef16f443b87350e5e0dbc447c631201521de23c91ac804300ec010485184fe082c2d9910706bd21164cb8b10904b209408e812114652096507811f161d1c2e16891a50369003e007870a8fb3003c4a8418b801e062a3e8c00f1231121e00784868733003c1cc47bb801e47ca3d1c00f2205004600780108ed3003c4694707801e232a36ac00f0fb1182e00788b68c0b003c45145fd801e223a298c00f10ed1496007885088d3003c4124389801e1f42171c00f0f7508c600787a2834f003c3b441a5801e21120d1c00f0c15040e0078468816f003c3024025801e0092010d0d50c42149200ec15702c6384200bc15702c2312a007c00f020608c2007c10305c617f4298889b122a040c17181a703461c1c1b885bf016e479c126800f0bca008408181a503461b24100400f8206069400781a7002e068c00e84d909ae022405e82010daa093a172c0a9201a43e2081c2e505460b94150810285cb0e2417281038206226e49a891485cb0aa4172425586e2067205bc0b70d2a0952172c38902060b9448d88b30a610b9608182e511e61cf445988f485cb0abc44d810304f6003c00b801d0a6223ac7b388b3032e0ddc48580b9117e037436886cd0196028c8ed8cc700fa1c948de82e5199122ae2dc88c89137040c45c838911361cf445988aa87130e247b348b3832e1c1a12ac1a703460dc412a4103820622ca474c1bd23a9237e32d86da91b3081402081fe852b0adc11282948bf70fc42fd48d5812a11bc3ae429f853e3d92466c6250c461cba464c575144d222e23b846b1fb90546006800902a107760ee8d1a8c0f12d430343678b820d9a0bdc5b102f519de1fa86768cfb0fec33e41a98b7206a23e4c36522e514562dc85148b3301142cc465d9206286a23ac4750cb908be1ab822e8e230d3c3e4435f86be442a385c369031508c654c82308207040c54986f785e60672303c27f019647b2301c35921b9040e4e98103152624522fec3731ecd040e37b85fd02060a8c00b8607003a0374369871b0326153c3d941038dee3ebc08145fd9ece1bdc7d781030546222c1b785bd0bfa0694007860703461b3436886d30e5e080c3d987110aea1722010c603001e005c0108607003a02242b9857509ea395a37bc8c9119a0a6c46488cd04e223541bf86f7001e3d9c0c9836f0e261c2c4e888ff0646047466948cd9ece0dcc08148c986fe3d9c1b982af02051c2e19781030622405a113c495044d1c1e46a89750e163d9c2db8353126a1abc38388f911d60dec1b588ff1f5a1dcc3f18385050622ca385cf670b6e0c8c47f836b11d624d4383c6af11f2250c1bd820b04fa1c1c3c187af04d2032c4594707a0ee22ca2e3c4e31179059e1bc816722250bde13e838485c7040c45942bb8b8e23320d4c56f0bc9040e08188df05c606a446f836f1ecd06a638388e90206237c15d831b0462003c303801d03520bdc47882890e16067405c88d9014634742b7871a8e1723a446f89c9032e04aa17bc10306360aec47488eb120a24bc3f187732226235439e819712c106a62fe86070352068c38582f706da23ac46487730fc624bc48248c9919243ac46a48c99192444c4aa47078462237c47487071212156c7b3836f126a43bc4888942926b25d439d896c924f10ec0fd84389223237c4748f6706de475c48888eb12ea24d414491269223237c383823111d224240d2800f002e068c26c80890d9e0802484c5fd001e181c0d481a3003a0674095836d05ee1c2c2e5818f017a1cfc8c8896c8e0f237c11881a9034624240ce812b06da0bdc38389ce9213156c47488df001e06a40d1801d12120bdc296836d06de23ac4ba80b9051224441d691d7220224d2488c5fd034a003c00b81a301120efc10090ef0ca9242608188df05ca3d9a474c23112290b8e0d381a905c60d2a46fc2bb020608c419742bb84620aec48a48ad9b6633441158dd69117)) (q (ReplayFast.packedGroup 6 0x1ba42f7834b047609045ef867b050e2baa33dc9211a3914261968d66826f00540048136890b24542848bd8831746045ed412382e624bc091818b0b7a135c2f28faf0d22230c39786ab11b61b840d180b7034a15ec4668485064a10f42268087017113c66a68d350a0633620c5c9eb02e624bc0918faf126a246405f86af0cf627ac0b9892f1f5e1abc27885bd11b61aac025818b0f660dbc47e86ef0e5e238c37081a5026a15ec05b83e3119a1b6c21e81f519a634a46978d251a5a349c01c81748ddf1aac34586cd0daa0cbc68a467b89e22dac5438a25159a2dc42da86ee82d70c8c08e867a82472f7c49a8b7d13d60a3c3f28173125e16f411e886b11b60d341b7812302d6294455a8b31014604740bc87890ee2201c07d8b9300fa134c1d68575087505ae25289070aea1eca091c173125e1f9449a886b06de16f411e8b7d13d60a3c5288bc1156a2f4459884b7014643ac2d881230f121e1c87487710efa030c0c988fd027a201c0b58b930ab6297a3f2cbdf175e05cc49789290fca27ac3e8834d06de0dcc49d88fd051e0e1419d8a51126e2ad249dc7e30ee6463c5284937a31e402411947e593d62dec5b5892f02e6065c51285b5014a16f43e8823d069a2a1c5b887e521b924d60cb892e915f174422388ae9263032c42c41af816200920d6c1ad035e17d2119c0a70cde08ca087c6e7021e13d2343c6990d0e02da497c19d12530bcc0b944f189e2298c1418a86924b17441b0885882ff0d640bf4921814a2eba3b2c55d06923d422fac7510be9165e2cb876492370aa452449199232029c05289fa92332a740518a3a922f1ce40844915898e2eaa0b9c17317c124461b5855c8fbb02943ee490b810212c407a48fd86462cc20dcc1b91e8505ce0b986af11f905ce470845f02e62bac4f5828306f6065c55a8a5117821ec61059113019641120b9c17311c2117c47e87b115d52406003878e8f6327ac141837b21de24042db889517822cc4065836b0aba082413487b10f6a1dcc3ac91d112122f442ba8b92921302048d34907898a12dc5c54393872643320b9c45f120e2382008c01102e5001e00880068beb00442fa475180221d42483c901175e27ac575918f0f121dc4052828323b22f02480c19714a123f6470873b17bd23864708b7c91f70d9415586c691f3082c13f823291df0aac1c648eda03a3e22470c19908bd22ee154914c86bf09fc105835e916b029425d856912e1202e0408f4e900f02048b147dd9e7e438a22fcbdb17c21cf422f8b7c8faf04f41be83068a7b0a0c1bd820b220a43b222fcbdb17c214f4357845e8a7b2f840ca853d08bd17661d6857d23f114f64f585d914a22bac1b085a90a7a2f0459885d1096a032c84b892510b21e0c8c08f69175e3e041d6869509aa127c22291ea8bb30d8c2ebc55d0bae0aac28e45d78d560c1410b8193124644ea2aed14711dd14f65e086071569142626384bf175913c6144919a88bf1ce45ef43958b962292172c67505c90e4e00684f4872313a42e1872f0e060e3e84c87d881f318c41dd40118fae0e441b4838f0a7a03e42d5839312de201c355893700221f644a2855d09e10e4e3eb83910a7a03e42d58873116624dc1c984bd11c225121c9c8bb01f100461b48010871f03e440585d90bee1f5c29e85ab071e0e4c1c883690022254c1ca85ef0cca1a6434b88ed08be24da1cac53d01f216ac37683890a1224021c8c0f9101617642eb853d0b5605c41ca8391072625dc4a2871d0fba1d5c24d480b916a251407c85d10a7a16ac40548e18ba2202a45ac94501f212d445a48bd8c9a1b6a44cc68b0bdd1f5e48b80f9113214f42d58171072a0e441c9873d12ee25142e888bd0bb21aac24d881b0fae23843ec868b1176238e2e181a30e5d238635580f90bb20e442ae88db0b86068c60486cb0e5d22f607c89450ba214f42d5880b01f222644a2873d12ee14f41ca84a9126e464415d836f0dda1aac48088bd0346254a22fc8e108bd236e7c283e100e6064a417c5c30e5e1e3634b86850da91426284882f0f1a2f0a284c53d071e0e54091850891af025401248d1830a44e2059c531032502b605680b300490ece2e2814d0a620b8c1d948bb8ace254a2aec95b0aba254a1ebc3d71f7114ae2e284e90a5514f646b88bb0a7914ae2b8852a917722ec0ca891691771cf407cc0f912c513c62e884a9101504962788149024a392244cc9170e7e25ba405c39107260bb424d4807a32225ba29ec2f312ed1406021901e8947047453240f9833203e448b449d889602da233c20307160802206d07f094503e607c895b116a119c49489450962127207cc0f90ab615bc44c40f981f21404877893681f322d44b784670a7a065c07c894508ce24a4483849d0e32256a07cc37905f6119c29e828f06fe0e4419089451252235c040840d06a6256c1c287e70ee203ec07c809f0146030c06588ed032623ec0a6820f05363e4c7ae832f1d6d10360408565028610340b68781101512762e9849c8a7b131425b8920893b0e541c883930aca10344038f81106212744a7853c915f032c3db4501832e235c2338929116a12ec280440d871e0e44040840c9143151c2d0489991fa242a44ac353064621047d647e9906e1fa2233c46709b2225448484a5115e134c4988501032e234244ac46709a6129448488db1142) (q (ReplayFast.packedGroup 6 0x238639188e0952b258454a4935869e24d214fc373053d245e35a8916847702d411d48a3841e228a247c613091d1d3e309874e88e716742394a6d8c7a3d4a533c5631ea9251e1ae894694c716ac2ed417587ca05d252fc73f176d2976355836f07121cc434587d894071cf45dd40b1940609ac0584a258e7a2f32501c0b1132f12a425f89e290a3159c52640198b4e0062058c85112c61cf457a885106f61cf44b18bcd1776174422380b1157e082c13e87b701960bb242ac5db10aa23f24c8c54f032521465ba8b6f12c602c45698b87151a21444e548fd814e09fc8ec47ed84261f6200cc0a900311c161b787050e611f2608f8b048e5b169c3b78771101e213c232858b0bb516be2d78ad1051a29722d7c28704fe2a2a279c03d0b910cce14789910512299a162ca03126a29b214ec1ff09e6081205ac2c50d5e0a7485280b4853b1c6405882c5032a0a741b28a9907190b1605882c505562a1c34781bd04a2193c8e4871906ca0e340ca8a63132e085452f40b5816a19ea153d0f50b5d02d619980b1054e1f2414e820f06ca1fb405a872d06ca083c38382c3034d1cb61b2829d041e02d43f6872d11fa076c1618a25016d0cce0588365054e083c14e86c70f920654199834a95333f3c199c32d053a083c1b286e921ea446c19981a6950f1aac3ec44c3896a130c5c746eb9b06039c63a44c7896a131c5e442a78dd602c41538a87058a085634a8214858b02c41b291bf12de0a9c36382c4952706f43ec4a8781621bac1b291bf14bf0a9c1b2896f0d8e1c548b290f5058a1a248c2901b0fb217243278467837a119a1d8c087076210f2524c56b15ad24ee2e88fb68dd702c437582db02360d941538195071a400c49d806703de1a7c126493b8dd60b6c058819520060d9415386c712761c5453186ab12a7193c05b47bf9bc6054c70e46ef97321ce45cd46eb8dde02c41b286c712a61efc37780b10baa1bac519c6ab0c9e1f62375c3650d662924109838d0dd644bc52f49538dde02c41b286c70dde02c41b28a33071a2a1c524812512a52a1e05885d506ca28cc8df86ef14be298e3558a1b0fb1297e1b284df1362446c1624a4986ca0e3435981ef144928ce0ca80b0944f159c5d446eb86ca137c4d8838d0d662fec19686eb23092896109916a943745944a14997807a265a507c0a51a69215e42b82b693f72bd439c8af293a72f5c39c8bd48c8f0b3490d41d5841e075447481af0586191a41fc29d041e0d9441f48fd8e5a075447e49d18ba2273e2d5801890eb13a443a45298c463f9a036c4e90a5201b40444529808600fc294406d80d201b47dc49c983b215624a4d05b040a25240fe49c38d3e121a4dbcf830401254e0f7895304a1265e0f7900492ef10042664943837a080241fc83f1286093a4b7c01b001a046c0594937887224dc2204955a2e2488c4aa84fd1b1a037c69849559a4a037c6c349378086482248dc07100ce0812410c97307bd1fee03387fa8eb7374c75d81551c251bbe15380b08667094c317824c8163256c058871905da1a4c460919507221bb44aa89cb13ce26fc4c689c313710bb64e581498e7a27d2058c5d512b602c40a48975033905264ad86ab0d5e1c648b287d9065e03ae327891a816317540ce814912b61abc56980eb16ea032c37780b10ba22dbc2d382ed208102c62ea855b0162464a0a4c0eb12b6255439e8bbb0d5e12fc57a8bcd0ba2111c065837b05061c6434190410f6e2084199875b070903ae4ad896f12b61abc38c897716162b4c5ba80eb0196052449ac35b06b228b20a4c5d116de216451540eb81d613a42e290e10b421a740a440eb8baa1c64197892112b61abc4bb86ef0d5205348c98ef7126e136c369893508663b0469880eb190925de39e8b5f17762cec57a8379063a0d3c14183850fc23e045e685d1068525d634a919e87470acc08e83a292e3102c1ff8c8892df465441148878b56221a4b6c9cb0e7e27c24b0c9610e7e1cf45f4495b92b625844b1c5d50ded256e2ea873f0e7a256c0ce496197061ce45c3495b85e62fa24abc59b2231255646086ab0711254e01e900492a31c24483494d8c6a09424a4c6290ca925165b780a51455250e0239002922b24544f348fd91fa02bc012493fa18a261c08e89b68877110421d8627078524ee35990b70426094a49bc921065e3bf249ac54717f50b1638a8935058a46143ec49358bf217dc1628fd092670be40c9469d8cbe1a72490c921126505260a48192926722e45a0492f851e0a0c579492191720c8c57e468386422d7a0a6cb0b170e1bc45bb41258d061a3c3ec40b18b8a04948b39129016205340d7491593ea1bc44dc452ba11e408429548eb8ace279a34dc8eb016d1a2634d8689016d23f647e802487af41c433e89331dfd02c605580b0829b13a41eb920282930dc40a4814d21fe16ba483c3b5243923f634f809c816302c429848ed841e0a6c4764319857e0c62476c371226d06be05581ae853f1a4c14f48c38ace2efa42dc2bf17c51f9647485fc8ddf12d425f8b688cf727d439c89f08b5f1a7c1a5423b847609060b9812306d20aac1c688c10d26429449486af03a21aac7cd81930daa18cc2d7423b824605cc1b4823b041e23b43e4423b824608ec153812310b605ca11dc5d502e608f42e1818b0af227ac091892914a242941b4871b0dc2) (ReplayFast.packedGroup 6 0x7e1b188dd064e1b5415582ef092e007a2fac5d50042117c2b185cf003217d2385c5db0e0b14fc42545f5947e09ac48e8b1a8b1f0c7c2c78fac8a0b187c38542bf9f9e0afc282458b8e2e1b54292870489f70dbc7f883270cc21b541c487050c5e456a25fc5d1173912f61e68a11024228e21e6c11d023e2c5a1e5c3cb079a17d2254c4bf0f050cce4de80a314f5007e551907713c100662ea801906fe007c19982f315290906191834f0709007e120801e866724ac00c42f786a20dec17b401f803200840b985630b9e1abc39e837f0b4e2bd451284a90bb6212c7c083430291006600f82f30b1600644b0401f904600660ca8019097a00843b2858b066602fc45985d5230215e442a893d003d12fe4188f56803300843b2858b066602fc45985d509f615e400c898d097e27fc00fc4df1a8d00662ea857909f624942e78019097e21541ae87d68033173c2d389e5133e262c05480190f061e1c5f8801e924b169c4f58925179d0cce45983690b4e08ec2e78563127612f42ed884b10620ccc52690e702863ed450e433386d246fc199493b94b208ec2b185cf11660da42d389f1097e249448e91bf16511db63c1801f0f0d1d960ca858b0b4e00843b284bd0e721db40b985cf0ac6176c426877315fa43e452d476d8e7212f42d385d508be173c2b185db109a1dcc1b285a714b63eb48df8b3a8ecb162c010876502e6173c2b185a715fa296487c8773109a176c25f867a8ecb162c25985d50042117c2b185cf0b4e176c426802106ca162c2d387650ed91f5e2d385db109a1dcc3eb91cf21f2248e7e38ab08faf169c2ed884d0ee6247487c8a748edb1dcc52c8fad1671163e08e876c8b17162c120c24112c5162e12080210d5e169c8ba8ad3144a174425485db10963e041a182ec8a3b1c6c35586af0dc21ba446087d7069509062c58241032a1aac35780210a3a0d8c2ae858f0faf085c89987d68b1f1abc0ca91c90a3b158c2d385cf132e176c426877310963e044bf851d068625ea28ec51d1371162e2c5858e91df065415588ef200a0c4416d81928b1f248c12085630b4e173c4cb85db109a203c3b9884b1f020654357897f1276030c0c9831113a22cfc2c78343140216cc50549d186ca23ba120c19500421754120817313d602fc1b488b3097e24648c085791a8e1b2c2f783811f3526ae2b1891c92ff291448e8b2292f72b0c7d68a08803f20b40b8801e927b029c4d2433782862322199c84d00de1dcc4258fad066e2caa142c285050627ca140c33305011cd635586d50d161cd2475c36b1fe1230e1468a8c8faf44ec0c9451da12e263219bc17109c6473c0bd811f066d1416476870711451156156851c866f141419b84548e5b048453340218fae1cb401086af115f297c5b747d7816a22bc3968b1109662eec57588b3147e2ea45d08f3b13a11d267e38ba88e5b1cb445784b28e5b22bc2ea872d0dee2a521c8c5c321360e42396c8af0baa008426f80b512f6065405f88b30e2a069c42887d710aa029c475866521261cb42b388c317aa24f4526472d8baa351c396854f0a9615fc0c98749087923ae2f7863300aa0a840ee47d78b4e26345aa88eb01521f5c4f3497b95fa19ec05381950d4a175426f80bf1a9619bc33a8be8915f1abc01048558b4e25fc4d0458f9c2e163a428c62d0c6217ba3e3c363065a3dca35dcaab0cd62a9a2c7cfad21f229e22c0c8150f6902c6159858f0b0100860108add016200842d386bb001e22cc2e587c7016a29b44bd885114121f5c5734851897a12fc4d547c78d7602c400785cb11660da438c80210d6a1aac5438a5d113202d405f8135034a18cc312897b22ca25bc372834b2266064c2ab854f159a34fc66d8cff1a1e353c69b863d07d2123a35dc0b1004202d40ca8af515c2282435d8a688b170da41c04021816200840ca8ae4804302c405a802113be2a845d08607032a28fa010c0b1016a1c643e388af1166003c2e58ad110a200845368854804309fc053820b05fe43e41ae89470f1219943d485ef045a1bb487c8773109a1e1c3e2878910261dc405384bf14da202c2ed87d70b162d4423083a30041214600785cb11661c645438a5d11321bb456a885110ab21545224ad5a1f2181c3c388c30f8a24945a483a3163d2b4600785cb116602d44bfcad115622804492c4bf014a1f5e08f89cf02f6162c2c487890f0e204c41687d6915f02c43e380b5124a09fc105871912fe065425f8a1d06fa22bc522497f84fe082c30389470cea2f32492cabf1552032c0ca892514011f1e38c80b5167e003c45985cb11d62d543e3898d096602a417f90f913ca1e243c38019023e204c416858b0b121f5e2328ad50a0d1f1e45988eb001e172c52e89e30ba212a42ed884b109a3e043e38773127643e4061897f12fa1f5c0c94b55816a268259fc9a1032a26344fa86bb13c5215625f85d110a92b563328ad496632eec588c739176d2c3e87c80a90e852bf655f8739157904ee0b8813b20ed2bae2e5800e95cb168c00791c695ab1bb42f74ad18ace2ac2566c56715cd2b263358af493ef2b24227498b931643e44cf497b92f6029405389f692f742ec4bd4ac98cc60d2a536c56715ce293455882ff17a928965128b7484670a3411944738b3e11ca2d7c06314d90cce19985ae95330aa410a493b895224ea1d1c3590745)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf1c4af881d0eae1d54427917d0b061262133c34f04cd1f362c286d48d0b1a5c34287d888bf117c59c458f8cba0d8c183c5ab0ac6163a170c2e1060d1f263e487cb823a0484511458f8286163a385c5cf0e150b863e587cd0eae20dc1704887961605345bc8f4116ed208e5b2873d1735206635887d88277174409d44a18ba6128240ac6af15290afe1b882be8f8f16c48dc45858d1a16120c5d181031514ae2ad88ee86072e4418142a586d20a9214fd213053d02be0078ac0813b02bc04e45058b8a14aa23ec0370a0907760ee8054856b11f48cb8229056911f673d847d1db51ed674b8f11011e387a3a5cf131bfa140c79c470d8c561c323a1c80f00de259239cc039033e240432c47059e623c2c22e8d488dd73eac4d246d7a3123e1a361cef5044a3ae233bc44f22f5198628590d886670294199465d96b61ce45af464d86ba1d0c90544538d86114a135c26b14c512168fe84850e9619dc36b464987e23c8231bd1990dd647fa2ebd0b905e906fe0df91b08b0f0b1c00786af0b0d16960e086368b0f0b1c00787c70baa2a542c383748acf194405b407580ea080229fc27f10a50d8e52c873914b5075e13f902a80f301e44e44149a4260c9a00cc5a515a5003e00781d702920d8c00c8adc86c721cc4fd426b9eea41e20ebc00f02922b0c1b1851d032a09ac2eb89ad032a02d40eb856715c6282c5358ae90ba214fa2b3ca0915c2159c5734149801e0524569453f86ba14fa2b3c3610ba214fe25a888688bf1ce459d436d814a028c537400f801e26e42b3800f029214fc11d826b214a208c50a836d16761754324436d8b5642942b185cf0d560aac34a8b230196117c24c8445109621347c0836d0ee6257c0a1864d15fe2c542c286d48c9b43cc58983671655176659283c71629159e00789b90ace003c2ec4649922e2ce22eccb23142a181c53b45678292003c29fc195161514be0ff88d9227d12a6326915c825f167c097449f8952473a097c5c10bb214ba007c12f2392003a22fc13b1032126209dc4b50196127a007c1950276003a0ebc6ab0fb21a341b18649071a1b4c29f413b90e6115422f86b30cbe08dc4fe867b032a0d8c359866106960ac422f91c315fa274c263820b0ace075c30380a306ba2d344e7837d0b1a04ea0ebcafd0cba29141be81d688ab0d8c22a46498b8227f42748709076a454c16e852e8b0b135445e453f93fa1c543ec844d12321c2455b80b888bf1acc33088f086db12d4065853e825f05244ad851d0baa06741b6812f0a66158c51282ed01961aac2ae845f12ea007a22fc4b5226619240c99129027a2de4382412f8baa067428e845f04761c6409782ed144a2d041be8a8d03af09fc10585d1019612d481587b70f6a161440a8498825f00841b6855b232604bc0eb847313f91c1638284988cbb287c39c865c8ac32df42b08b648bb709fc49d45a58e7a2bd22c0c73b14b10276108809c829305241bf85d50e7a1bdc57a4149829216044dc82f3164628542e880cb06a6181c42c8a77214a2c6a2c0c1490e7a2cea0a4c14905e624aa0a4c14905060dec495836d0bb608ec05a85cf0e7a2f3425a80cb003e158c2ae911704122f5c13485a50b01176e141837b0e7a2afc5e6820b096a174406587b7205614f42c287b50d06205438c81292302176a49dc20b128d16062c085da912b16dc44a49258e2e11a448cc3251f660ed424e48b1916223be4778971096523be1fc8405080e323246ecc9f235e0fcc64948b1a41e327242dc04d077d21568a7920890a3197c28847c38f862f6a41fc1071fdd005e8c180171b56056c61d470382a21c4a2c5c0090261062e8bc818a8a3b162c1b78a5d0a391bf62e1872f0e061bf42fe482f86ba2c3a415c1a5064905f61bc8351070a05f43f1422f845e20bc34b86fd034d05f60b8817c8f8715945ca458786de21aa0bec11d056605f2250c4af094108be35888e2843f1c0c483417d8f861dcc0be817905a60b5c2c3822b043e08ba3f9c55f22111f5e1918f5b04811d96223872c8e6f1aac471868b0da9162e355858a8e6b06f4103439189d20e42396c5d320b11a8e1b787d08d331a3c36d45f58ba62162284c60b0e2e1aac4a986da861346b428f86da853f083c1558365072a1a4c14f88c1054a20fc88d83090a11172e2da866f015243e472c88b089f704f43f38f61032512fe1b986990c4a1cda259cf0b1e56100464f4497841e216a242d1fd0e9625e21e6c5d302e5007e00f8375864e258a1a4c5cb06ea1cd200fc019003e0c9e0ca826b801e208a00fca0316dd003e00c8a3f079a158c0108019003e0c9c1a4800f0b460da45a39143046e1c6c0a186e104d617bc58d91bf0d450f360108019003e0c9c45985d5047627ac2428ba3123212fc4e74349916613ec5d78a271636173c259891c864f008400c86af064e236c00f88b30d560da42ea8579144e147427d86d5069222644c18a11146e28e437684b50e590d2645986af0d561ad41b4872309f61c5c36a8135079a149442888991bda37f46f286250c6637ec4778dbb07d202fc4158cdb0fe608ac43785e8864f28ec11d89eb173a2b643038a9c85df12d448e426b8b1e2d1a00fc5f506c61754010845f0ac6173c8e38019147e2cc42ae86af0d560d245d0826b0bb6212c4268773003e2d1c0a1853f0186064c89d91bf042d) (ReplayFast.packedGroup 6 0x3ff468841cd9c423a642d78f02837739f46808e4d01de24520d3c1a7037607341cd8db119e638d4077893e839b39c431c8e3a83771e6c0d987971f3a1fdc4308f4b0c7618e41b7887d1a19069e02a90130f3606cc3c787eb049e07342668ead0a06370a0c0c1bb010e091a018c29b008e1abc01885290ca9018635e8f0c8063011c357829b060e018445181d30062092487b8a8e80630a6c0238251078206f4357830700c20dc41b2820f1eba228c34e819d01b21c1c3b4902300f604d40858031244101860d388a3008e0a6c357830706e20d341078f5d043206ec12881d3027e188c10088d9063600fc03e862d0c1a18ac32d802705f2096417d81910e3205cc15f80b5063a0d9c12d818103661e3c3f5836f039638dc0308e1a86df342c7408e9901de114a0c0ce451cba398c71c86c50301096e266826d0fde1fac1b78ffd19e6096c720436f86c638ec81c8e0486cf157c30d43639bde3ca46b98e6a863b0e744ee81b30f1e1e5c3f587f7063a0f941fd83ab08b2350218ec31d1e06386c81c8e92863b0fbc3f88e98857f01540d9878f0fd60afc1b187f1063a3a521b1ce251e3640e474f431d8fe20fa475442bf849e133427b855f0af620946f9424f9c3a3a542d78efe848f0c7412841a78d5e137203dc07b034d02d61238981016a260a123c247145e12c451b4247897612b4518406f8d1e2e92023c2bf0d5e074c02382470536228c88f820106d60d941a6809f0186093c38c86b102e61c5c2b3806f064f160452d406f864e01bc3c18f8106c62f342508b9a86c72ee44f985f517950c9e39d8bb713e217d45e4424f94560e6480180450092447c04f80c30ca20be426e824f0e3205cc87187831f022d94532811d16061284584424f961a128c5b340b58976129c4c2406f984a01ba023c8a301220a6c1078327016a093c02380ba816b1a3c05a43278536228c0e9820f012225cc88d90032152121c0dd831d827e188c1004307841e1d847b242ef8c4604fa176c35310824742170c2a90d2a406a160c6af05b509f613d8aad044a08a467b422d845a230c5c1426b801e2a245c08b6d0fbe2b3a133c8b10a56099c25983fd1e21099e20491ee849b093400788e6849b003c4e3899d04fa26a20d7c3710d3e06bc1264265801e2bba11dcb3b0e762ce2116c28f05122af210fc00f0ee904ae007812a8393003c59a41ad955e19b43358a9a8293003c4f64109801e04244d4413b801e042205ac20f058217f2037c9bb163a463c50b402189d227f410f844b0fb100661bd918c801f0064495800f00330bcc0a4802112c1003e0a48021003217544b68a95035a01bc1b78fc7001e21ac35888af071202943988665045a427409d81c9016a462a116c02116e907260108a8c835b2ce439f8b0a8043161c01081490032117a0bfc51b0aed052600c86af001d04ee2d3908b0c121262098c31d04cd041690283de819344c489c401f9e7e05fa00cc019003e256a037ca590e7e28aa00fc01f004321cc1ba401f832a006433d84c7003e041400c867b00de131c00f865d05661ac40ca83630baa41e405187890f0e1dcc3b887c5109a03240b987d900420c7c1d186ed0262245c1468bcd100e174437789cf15be274a098c5ab0cf62fa45e48c030932274c2ad84e9120d032600c867b098e007c0ca858e803f065400c83630e32007c0b9406f832a00641b1867b13f601bc32e80c9020b2bf42c7823a81930df4159835902e241e4051820b04fe1e0c3c48aed0f5e1ea42c9871f0e42075c132822d0186031406481a10392064c0d6813d020901be0ca801906c619ec38c81730ac6173c263891c803f173c4d54019803205243578019032a04ec00f823b0b9e01bc00f823b0b9e006409d8195026209ac52282e1143909ae11d85cf064e158c54c84c3123904c600c88fb003f04ec3578019032a007c0988a0915c229a456384b50ba241e4135878714921f141938307159a0e8c47981728263007c09d8019032a04c45008a45143a0d5c13f820b096a174406582b306fa1edc2ca85968263007c00c82ad02761aac0988aa9150212d42e88327060e24740b9856b0fb2161454b413186b205c4163827f0416181c83c80a3169a1e0c08e8aed17de1e2c5fe401f80320ab409d86ab0d5e065438c86d5065605cc32785cf003e28245708a69096a158c135401f82e60b1c2ea82ed1402291413f83270ac612d42c2801f0afa0b6c08d819102621d6a176c1730b9e0bb42e785db0cca158c36d84a504d501be504806f15c10bb6554920d05dd04ee00c8195131a04ec4d0823b06ca0c1c1c089be82771abc4d68019032a263490886ab041604ec8b289bf05660df41568327063e0c1c464911502e604f40d587d90326193c2c287fb040104ee00c8195131a1aac38c86d50e2e21a44f583270b9e11a448e84a5055a193c36d406f896a26aa00fc0cb04fe360c6c084d50af900664b182c705da1abc00c8a25096a032c39e881d0e3a16a41ad801f11c208ec38c8a8d1682082c13f82b306fa165a00fc2ed019612d400f85330ac61c2c2b084990286212c4268b411f0201bc38b813b110e11a42228366903b0bb43578019144a2e1c39ec0cb096a1cf4191837b050614f41208abf11a6158c11d45978b2e36fa170c0cb06fa12d42b1814305c1160e14188a68ac305cc17688230ac2)) (q (ReplayFast.packedGroup 6 0x3625f800d032a16a410f8453049e1abc18e85cf01760824105839d06ca0326064834a817714a42e7837d01960c7c1598359023a05c488a81ab017605e43c187890f5e3e043ea877103ae1634485839d0686060454c85aa8177027c05280a30b560e7434a82ab04a1003625f851d097e003405d81490e3e22942d188c10dda0a7c4549213043a128424c80af014a22d408f817b037617543c48787095a032c3b8882d01ea40fc03e848f0d561f648b2865308cd08767b683a2817712fc006839506d20aac1c6831b114a168c45488c10dda484c14f869302920dfc2b1856b0aee14842c08603014a04741ac86fb0f121e1c158877110261f145f182d9042206ac12880bb057e009c8ec9121056e164c41e8794801b0924084800d032a15da084c19514010036124821b097e484c084800c843706541b74109832a029a006c31f0566092425f814924260da40ca8375017e0b5c104820b069604240888307095a111c006821b20961ccc33f86e50036395a10dc3570b46170c2328135001e204410d8cd0801b1994110821d0bde33d4372800d20cd0b5e0ca8357063e0acc2ca86650bde412c37685c3026a003c5f582d717da1f04576851a8b2b06541ab859511f2146a2cad213032a0dd43d58759060e23f428dc6af048d092625f921302ee02fc0a483690492158c2b583a50666180c2da811d06b21e243c3877110261f1415f912111fa199408485810bde0e3437e86ed063604d416c822519a109260bb84bf0292484c12484a30732180c3e185b50f121e1c40987c507461bb42f7866522420e6a124c4bf0292092490984a121f21e243b89213094206ec47e838b8d5e02ba124c35d097e484c0bb80a7017e0da41bf82b3063e04740bc87870f8a0b5c37688990bde1ccc2e1813519a60e2c668827f0b263dec431851b0d5e092228dd09320de337466c84bb0bcd0c663b48319004912fe09d89f0868b0964084832b097e0d141c644bf83220cac8784461888e12b42304363897e192428d867d192909f613e8b60814f029c2ca80a906c5029e05380a306e9192e15487b889a3116443e864b09a11d6e3ad816102ae303a3adcccb02b6303200ec75b003a36ac0ae8dca8f973474668815719cd1f263e487cb1419213608e812114991d1e59c811d0e8d0c3e1008207061e437a267c3df099d212e3548135127e24546ef48459dbe3b9c1f58c809083272c19089be906f0c84191856a904b06444d84823855604ea40ec0af0506117a403c4b5050609223efc11f09311f0e0528fa88d2f1a5c45f4669865219a23dbcbe103522f5a3c5c73b17751dd670c8c8102b63bc233ec64907de3292324c4bf0a3610141f68c968a3710242038648897f23748d7840b07ea3c6a1ebc51b107d0e462de84be80470e441eb867d00451d867728ef508b234ba1c8c3d707220ff41f28c96872332341f88f02871f16f42b784e907220e3a0b5c35302d5084e10782130d651d1e59c812114951d162de89388e83209c39fc86d03251cf617c8f9307b2027400480b28e631cec5cd4721a35a25320d6c1ad15651c7e0ca83668e1703ec79e81788543130485f410985420ab40cc81088ddf337c69781631aa11b1626b86da8acf159c21e401f814a16d4260801e8cf712cc19181c90cbb04ac0a446098c4e18b436d4607885e010c86645fd807e1722007c00f216917b600787c28bb7003c45b45d5801e2112264c00f0991089e00782268ba3003c2f645cf801e2bc2265c00f099516be0078be68b57003c5da45a9801e295a2d3c00f173d165e0078bb28b2b003c4ed4593801e1d122c7c00f0e81134600784d08b0f003c3a3456d801e15b22c0c00f158915de0078a188ad7003c57d4563801e2d122b0c00f167914ae0078b568a53003c5ac4521801e2d3a266c00f17a5131e0078bdc8987003c5c044b5801e2db2259c00f16fd128e0078a728943003c58c4499801e2c9a247c00f165d117e0078b0688a7003c59b43a5801e29f21cec00f15750e6e0078aa48733003c54f4389801e2ae21bac00f14790dbe0078a1286cf003c52a4363801e262218ec00f178d0c1e0078a42857f003c5a5425b801e2dca127c00f13dd09260078ada848f003c50341cd801e2b3a0ddc00f1641069e0078bc48303003c5cb413f801e2e52085c00f13a901ee2ba852c808f08ec58540318432074c451829b008e1abc01883e30302069c08581bb00f609441008433085210740e6813f0c1a18ac32d825905f61c640b982470492276431c824f1b8a38fc7438e970d82123a127c5370abe382c2668e00849327647508dc102ae3832123c24704920d8c78142499ffa1e3c3f7824f0a6e09246d7424f9e22431c73c42498a6e148471042479b8e383c0ab8eae80f70a6c018810b1146074c02386af030206f40e6807b0e0d073606c876883770a6c02385290731042e451869d0536011c35781d3006206040d3870709be042c91241a783a60a6c02386af00620604183837106ca083c7ae88a30d3a03643838769034e091c0de807b026a042c07fc0ff0339069e023829b0d5e0c1c0e980310302228c06c8769068a43c41f1837106ca083c7ae821904b20bec0fd81ef04a2196c09f862b0c1a18b438c88db07a606742ba8135034e06ec02a8f0b1e6635cc6fa41bb83761e6c0d9878f0f2e1fdc0e68363074a) (ReplayFast.packedGroup 6 0x4fa262c4c5027d0ff61fe813e87f70fec09f4407880e04fa205c565027d0fde1fb813e87eb0fd409f43f387e604fa1f8c3f1027d0fbe1f7813e87db0fb409f43eb87d604fa1f4c3e9027d0f9e1f3813e87cb0f9409f43c9879204fa204c40b027d1016204813e86e7101409f42ef86e60bba233c56f08cd14261548508868718ec1a144a989aa12a2268c3fb09a116366b187208b17106c3a042ef8d920bba037c2a900dd043e2aa810e8b13189c30345698e8a19722a9c6a30cb914962d6876c869f0d3c3eb41d586e207520bec32102f9077e6fb81df19b1148600a858a8a1b048c081817287f30fe409f412f825e1dd225fceb91d7e1ae475e44b98ad204fa251cb3910ba2a2a250c123209605ca24cc9f70b410206040813e891f16b43a1444392be04fa1b7c55321b10db61b6836e86e7424c1b986870dc61cca220c5bd119a15d432a86c90e5e238c2869098878f259c2908c2719750e2e19189b8868f047c5bb434582b625dc70e412f825e059471542d9888204fa133c267088604fa10ac4b9027d06ee59c83231705051622d9186825f32740ae8c4c80eb01d44db40f5878e04fa057cf8d015e04bc47d813a815f03d4095856b06fa0514057412f81ea04ac09d812f0ad60df41c5412f842a0d1c09584a3037604bc22991130f12204c2d984a10ee204ec7c682ad068a0b640574345819609fc48486ab0f9a04fa16cc3451c79085609d83811f1904be09d86b51f1a1c8c1b482d881eb04ac7c680f508a60da409d86b505b103d609584bf015e03d413d812f09461ec40dd412f90463e3207ac12b097e02bc1b0813b03761aac0659123094604bc2508e17014a12b442c87890a4a174c3b8813f091e03d438c87d900fa194c50d412f9f1a04ac25f80af027606ec06591230946274418d8361025e085424c89f9027d04be2e0812b097e02bc7c6813b0376032c355872306ca1a5410a813f0a4a027c12882530b121dcc65c8115037a1fb4811812f0f45149629290e28b13206c34a812b0376032c1288c05027e257c549848e897f245c35784be854b09fc8ed4177843205dc08e813f033a0d640bc878910261dc42c48597101609fc13282a50b66069a152c6b5017616bc19582a48b13484c0408389014616bc357826504fe47142c1c0cb034d155e276917e8a87047408f8a708a83157c5bb42298f9e08a467d82251a8508a611182291cd914c631d8f028a533eb408e8e548a4b3cf44854303860615fc35481350bb6003c6ff452181ce038c60a4441908a41a463e83f11db90d8e2208363027d115e3b08d2508ae34a221ec5a10132064a011c43d004604fa242c485027d146e09d814887430e8409f44fb8a8616242a044c78c561b52261c50b12ad119e27481a921f621d21d1c0a510910e5688d912c84d31a543624221876e14c20a2c6af027504fe09f8f95027e275c1ca85bb028a2e64398828f10d6429417986a3069a2a5c51a8b13014605ac08e832306720de40bc8b430f0e1e343e28a910e5d05161ca89d7027e1abc56b8197171e0dec0658283146a0d4c1108b9b112a2c4c8bb8a970d2a0dac0a291a121c505161bd837f0f061dcc3d787e304d20e141048ff10289088609f8395032e28d44eb86af15ae0a0c1bd90a50d462a5c1108b12872b275c09f8b89072a2e6c2de823d05e61a8c54b91dd146a2c4c144918f0f121dcc3d487e304820cec1bd823315ae1abc5cc4395872a2e244eb813f0d5e2b5c5c780cb050612b40cb87dd14690e5639d8b98871b157c08f895d239d0e1e0a183210fe50dd62cd85e486df25f43e18a1086db0db44c943578a4a0302196c7c31472028c54d430d8eb6336a007c00f0fbe0dba14cc85507a509ce89d875d0f4508d64a5819283bf117422d8de283b70be439f410ba07a17bc060819c81070efc44e83bc806f0c348b281e50216079c04181e7053208d401b819103b6077c16385d504e6065c7a185e50b76275c05f89b085330f8c82d83628107155c22040378216064411a81db03be0cb40f3803704e60b7201bc65b0fb218b422182670c561834163852d006e1abc18187b3071a2e6201bc375006e37ec6d28ca51cf20d5c76c4037806e31d47258d83005a1e440414037806e35bc2e885571cd100de14c8037005a310a14cc1b50f2e3e74823886105320e1c041855719290e1e2ab8d9c86eb3cac02a8ed31be6368464e861506af00dc3c88912846b0d5c1869141070e08d4139913886af0c34197410b859e0dd40f381e508820d5c08587b303320e365cd873b16c9042e35a813b02150dd60f381e508820d5c5cc86af061a45921abc1e703ca0d8a1a1d04d011d0c1e35a813a85b30e0405d42d78d5e2bd2158c5d312610aae16b89b9060e285459d872505b22cac1bf86af05622b0c141906114ee0aac1bf892105d90b5e16b814c860f065c2ed42d9808e0b5e0cc85da85630dec3578ac285572b0c0bb89b9026a05341418b3b1656047c02382a90e4a182c6eb429f96722fa43788bd4849f099413f8388826304c427d871084930e240d386ff0b2d0036006819c817702ec00686f68443028c0b5421f81360d2a0c0c25b01960732053c7c3014e0e6205dc00d097e14a4261824f043e114c05d84c7063a130c127821f0a520c8419786af0d56173c8b287d9019603ac29e839c817712fc35785830b9d))) (q (q (ReplayFast.packedGroup 6 0x211a06ac291019a105c723842f1c9a18e40218175021a392c721815d02c6380c6d980d3020e200441d856d09ee3fbc80881970cb9034e0ba806300aa0a4411c83ce819b39140ba80630522043472580d319ea0334723817f04ee200441d856d09ee13fc6d99085124e035213bc17500c60154148810d1c96143c1e78e0304731254183417f821a0a440318e4501a633d406684391c8e18f40f48e34819b0a440868e4b08463934066863b1c6a07941f080d582fe390a066c291084639340ba810d1c9603347e48db310ca060c41d856d09ee13f484281351ca2380c174815d1c85034e722806300aa0a4406984231c9a21f47bb88610471034e72280d31aca0434148817500c6391c21c892703d2390c71a80650c7a0f54402904f108619f2069c06300aa116404f81750522035406982cf1c8e108c13b42cf80be125426583d081a7018c02a829101a6134472384231c9905d60318533000a05d47ef8e4682eb018c2998005021a05d47254063852204347258435083a391c1758e4302c636cc0318537059e409c7014063821a392c14884351c9a10a4722841d1c8e18e47e48291086a393420e8e470c72217c7eb83d500c6017c701830783223592175c3071b660a4420e8e4705d60b3c148841d1c8e079471a8065086a393431c83d51006219c2148e45021a3f2472542cf821a392c2998537059d0c1e14884351c9a107472386390852391408680cd1c950bae148841d1c8e044c17d84351c9a18e40f28e3500ca22141ea42cfa1a2380a089c10d1c9614dc0894291852204342058e4a8523043472583011c8e0fcc72683ed00aa0f9c72289950b1239dc2e0846b13fa12820bfc15d1c0505d629b867c82b30dd42ac41138622380a086c17f021a106472384251c8a0564726811302ea0a441678296852305d40bf810d086631540ac8e4d084a391420c8e47005e184c31c859508a20bac401829085d705fc08684251c8a10cc62a81591c9a06c427b81750832391c02c863907aa14cc2bc429190ce0a42167c4d502750a5e30986391eee2184148c4f907c5089e0c18394839f1fc471a41758bc60432089c10d0bc60522086c1591c9a015435f810d18aa05fc0ba857300aa056472681131aca039c02982271c8e104c7228613005e0b3c62a817f02b2393471a863b13660f741f14113822638d4086815905d5044e08681591ff504360e7817f02ea15cc02a81591c9a10b421080051c8a391c03386130c720a4408983e319ea218442f803d01223ddc3f581e5004a38d40868296852301540ac82778d7e39320e7c1591c9a05fc0e784211c8e18e42168e4502ea15cc00280550d7e044c67a889b03fd073e0ac820682eb073c0ba8e470a963f7a0e7c17f02ea391c210829082eb0c3c722805502b20f140118307000a019c0ac8e4d0c7205fc0438149083e09dc430885f1eee1fac43e8cf501220094086811b113609640e78e34821b21f467a800100c605d47e98e031c9e1144086911f20860dc480a427782b2393431c861302fe0f8c25b856500c601947018e3504ee076220fc80310ce40ba183c30f02b2391402a817f1c9a14cc0a483070c720f541e78001095a12dc3a7430782fe056472686390c26200c433830707c50c3e0bf842d02b20a4410082eb84ee0c3a148cc5500aa19fc6b2417f82b239341488c5507ee391c20f829102b2393462a840500aa100c72283f71c8e0bac23584771106054c6d985e302fd0bae0ac8e4d052231542018e4510f21a4a148c42b02b239341758e4520aa26547288e4f086215fc2e685dd09ae0a42218c2eb1c8a10ac218856f1116136a175c1591c9a0fa417542918e5e0a42218c76708570564726805507de0bae1758e46883f15347014159883e391c0ac8c55086e10ac218805507ca39142c480430ade20cc00244318bc610ae0ac8c55086e107c723842b1c8a0f9402a86cf09c110ae0ac8c55086e14e46d9842b1c86055444b8e02885705640fd8c5482b3056402a8431085602040a4442b8d0e056620f8e4707e21ae42b9842b0c7a38d40f38e4302be05646d983171c0510ae20f8e4707e21944351842b1c8a00bc02c85fb1aca196c2b287fd100a3ddc3b189b301da33d430e8451092619f230ec61d0b29196e01785fb1aca0fc402c84ab0c3a16543f787f90fd63f5c3b183d5136603b467a81911136380c6de8e348c3b186430e8e4f1ca2196c2e744ab895a12ac4f844cb9fca132a35cc51b0d47107c723865307e119f60c88e028c93060c4864493a0a21a4a20fc493083e0152249c5e30c91107e4498e03083e124c33e469382a636ca343c5e300a9192624986931aca19243434693883e0be2343c05518aa19fe07381488cfb31541fe81531c8a14e46d946498d9e146a322ccad1e660fc47944607896227c2301c43d01b9086e057821a8bdf277c4d0867513e9179e1fc8ca68bab22142b245d1815219d423245cf8dc202da247c4b916ed04fe1d0813f091e20222e1ce791cd60f9c73145b39d923b3c1f38ed88b5f3b1c1f98ec28b533a0c1f38e8087c70f8c32244cb87c6132a136c3e304d916561f18fd88adb0f8c2b643d587c60f522b2c3e31fed0f3e1f183ce87a30f8c1e8440f87c6179a09fc40f027d1006200813e8807100c09f43ff87fe04fa25dc4bb027d12c6258813e895f12bc09f44a7894e) (ReplayFast.packedGroup 6 0x21e1078707058618143f24003800202c4154811b05b6000c03386cb1385000e15480ab0ca645948a4832f0409000605580db0002136400686530006197419740038292197400182a9040a081c8b2818704961ab40ea4003906e158418f845e8003136435a800d0292036c154865308521074000867b1af63af475a8eb70d5e017c39380cb04c900060428087043207940f78003035e067c07e80011d1236147678ec900ba431c01d878f000e1fac0628e3680031854207886110be3e743f58fd7218e06cc6be8ec31d02000431c8565019638da06dc4d9033902c626c82548157136412a82a90ca602ac04981bd125902ae26a80ab0ca60b6c08d82a90d96270c87b81bd012502ae154820f0062228c365849701b6121a006c0ab09b209ec35a819501621c8c44f832b001902c605584d90d5e13540a4827b04ca09fc0ba86c70e3204241a6817301620e6c158839882eb136426a81a702ea158c26c814901561154357821b0d6a02ec1ad826504fe065435586cf04f6032c0ba8577074a21640b183cc82eb135426c80ab032a1ad405d910f02921abc22a826504fe086c35586cf04f60df438f8389066e05cc0b1c36522ca065422a84d50fb225bc03781bd12e6080404382a6821309ec59940b1832a091c13f810881571abc26c827b0d9e02c412686ab0daa01bc0de9027033a064c05590f701b902c626c81490162158414186af0b0102c626c816502c61ad405d87230d9e09ec18f80b10d5e093419786ab22ca081407587d9085210cc811852d0bb6062c77e40b189b213540b286cb0d5e067435a80bb0292201c126811502c60acc18f835b0e3a09ec1b8822704a2094c0d5820905a61f047c0817504b606040e680b1208105d6141826482c7058c0a4416589b219720b1c6af1039058628891a882bb083c8e6415b859637e2089c0911505043625d84b10b4d041e0838d931b3a0fa46d24107820e363c1ff8d9e820f0f9c1f98d9481ab034c6a78d4107ce34e2069c0d31a6e0fa469f40d387e60ffc69940d1851a0a1c534402b812a00aa066cc9b07ca328a049c6ab0da901de024847b2005016602c82890506298202cca8504fe2b2a02bc92f15a60a1c5c1404d853e0a3c0a6402b88de113a014c02b0b1600ac01b8627009a00a40248481219a0efc27490aa809b0f640154029806e00a40d4825d0a3d00de01b840707f231ba01bcc7308023b12014c2f9005100ae01b802b07ea0f9c6b58c6e806f00ac63884011ad63b0a015c02b18e60fd4765402b87da101c638402993620522001c0cd18aa000c701810d02b6392a001c0cd18aa0434725816102ca36cc7218003005200da001c0cd18aa00ac72380031c8a0434725853303a2394484f87f510f6044c38d86dd0df20b1c3818195225500a60158e47005239340f38e350c7a033462a8059021a392c0018e4508020f543fe88011eee20ec84f856d1ca213dc1748136806f043472580cd18aa00ac72380291c9a079c71a863d00b2000c722802f080200dc67a804d06223e9c29983d5100a1d8c4d9404d819a31540c8815c8057043472580cd18aa000c72284010052393403b841b00aa05840b28db31c8600dc67a80ed005500de08380450b32009404982dc8057033462a810d1c96000c72284010052393420d81651c8600dc71a8057005e26cc0668c55021a392c0b28e43000639143af8f77213e095c7284003819a31540868e4b0056000c0668c5500523934213805501ce0c1a001c0291c9a10547238427019a315402a810d1c96059472180371c6a18f400180cd18aa016411c85648007033462a80590ffe20143b587631366000c0c88d65092a0342015c3f510da391a014c0d5009a00ac433802902c500ae06a802b019a31540868e4b081201341d6863f236a18443078e511c9e455c1b7847108fe144a015c0cd18aa043472584090c7e18e431d8e471c6a104401b82068053033462a810d1c9610241d6802b0052034c6d94163a08e035402680cd18aa0434725840902c638d41d680cd18aa0434725816102ca36cc72181071f6200dc269865c82c7033462a810d1c9610241d6805702c226cc6d98107107e3ec40c1812b09a62092026c04d01a9057606f8d6481ab18fc066810d18aa392c20483e1087d01360668c55021a392c026872902c236ca026c0cd18aa04347258e510c2201340b28e42809b03547238077019a31540868e4b0812104401b8e3500ae18ec8da885f10ca1fac41d8f9902c20bec6d9804d1f4e14cc2b684f703223f1484289b1032e052206ac0cd18aa0434725840900b218e40b081651b66390c8da885f10ce1fac7eb90470aca0f54299811303220c5c89d8d651c6a3004065875d136609bc01480d3a10a33d2066c0d301aa0c4414880cd01a60bec06a84171c8e10bc726863900c601540868e4b1c06143c402904f03ca073a069c291019a105c723842f1c9a18e40318055021a392c0ae8db302ae380c6dc80d282bb0354066804302ba058c3898195065d058e06a8291019a105c723842f1c9a18e40318055021a392c701850f1006219c42387d31ca1057606a8291019a105c723842f1c9a18e40318055021a392c1748e510c220574701850f1006219c35f83e282bb03541748e510522033420b8e47085e393431c817500c6043472580371c6a01941ea880310ce)) (q (ReplayFast.packedGroup 6 0x7ec3278651035a0a144138623061e0caa0d6c037004a209c01481fb0c46189432781ad186604ec06086bd186a2fa20d6c0cf006e0094413802903f618a431186250c9e1944200802f0276178c1958da91ade0adc35e8725044a1e4c43781ad0bd1033e01b8025104e00a40f381f703f618a431386230c4a193c28d80c10496033c1838e9b1b2e097c07289ad13ea27c41a3873b0f3226844e580130012088c0cd80b91a750c1e01b864f00520094413851b0c4a188c31381fb0496030416480e5039e3662164c64f00520a1635e89f0819f39946b486bd01ca27c2012c64f0a36009401481fb0c4e188c312864f0182092c0678f07039e3c12125c0c11922323c0e7c6bd1ce5033e32886230c4e00dc01283f5019e178c78940cf8ca20fd432786250c46189c3148029006e009406780c10bc6398490c86bd005a0adc3c787930fd63dec71b82850b25033e0f381fb18c63a4c1fa830f1d2d0096327851b062e1944012840107d600a43148e690c4607ec12586df0f2621bc1128625019e3c92012c02903f618a431186250c1a009462b8c9b193200ec36f87970fee073c64a84fd068a0eaa0e7c037008b178c01b864f0ca21382012c03703ce07ec327865107ce00940e78c67062e1382012c7ef0f1e0c1c01b802903f618a4311864f0ca217dc306834506ca00ec36f81b50dea0eac65382c7184213dc09b813505920114015857b0afe16fc467802486cb07ec1878c5a839f193c0e740cf868a1af406743078052079c0fd86290c4618943278651070a00e41b28307193631ac1c08cae870b30fc61c8c37188e00ec1c0c2b70f1e073e3f581ce86cb0d942818037005207ec31486230c9e194462b8c9905a2089424487a486cb140c01c81e703f618a4327860d068a0eac3f787f90fd61d4c86781cf18a50d16228864f006e194426e43178bc600da14ac7bf191100de01b862905ea07ec313823900aa00a40f381f70c46189432786510c1a0d1418b82951942327415b84fd0f2e1fdc1d581ad0a350a561a2831f08023cb417c86370d7a0a521a2c31f1e123c346448225097221b41a2431f863e3c2464483f51dfd0c7e18f840107d63c6218fcc9307ce3272030c31f1e1900de0f3803703f6188c313862905ea08e402a80290c9e19440308ca110ae0d92030c08113e2018435e831e86df3a541f58e9e86cb324c63281cf9c6e096486540378ca240d2014c62703ee07ec3288029006e0bd47698ec5206a0d7a014c1cf00510c3e2f1851a839f178c18740fd81fa3b32014c1f703f6189c32881cf005231d476383eb0b163b321a4d0ad07b10d1e85388e8862f328c2008f2e809b013448a41ad88a207dc0fd82f50c46193c32881ad0722432c474803106ca0dac19741ad8c52114426e80550742189c3118625068e030422e845109ba0e844cc8349062e02fc0d6822506bf31cc1f58eca835b16fc228899909ba1aec0d68515094203d41aac08119250d2617c8f930f0a26c21a3ced519420c7c1ec82f91f2614546d1878501ca07744cd432b986610046d3431f9e3a0fac650431798360fac69e424b849632641f38ca6861f193c28d43079cde0fac62f4295839e3a9c14a825f05f236820d8c14303610bd632882f5095e13144f142f58c9e1944175c60717910ba61938a2885a70b4c1f283f1191d0b4e78283fd19310b3e7ef802284df0bb4558420790b609bc10380131f250b0e5e6873b16e90aee55f85cb17990ac63928ab2854f31141f78c3e852f329c1f88f228523248c53b42898e762afa143c2bb0d221aac41540cd819a3c7c65183eb1e1d09de79883fd195509ae1fd84031941096e12d826b07e60fdc653426b99321024791425b99563cdc1fa8f2684af09546538c8f07fe32aa12ac2551e26102478b42558806100479b421f843e1682129c2531932329c1f38c8e84a7092c78983f51e09092e20083eb1e4509261fe84071e25091e0bf8f16847301543a6803b191103360668f0707e23242066c3fd0199089e3e48135029a377a107c32905e905163b0814508ad08261908a80840f17dc1da844e840b293c08e81e5965a047c50b41d58a8628020e8c3471455073e01b8ec71da60ff463a41cd823a02ba0dec0f5081613ea0d8c40b010205b20d7cef31dbe0fa477341ab80021b6a0c3c6ab22ca0d941568a8712de1c5487a895300de0d2c4a1803d21b61a7a0bfc3ff07ce3c9a0bac5b521f239642e84165819614f20b1c5bb14a616842a386e7023642dc27a85e309850426357851a81930ddc06440fd98ea036e1f58ec6818b0fd41f38c6e816316cc2d783e907fe3b32055c4b5095a096a053c00109b5021e127865d014e086c1ac811d02f21e243b882490b060992006c241070a0d54229400189b200340ce84d909aa0524000800d0cf612cc04388150712099417b87e30fce1e9c3b880ab06be165a055c5ab11fa0c72043c6b50e460d2405d4017869209aa006c2ad06fe0004329800d09b2052426a86b5032a02fc05380031a3d0006357800106ca0e0426c81490002059435a80bb0e46099426a8195034e032c00683650552194c36586ab02c6236c7cd871b0dce1ba41a582110cee13dc04380dd032202142908017111231ec21281531b9a37546e782970361021e1bf8d850007103c2c3883d10c9000626c80b10002000c04388ed0339) (ReplayFast.packedGroup 6 0x80c3dd8d5881a300048a78439095210ec0fa8608819f1fec11a40cd8cba003c0a480cd001e12ca066c6b501761c8c2ed84cd03921c8c090881504ca14ac00c828305660d3a007c0cd0cba003a066c19506ce1abc35a8723242602ec0a488fb010d003e0a486af055a065409a800f0bb61aa41818dd9000237e407880ef01d231246708d5f21b642f2060c21f093102ae2b081810156050c6c481911c3101861698060817b07341b340638b76400202dc05b00c63c9c1f28f3080c70fec1f48f1c80b73c5c78283ef1e190116022817f048e0fcc78240459e263cdc1f48f22805f131425d8bb680531174012c22b1541007617a801d0c4e188c312864f0ca2146c060802503c607a482d80cd00c21c94067835f1d890096328864f05ea009400e80290c461894060862900aa189c0cc8063008a07e4017805a808b0bd400e80250ca201144369035025d011632786230c4a007401282f50c52189c3288045005f1e3c3f5802f2195018e7488eab1d2a3ab439285eb170e2fa4753828f206a3a141b781f918c9016e02d8edf1e1a3b1478786bd044a0e0c16684a280b700ec86386c310523b5c1128f34808b015411c80cd10523b7c77383eb190100be12c80c11c6e00bc78e8f1f0e4a2fa435e8ecb03f20d52017c25901820c0417c83d91f2621b44a490350a2a004c0048051053609742f280bd039616fc1e388f705fa38740c68ce901a2251200ec01d029200a632789f100521cec0cc89ca8053188c31280c113e9007601286290c4e188c312864f0ca21834270801d005200bc02280630102318c6358c6118d2016c62940638102088a022c4dd08a213840f1905b00c601140e38ec3190e03946c7406380c606b40e785e301b63b320e7c5e318e906b606080e50bc6329c7f980cf8d7a2fa2031c5e3185e364c1f58d9c805f193c32884e10c461894060801d004a18a431381f903d20c04031802f0bc63aca017c6510c9e189431186270c52009400e84e1018207e40f4830100c600a4067802f1d15033e3928be90d7a079a031c5a900c63a6c0e78e9c80c70f9c03140298c9e194427081ad03f206640f480cf003a00a40f3c5e31d0d06b6327865109c206b406782f9003a079c0fe82238bc6319a0fec3eb0bc63a820f3c64f0ca21384311862709ba16ec0158d74835b033c328801d0c9e138431386230c4a079c0f481ac83cf178c74b41ad89c2078c0d68081049506b62f18ec6819f194417c801d0c9e009431386230c4a033c26e84e10b7600ac0d681c703f207a47408e8d1d360e0c35e81991705071e1fa8c6303c6092c06241ad9aea3a4a067c65105f2007432784dd08a2009431486270c46189430683e7008a07a4031ce8f1c763a94751805b8e4a17aa022c4010ab601141f384fd18ae3dc463f404580c6016a015c0990122123200ec64f0ca213840cc86230c4a13742dd80250c4e17dc2f1801d008a033c01583d90942102c6418ee107d63ba2015c4e10bc6138428a80c109ba16ec0d6802b1f2e064a0d6c9550271033e2c580ce831b13f42008c5082772d7c5a0873b16b504e65bb80d197ae1cec5ea40cf8c9e194402284e10332188c31284dd0b76189c06780d10e32102c25040d18bf21c6c28a84b9091e0c845a9406380c632441f38c9a819f13842f180c109ba16ec0408ff3192a2f345c380f50d061c64250406387ea1004783405b9e2a3c941f58ca8808b0074327865109c2066402285f706021acc3288627004a178c0fc805b00ba071c31486230c4a183412c827922b6018c86d85c907be434c01380cf0f1e1fac71b81cb11723ada067c1b3036a22b4165827c80b7360c6be83e71afd0076327865109c2178c0e38045004a18a4865827104ea07f48e690d303220072022c1c70c9e194427081990053193c3288623004a18a413d81fd008a00a4865404584f6019c2e484cf045900de0688af304fe2af2017c0290332015a014c27b004a188c3278347214e3dcc11640258c46193c32885f703f600a401b8025035a088c01780e101ca308409d85e107b200ac856402f844606b40678025006e00a40f381fb0c52188c312864f0ca20f647c9886d068a0054121804504be00ba022c623044600dc0f380451d6100be328864f0c4a188c31481fb03ce00a401b8025019e06b411183d910da0d147c98015048600bc81a8f38805f033c30686510c4a188c31481fb004a088c436834507b2193c0f38029006e06b47c9801504860a14017805b07561fe43a990351cf6433c0c681b51bfa354416381830a41016e328864f0c4a188c31481fb03ce00a401b8025019e06b411183d910da0d147c98015048613dc02d90af1c65016e06786510c4a188c31481fb004a088c436834507b2193c0f38029006e06b47c9801504860a14313805b027240d473d405b89ee1e3c02d808d206a1d2c3248d50827313dc0178f93002a17dc306818d036a0b1c81a85510e9635440158138850b40d465342438c1a100462e8c69189e32bc01d825f09fa0eac3f787f900b61d4c04690cf036a308462382c711aa154485681390b72146a111c02903f618a431186250c9e088c164813b01821af41218ba717d1090e01486bd035a033c0f381fb0c4a183436f82250f1e1e4c3f5886f068a17a433c85f104861c946354223835a00a407282c8835b033c01b80250052)))) (q (q (q (ReplayFast.packedGroup 6 0x7ec066855904ea00fc0f9805503f6044c07e8959029e06fc0ad8af706422c0213ac55901e200fc036820b03e601540fd80cd04ea044c07e8959029e06fc0ad8af906422c1213ec27901760f6213cc51f0b9a0ef4864836284eb0e8425c8f0884d312c425389de80db04b4036423f881603d478c420b847e082a078c31f01e20c7c1348c8b07ca3252134c31f07e20ff4780425d84ba37ea127c24f1df20f9c771424f878a0fa4127424b84963baa0adc64702b5092e76e83ff1dd1090e24a84c8839f18641254095817202fc04a81ce847f090c1b9823e8487090c1f683f91e05090e1218f0a84cb37b46f283e91bf5097612e83e707fe37ba12ecde707e63782127cee107e63b72126ce2702aa37b2125c6b70685091e04f910d0dd5090e1f38f1a847f082c1f983ff1dfd08e60e0801d040508d625b8bb6846303647b14225832e088e4f8873b13e9087e3158f7e842b13a40f340cd842a087c1f680cc843f3b7c1f38ee684371af402242159dd23bc41f28ee0841707f47848f0107de3c420fec1fd1e320fa479541fd87ca0fec790400d86ae0032031c063001907a67bc800c82b3056400641e7874e00320b1c1630019078e220800c83af3df400641cf9f4600320e6c4670019072647a800c838f09a400641c58a1a00320d6c3750019020e041800c83571edc00641a9871e003203dc07b0019069e3e8800c833b21dc006419b915600320ccc5150019065e3d9800c8097012c00641959e8e00320c7c29300190636877800c83173ebc0064189846200320c3d00700190616818800c8207040c00641838ade00320bbc575001905262b9800c825b16e4006412b83320032094c4d70019049e269800c8227179400641118bc20032086c5df001904262df800c81fb16f400640d98b760032066c3f91db903160628ec7080631d2062c40907fe31ba05dc1a9001902ce330901e815f37740a284bc8157387471283e91c59029e0cb800c8133178c006402f805e04a44ef4097887e1212048c03b0a2d01ce31c849500c901c60cd800c802f03f400b80c51d85005e07e80c5080231c200ac64f0d3100360068148801f1c242e7400d8212005428d800f055a005c132800d032a0d9c2db80af034e032c1c4820b014614fc3268177094a0332006c51b0d6a003405d4017849e0056006851b002e146c35a80bb001e04ac3578265002a0afc065856b06b60dfc2b18195030e0d9c2fa88e0802b146c00a801785c21a5454c800f0102146c35786b5017604ac0c385c91f3615f42f68ff2802b04ac007821b0a361ad405d86af04ca0df41bf8195030e0d9c887833711c1003e33d800d02560cbc00a800f0bda15f40408c830b9205440c58192801f067428d800f001a04ac1978015002e003411b91430d5e43fc038865300020aa445d823f236501c68b2819102a244ec32985c5038a085c10191b32272021436681890aae1684602844e802f146c000800f033a171433d800d02560cbc00a81230326030c00b80d9012210f404c809704ca04447e1834b01560dc429e8388802f04ac28d800d065e2a0c329800121b601cc038891b0406192c01140158256003428d86b501761c8c00784e9002a15c40ce85c5002e064c21e8fb90a0a01cc171401789d217142d081910766026c4688504802b146c00784e90cf604ac006832f033a17142d08081016606240c184730a96063438a801509e6029a00ac4750896044c2378953002a005a053c10d014e3202059c51b001e13a433d812b001a0cbc0ce85c50b4206ac0c7812d024e0f1c059844d014d049e0ce818f030a146c007812d024e06ac274812b001a0cbc2e285a10e0e43d438a834b0182198c34d9152831f06ac28d800f0cf604ac006832f033a1714040818f06e206b417c810921be093463686d10da6080c3dc8022835b04ac006832f0cf6146c35783c7049a1b4c63641ab833a146c00785c500da062c0c6c8970325062e2e482c10a3506060408c1a82ff020426280fa82df0204205816e814f029c26f4165855206aa0a3d1d321c504be271855f11fd04a610a802f13e103c620383ed07f2321a074c90d21a5034600e8654817b054c67540ad93c2263c05489a2810f0c845a6406580ca1752015c2d7005602b404380bd01462afa05ecb8706f605ac59d40ad832e0032043ca2d1402285c1918165148d00ae0cc800d81a21c64006819511660d9c0a480bd015e0d6408482650a360ab447d8093010e161404085ed00560e7418e80a304fe12c4385402b815e2f943c3877d02d204f40c9838901860a92006c10901a206740a4851b0cf600340c9814b028e00ac056892503261c6400086d30afa17b41888d8b1d760384695402b801a064c28d82650cf6052405383110b2e069c065890e802f246405b80ad076a436c011400d801a067428d80d10b8a1c6446d87170d56024c4a9801708d20ed401580dd21b6008c000857d0909005e0a4819d002e029c154860b0db5003606180d1033a04a428d82f304ca19ec0a4871912520dec141800d0fc21ebc7c081a70ba6075c221904107122a642cb40d1801e146a066c6652299003e06687190cba003c0a4819d05e61aa42ed867b0af2062c77e80d103f6194c0408ca881a3033432e800f033a0bcc35485db0cf615e40c58efd0246236c04981a71e4a034407a40db8046) (ReplayFast.packedGroup 6 0x5240e2855b055a1aac0cd86af018201cc06c848b030a0b7c1cf8413075e1eec36a91ab04a61b7437482f1069a03ac09e8187038305844c68a09019629120c3c7f315622ddc5a989e702ce2f5a075c1930186058407580f3028604ca0b0ca01131a28ac29e8a0882671fcc4f380a3156103ce50e8a81014626fa075c0eb028628740db8b5281d733c46658ce319de1c9423e811f14b50306015814900021aac08588db034a008a039c0010db60aa40158149055a1aac0cd86af00e60ca418583771c12412405ec10d018101ce0fa81490336000408688db2286008c3d18891078500ae00086db03361abc0c68113021200ac4b78073120a0aa40fa8fef017e0d8c1f086eb017901ce00086db055a044c357802b12de1c640d680790e2a1aac3ec81090b4616740c6819704f6066c07580730d52058449b863304720f8403e90b90326030c09991f1017e09ec12386ef01e617ba099c0bf140228740998321145504ce0a289df144214f450240738226042405f85a3032e061c49080c90266212c8998193078e04f41f0807d00e628743888a1480e724848f880730e220de41768b2a80e7212c09a80bf00e60ccc08f8cd2830f07042eb823882672484113402b80021b6c15681130212168c0c6819704f6066c14c81c5229e0f4c46d839f030e35641b1914300fa078486d82fb03ea0c64284801b0266083c162802b04d615043e4814d1bfd09ae097807306462caa039c0bf10960cb469380f31a5234b40398d0880570ab413d8a2b04b6212c0158efb0abe293212dc3231429095e8a7852307a509561bc872a84a70b7409a40bd8eb602f2076cc2301da32c2127c40f10c23ddc7ce824f199a21f46da424f8f3625a205ec30d017a3072114c2510451092e06c848a849312ec1d08a0e846b191411a83f707de328a11acc9b080a3c7a114c2b5134108562af852483f707ec5e48215098207ec4f14215974207ee255823513bd07963a381e50e761f220dbc4e3023e05ec2d88448815702ac0fd81b71c35081602185c883f70fec1f28e2883cb079416381210409075608685a0836f07ec05541af81ea066604084b10132324a0abcc43188a0fcc61f40718306099c093809720b608540ab819909d204b42d0844b036e148403886e10346455438c81ae836f060c7c98096835f0cbc101415783321c042748183025a254424e85a082a70524089414f849e053c6f783f11be9053e127824b080a37aa08bc471235903be13a814e81cb0b442ec40e181c206ba012c45b0049038607083e507f63baa070cee307de3b7205ac0fd1199028619182aa80c3168484c869d0daa0ebc0c240278f921d1c14581d480130024072806102a602848ef80490a3e0364013848b0896430c28f80d90c4e1f642504027804e039400480b51e3a0fd479640b5804e002420382968143009c04080a1025a039401383f107ea045c79640a1801203940308153004e3c7420382970a7237c405080b51da2057c0fb8eec816b3c746a180ed04f602a40f880e08153094411489a0814301240548e74804f009c0048c9901ca32841f6829702a6018405a80a1004e03640048c9901ca32841f6829701de045e0c184a101ea278a077c02701b20394245844b001201840a986270fb203940048c9919420fb42bd8296814303946508027001201840a98c9907da0a5c05080b5809202a68ef84c3214502860728ca102a630840778c790da20342013c00901ca01840a98c9919420fb414b8539188e0f0473a851f005e31740138049025a14640c18c21094232bc1e4861f05a2028407786d118f1028613489df014202d489489b48143067c08b80a901421d443cb81b682a703940048153193232841f78caa82a7054c20283f11e4d054e79883f71e39039600480e50132096a072c0091ad6026412940e182be3bb2004c009073e038412b809901c20024135827681c30be47c9800902a640d4195824901ca034436c91b7080230840708c7881cb00247c982f902a640d4124832b002621b40728c4f194e095430b8157188d095681a800902a60be47c983d90492044423790ac81cb10040728edb0db20342124c2490226095413f4249873e09242f3427f9942100447b4255821203644b941539f2600241cf825502120364088810d13be25cc1cb83f902a5095606886cf206a044a103d0350319054e2008ca080130a14103827f02a6002481a8f37080e0954798400982a60024142415384fe21b47118153040e3c5c142829302520342149cf9307b20a1413f8f0d064a09240c18648850b081c13f80831e2e0f647c98013103e3c34124875d0509054e0a98de8850b0434441427f840e323c6558627050a002606c862707b23e4c00490cd030627f42358112840f081c13f8c8e850b43241df427fa06a329c1b98ca104aa020e04183d884ab03642358348840f40d412a83d904fe020e10390c90105081e103854884ff10242028f2d01b211ac8564255880a18fc12a80991e1909d613a83ef07f6378213acdef07ca379a127c2a71881092e1fb83ef1881021e0438b7483ff1444397414f829e37d20fdc3ef1c4106fe14082af0161056e127824a818b03147648ed9080231da0acce271c3e0fa4718414f9bd60fa46f140f1863607fa066c26901e204ac11f8123019a02240348158819b06b4078806d0416)) (q (ReplayFast.packedGroup 6 0x2ec5e089e30506012c5a6808704aa1dfc0d8404b8d5e2b8400a8bbf13c60a0c00086ab014e29141bd80930e6e142400e8bcd15522254172906116462e84332800f0b49005600080a7148a000c27b84b9002a1c6404983d9178215ec00e81fd025d005600080a7148a47443b987e306a61aac3578ae106fe2d34043891f04aa0bdc5e0827b155200543ec400b8016012c6c883eb1b35012e1f883fd1b1d002e6168c2b07ca30a2000c1290002207c04c8001009601f4005809707b20264025807d0016025c088805e80170004094811100ca0ef41dd800b0bee113c16085a1021e064a032c0990002012c09581290102020c1e080a70da61b2c0328123081608a403b92010326409c8a14065809601f404c86d30d5e1c6403a8fb88097029c369804a80c302b403687c301462902025c1290002207c025809900ca01c464a8c75025604a400086b5012e32941e0863918b6185403980bf00c101ce04b83c118b6325465286390d6a062c2c68073223625cc024848324021a7c7a18631072a06546548ff302ae03940914073994a0f0462d861518ea01860308d611f3a21843214071809601940888099025604a4000840b024601c404b83c100e6163427485a10d96235412840738002012c04c8071025202fc375806080e304a4000881e8097012c000807100821722038c001025220843658250809704a4375804a80db02b43e18aa280cb0004180800120b604a403283c10c020802032c58b0002044409580650816048c02fc05f215901960008099018a416c6528c8b0c260be46528c670c761ad416a8c2e80c713bc275857a80c3307c60e83f307fe30640418c1680bf04a40008f9300261d72015c5cd0053060c036402584ce09f41b1401b87b2025a003c0d100e1000e00186c90d9a029c003812b0336000400d83e1021e43fc01285850d1618b43478377017a10e2012c19b0036043c35781d9000e04ac89580030d921aac366800101261f6489d8151004a0f4c00286950a5d006e00186c90d56001c095819b0d5e00040c982db003602dc3ec86e7004a0f4c167810d21b6180a00dc6c90d9a029c357868b0d1e0ddc182834b01920c2c189852e800f000c0cd8001000e0524366851d11b61b2410f802901261614316862f0046083c35580a7007e42e48fa801b000900a6014819b0006147436480070292236c053855b02561994357800122861c6c80782bd0dce03642d090d9046207141788023069a01f486d80dd032604f401588410022021c2e9805906421a0c5639061143901665bb849f145500ae0b6877b0ee60704099910921c62f5a014c0030d56001c0a4869506d618142ae86e704220012012d0d90785001e00081130006066c00381250d92095a003c18d0002065c001819b022604240d682c702561abc35a86cd0d92403c12b86090c5e1c6403c896f0872099c07890b907c2064c0618007004a047c0b04025817e006419680590f9500664e289df134226b44f482e5130d001e05f86eb19ba093c66c40038ca602e403980010db600ac0a482ad04f6066c35780a70006064c03080c30e361b840858007124221044658011004a0c843418019158e45dc50e402596822b4c5c3913d145500461048a8c800f02e4000800303261aac015810d02921abc0cd86db00c2450c3d1869d030a0e7c38d86e102161ba405381c5055a0594178834d01da07040038b41123e2dda003c12f16a62f5c0b38ab08007000436d82a90005001622781d48007064400086db055a1abc0ec819b021e00ac0a488db014e02e403981c50d5604342d0800500260214486814b089e085c06080c92356114400140058336043c015810d0b42000436d82ad0d5e076409e814911b6029c05c8073038a156c35586b500c6113c005808b2276026c7e282fb01261c5c18a860d01b60d2c03e842d03da00141a680af000e00446bc8d77005232da008c79b0022367c6c78cbf2346366a008c7f10c7a1e743f58f9d10be06d41f182cb1ab9001e3cd80df000e017c00887f10c7a01943ce84951f3a077c7e5870480231e6c0088d0b1d36009474a401181c60244136915f0021038e1c68a010022046439c4011999e08ac6e44007833e13ec41c87550f0205a416581b50f1e1e5c3fb80071d263a8c0148d0c800f1fac02e81cb000e00447cc826104c60464080863b04da301c3bb40df93be037c0da878f0f2e1fac3fb85ff01c601743f885311f31038e74a80e31a15037e1918b6e815f1e6c0b681450ef22a8441884fb01be06d416380af097a08ac66940df8f1e1e5c3f587f70fe217fc7464063833600ac08680010db60ab435781d90292236c05380b900e60714355845100c60a1c0c2882b07620b7c18c842d07ae0324001c55d069a03ac00183c701d9000e05c80010db60ab435a884101ce046c06f8ca3193e328400187250d05046e60d815f19b1039e07180e7183e304460c805d048503ae05380b900e6000436d802b02920714156819b0d6a03b41e380eb02be30c461a8683000503b64df898d13ce210448f40b98056052400086db033605940539205017e236c19883b1032602e4087823080e700ac0a480010db61aac03980a711b622ec05f81f50f76008c37390a280c305240c9810d023641240304073814e01ca075c0ed1ab501ce00086db03ea07ac154831b0056) (ReplayFast.packedGroup 6 0x5413484f701d2000405782a9031619cc25e805f07423c3a057c4f7000200540568269014e001441080e90dd613c2056c005060200040538005015e0c943468025950e003a002c0ad09ee009408b800501060a8c0259164804b009427b806a804b0004012406b8af60434450400589ee02b431a82010d9a0a8c15482030002167c2ce865f1ada044c2bd854b0a9e001400084f70012029c8a9882b050e094c11a814f0e4a01aa056c0a709ee00041338023021a15ec2a280b91f26426432080ad240a0c9434687d88173008c4418266815704b44a0405d89d2017204ec0010611026e2cd82ee8127049c1d8408f86a60e1a010c1830041023635780d0811704b47d240878002237a041c0010db501ee00a8bbc80cb00545e4404b80061c64049864f00960f64007857b076a071400a8001077217240d785090e6e0214134862d0bde3c72029c5190af500de134823e805f1a2c35780930aa64594366832f0d9214ba016c665005a2edc52c8abd21f21e2440983a3179100b637586a5005a00bc0408037154228fc146835d0e16047408f8749163500de352802d01060c6c04080bf00f6280402984f705220c8c08e8a8d00ca0da47b9803680a746b45588099049100b637586a50cca02fc2ad814902ee021c260802d14022ad455885b5036e138c0bd839f0f0e20b4045402d8cca1a940a48177010e1bac05f802d14a2014c52685ad09c61304375866508ca203440b88130f5a29142e9833504660cfc1a087da80a7111c522402d851a13040bb85b506ba43e417f91690b9620bc87482a10f121e1c016820d00a6204c416846308ca0e7c3108591011609b447287ee8117156c08f85070dda15a409a809909e1021e3758aa1147e2ebc5d4828d06ba009c2d886ed0c9a15a40c7833b163605ac5b740838dd6156c017808101062a8451f828d06ba186c3858ba9023a3f1c58d40838102156c03d8a010b6a14a4148811f027e1b04032407b8f86114405f84c10d6a19bc146807b110205fc3b78773101e43e4231839f074229340c183d9001d01ee04c8d4a80e3149c03d84ed176100960c6802480d7296c08f8bd680bb08c411040498b3e428c8fb804911ad014626780888083174c20684fa807f0d4c041403b898a0baa01ac63110a2173a019c3271455009e48187c680273f3431885a10a220e4a007c00f01320714019840b04ca003c009840b012e00cc0008027129605640aa814302b6137404b81ef001e04ac053832f0076041401a403b9ebe033a01ac00f0256004c13d800105023e6c358856922861a8415a821b14fd009e0958097014e044413d8001007600d4140810503a6436c358829d0652009c29680710dad00ee04b80a71042021c06a40358cd204ac0538001214a079429681e709d600d43fd809d03261da40209026806b05741ef870d231100ce2fe80968027003c045809b012e04ac091805d03da102c04b90d300d640940fa815b007600cc009808f0f6a0fa475040339c4e0fa470f40138fd6217c04b81f502b6409401d90d3002600fc000803301a60914022860f006a18e48404035812e434c0358f01039e3a82019c7a1012e434c033810700d6014404680331e023a8401a81a102821d42019c08d0f3e1dac3ce8f9d07d203d47308615006606cc10c80d704b206fa01dc09721a6019c083806b00a2170c7908f111c623abc0cf86210076210c3ce87a11eee3e7486381b504320b1c09b84f7075611447de814101aa02343a8405d8256048c04d80970116102c0fa81ed03c2056c05c80ab1faa06440a8810705f601746f283e91bd9017605e8f011cd23a8432c863b00ba447205ec3e90c720f247308e970cae3e6205cc0971e4239e4788825d1d5e19640aa878f1c621fac7ea87f105f60542055c0ab07d20932055ce1f02aa379204dc099001d022e00780990161003e007820b0af604b4011808b1296064c8a182370d3a1e8a045c20b0af604b4011800f014e208404d8085011602ac4d287c30e6e0072055c023055202e204dc12b0046029c410802f007a021e0438bb713e21f0c052818905d1021e04386eb047a088c4e540878dd625140c4878b014a0c9a01ec0870115003e105857b0046003c05e80ab1faa409401e809a817b003c105857b004604f40c9806707be434c04dc1d7064a381c22584c6801f082c2bd812b0046026c2e4803f007a08dc0078e068173000446f86db0d1e0242057c105015b0aa40e3409b92420cbc07040918d5e1b54067408b9a7a35041fd8d32810b02140e240879a920fa469a408581ea005203ac12700e9020e1b08b8480ef157c5ea407581b2054a039c0cd00290076095807700e6000c03a89df0102020c05386d1002a1b2435584b1010a324c07a801d0fb2048a042d0db0b92208426781f303ba2a82041c07300f3000c0ed407780e6000c03a807712661abc0018079014e064c160869d0ff60ef41b1850b01fd01e601186af00061fec0c9407793be000c05383e100ee153c05d8279041501de001801509620f8402581c5035e03d44a588210a121bac69e4075800204ac039cbb70f162dba038c62b0b9d01b608581e9111d019626080a523a63e8202fca5b0e1e2852002c43d0009012e0008113031a04b401282790f7a082a00ac01502562dd200ac37f0002000c3578ae1014e29141a98015177e))) (q (q (ReplayFast.packedGroup 6 0x154c0c481a9065e04d44908a15012202fc526812119a500460218075002203f401e8113214a01ec01082f9033a01cc058404380224294027807b00ea1c642a9803d014a0264197892104e21a1425f401180862644008404380ea00ec852807b014e28ac546808106ba017c0428115039a0742008d0a5014e47748f2807b0176010c02f80f3002200841bc826e808701d4040803b008602143b88115023e1f9c0e6825516a502ee07e811323ca01d40538a1d0042154c01e81930642067419783e102b5013e03a803b214a01ec015802501020d44027804300be029c011404f80561dc43f382550e32013a044c1890aa629da016c0631cb20222001c6b12222070c4624001800600040164033800200ca01fc001007d00ee000803b000501de0008076817306bc00140b7800207ea059c16f000502be0a38002808f000402340ad800204e2054c00102750136000804c80af000c0008056814b00040b140a3800206ea040c08100050276098800281231f0c001408d80020a7a044c3a30005021e2308002803f007c00140858e16000a041c001042501fe0b3800280f7000c000822c80f3000411d407380022e32038c859000501be0008f5080d7463c0014069a1d2000a031d0dd0005018600086b280bf028c001405b818e000a02ac0cb0005014e0528002809f00045ad404b80022fa2024c00112d5010e07d8002808303dc001403780fe000a017c00117a900ae0008b828053000459c402580022af2011c00114b1006e4298002802f0a3c0014015896e000a005cac915b9000e095800313950016038809680070014179818913c6000400189df13e226342e589a0800b00041114003800200140118003024e0892003c0010052001a001c003004600141bf800b002a004e06c8197002611e423581fe8027004c01480248027004c00d83d9011a005a009c001000d000e0008013004603440028003012e0d8c0ce82228007000c49940138002004c0028301005e00aa009c001000a004c012802f8a020b9c0858222804b00043de802e80270f64011803d01b20d8c04b847908d6004c08580148007008c01283db006e000a00bc00105020abc00b400381b2043c001803d8002034201bc001004a0f6c1d4802f81a2003a012c3e1004a01a40448043005700044f8800500162684145802306fe034438c80b1108207d40ad40258002008c1f080d901a21554001c00306c5002e00090a50015008e0008005004600542a990a505e6279c4f889a105160e2c4c689b905da05f419c89bf0df61e34376810a8047005400cc00102ee060c46d80d1001e0edc02980b302150056000800b8446001609589ca800721fc04b4001800604ac00a800b010600040c5802e8003002c00a80830056009400c8a870af6003c330801500560064543800f010a0014000801d010212ec8e58c92803300140058015010600ac05380010c5a1a343478023104200743e184bb0079001600580150106029c00280010d5e012c01b868d0d1e450c05d8018806f1abc02591650016005404180870056009405b87d90122018c007820121b2013c2f9401580560094086855b00160004327803701760214091804900aa016c02f80150ba61abc025916503261aac2e787a30d9204f4222859f001213ec020883510721d5c3c0849b0962210403081f101523d145b140619dde3a3c75b872504be26ba02fc049000200dc05d864f004a043402581930d5609ca02dc03703c6009202ac001006e02ec357804b019d012602490db05820222024c0250c9e00540618001006e02ec0918085021a156c02586ab0f461114020802b004a06bc0a189be806f193c0128a870af500ae81a802580f2002c0008113025a063404e80050d6a033403d400d87b23252005c2ad0016048c00690350da2002c00782050d9a002c1568123001a1b440078053000208d4042801505460aa4004810b0e4a012c0cc8841134227044d789cd02860bdc3f481bc801b0054000818d07b200da005c015014e0a8c1548001001a02fc9028105217a479405d818d004a152c15182ad000a0004011800b03ee0b6442080cb15cd009605382a9001a02fc902818d000202ec024806a801b000405d800d014e152c00a82a3055a0aa40028001032e0634134801901020cb41808c1a801b005405382a3055a0aa4002805b004a00ac134805500be0eec07c80190bf2003202fc0010175015600280010102306c05d832c804b1b4400a805b000a00040c6818313ce12c40128d491a7a0fdc1028c1a804b0054258802500b60aa40028001030618d402a86cd050e08140d28009046a08ac158405b814e000402d86cd0649016e154800500020334134818300b607e401e832d13cd016e15480050002279c1968180800b016c002805f09ee00042bd818d00e50016103805f000a029c27b8001002a3e4c180886d05f209a44868973134e07dc4d889df07420a5202fc00509ee147c02d857b0319016e5198004804b00042258681049500160028205014e13dc00280e90002009418080ee804b029c00280ad1042005413484f700020484012805b032e15ec1808001007a29741b6405b815a047c05380251402017c0028821002a09a427b80010d4e0c0402d803d003a19d40304025814e0014056882100de0c04012405f815a047c05380051042) (ReplayFast.packedGroup 5 0x24d402a800b005900160018001010614cc00280a90e36450c37488c70696011c1a680010586029c019801d00a602dc016866b0d7a02745c34005806200062a980010026001459180890052172c58d4013802e062400c81c9002500160008017034e0d340c4807b014e0474002803b01020214375801900250016000811d002e069c1a6818900f6154c001853311b6029c07e8177022607242528f3b008605ac0bc808506460ce43c4878700fa1dc43e280412032030c3768193021602ac837809b0c5a025a000c017031201ec2a980030a66236c05380fd1456285412d88a703822874358822f0daa238c0d186eb017e424c3168001000a035200bc18900f6154c001853311b6029c09a80171456293450a825b0242229c0e08a1d0d621b5405a80210f1a01b400781850126049c04a40218006138c0538023148a00542e98a010dd602fc51f8bed17d6111c2d6866f10e1005e0d3834d031201ec2a987230006004400b80650b1e0094051802900ee00bc2e9888d05da186c5e185c7025e00347bb833d07fa00dc10a86f30b29005e0c481a7069a00440b8807b0aa6000c00b8aa914ee2ac41918bc3114e16c401382ed0f062a04376833d0eca1c5c08586971541005e0d3834d0aa6008400a80168043017c0018b23177e05ac2d880270676193437686650215005e02f81a7069a154c001853311b6029c2e985cb001a2cac5d4884d013a05ac0428b5306f601f404087170f1a2b9c09386b100da159a006c5b1001a127a008c07b014e000c5ba802b16ee2a342e9801500b216c4006c94f003500260bb81c8800f000c29980f501020032001c12b0022000c0538032800700440b9871901520024032803f0056012c2db8003016e00742238063005a05d43b986650e4a00943f1821d0106008403c827b0371000e38c80a900560de40258075064201fc012873d00060bb40178183000e01747dc40038e2a1a2403a803d0e3209ec02b80032036206419785c90e690026008817300e6002400b873b002205cc38c80a906f201d434182ed015a06ac045846b000d0026039807500761c640548b870b6e002433286bd0cda1c945468083010208740578047013e3d32004cb870b6e01cc03a803d00761c5402280c300d22a3434480090ff6019c1388050808b01d406c8193132215541f081130b4211b4235804480e71c64054801d00e62e1c3358361005a2dd2039c01d002e01ac3b987e30041013e00e80430e760aea008c1030022048a021cb7500562dbc2e58a8c80430d4c12a40118042004405387190aa606240d4832f026a248437580bf19a6047c08e8b2a804300440538a3f0e32)) (q (ReplayFast.packedGroup 3 0x13a00bc00105860192009c0a7000200cc0018047023a24d405681351786009c3c38773029a0284046804d0de21df43f1824101660b0c00a837b024e2bd414d8dd0801f000c2998910800f000c29988db007a003c20582050172001a005c001014e00cc01f8065000614cc46d8027015a002401e80f5001e020401a82051935001600080a7006605c400180b7003a16d4029800500ca0124015804b007e174c223806b0e3a00b403887830f121e1c3ed86670ce2030c02d8f8110261df427284e70326126c043813d0a6a0f2c01b803902d10016000801d0106029c01980030a660b0c002805700c208dc4758047003e) (q (ReplayFast.packedGroup 2 0x2b404684e3011e474424f80a90f0604f415c88310e5a064c037853b018601ec0128491003500160538001006600340258017016e0074002844702ea0092006c017000e0064004800d0106003c009400d8002029c00b80070032002405680150006174c019807b23e2004400682888033029c0008033000a) (ReplayFast.packedGroup 1 0x4ac00180170ba6029c000803302e20034015804b007e1c742db8007000a0724004800b0ab6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30028 : (runProg 6 (evenMask 217) (s30028,get4 s30028 0) p30028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [12] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h12 h60 h64 h72 h76 h79 h80 h84 h103 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u93 (R u79 Z1595 79) 93) 127)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u123 := (R (R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127) u128 128)
  have u119 := (R (R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127) u128 128)
  have u115 := (R u123 (R u119 (R u113 Z2612 113) 119) 123)
  have u55 := (R u119 Z2787 119)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s30028 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3647,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1038 84),(R (R Z5099 u60 60) u124 124),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1833,Z6371,Z1833,Z1833⟩,⟨(R u113 Z2516 113),Z7307,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u12 Z159 12),Z3866,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1205,(R (R Z5451 u60 60) u124 124),Z1205,Z1205⟩,⟨Z1968,Z6831,Z1968,Z1968⟩,⟨Z2763,Z7568,Z2763,Z2763⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4459 u60 60) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1377,Z5599,Z1377,Z1377⟩,⟨Z2154,Z6953,Z2154,Z2154⟩,⟨Z2982,Z7734,Z2982,Z2982⟩⟩,⟨⟨Z696,(R Z4758 u72 72),Z696,Z696⟩,⟨(R u64 Z1621 64),Z5745,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u45 Z2297 45),Z7110,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3688,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1102,Z5139,Z1102,Z1102⟩,⟨Z1853,Z6726,Z1853,Z1853⟩,⟨(R u49 Z2532 49),Z7356,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z256,(R Z4015 u72 72),Z256,Z256⟩,⟨(R u84 Z1232 84),(R (R Z5478 u60 60) u124 124),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z2002 u55 55),Z6858,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2782,Z7598,Z2782,Z2782⟩⟩,⟨⟨(R u12 Z475 12),(R Z4559 u103 103),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u12 Z1419 12),(R Z5627 u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2180,Z6977,Z2180,Z2180⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7776,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4810 u60 60) u72 72) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1723,(R (R (R Z5793 u60 60) u103 103) u124 124),Z1723,Z1723⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z7145,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3737,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1131,Z5163,Z1131,Z1131⟩,⟨Z1869,Z6756,Z1869,Z1869⟩,⟨(R Z2649 u60 60),Z7495,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z299 u72 72),Z4148,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1293 93),Z5516,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2046,Z6893,Z2046,Z2046⟩,⟨(R u64 Z2858 64),Z7640,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u12 Z516 12),(R Z4636 u103 103),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1481 29),(R (R Z5660 u60 60) u124 124),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R Z2213 u59 59),Z7003,(R Z2213 u59 59),(R Z2213 u59 59)⟩,(R u64 (R (R Z3285 u60 60) u63 63) 64)⟩,⟨⟨(R u84 Z924 84),(R Z4847 u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1762,(R (R (R Z5825 u60 60) u103 103) u124 124),Z1762,Z1762⟩,⟨(R u109 Z2360 109),Z7218,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3794,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1160,Z5424,Z1160,Z1160⟩,⟨Z1946,Z6807,Z1946,Z1946⟩,⟨(R u119 (R u113 Z2720 113) 119),Z7524,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨Z356,Z4329,Z356,Z356⟩,⟨Z1343,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1343,Z1343⟩,⟨(R (R Z2081 u72 72) u103 103),Z6914,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u123 (R u113 Z2921 113) 123),Z7690,(R u123 (R u113 Z2921 113) 123),(R u123 (R u113 Z2921 113) 123)⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4698 u60 60) u124 124),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1510 29),Z5711,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2247,Z7054,Z2247,Z2247⟩,Z3357⟩,⟨⟨(R u84 Z1021 84),(R Z4874 u72 72),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R Z1817 u103 103) u115 115),(R (R Z5860 u60 60) u124 124),(R (R Z1817 u103 103) u115 115),(R (R Z1817 u103 103) u115 115)⟩,⟨(R u80 Z2476 80),Z7248,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3653,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1042,(R (R Z5112 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1837,Z6571,Z1837,Z1837⟩,⟨(R u113 Z2520 113),Z7314,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3879,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1215,Z5459,Z1215,Z1215⟩,⟨Z1973,Z6840,Z1973,Z1973⟩,⟨Z2770,Z7572,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4504 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,Z5604,Z1388,Z1388⟩,⟨Z2161,Z6960,Z2161,Z2161⟩,⟨Z2992,Z7741,Z2992,Z2992⟩⟩,⟨⟨(R u80 Z711 80),(R Z4763 u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u80 Z1646 80),(R (R Z5758 u60 60) u124 124),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u45 Z2302 45),Z7120,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3694,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1111,Z5144,Z1111,Z1111⟩,⟨Z1857,Z6738,Z1857,Z1857⟩,⟨(R u113 Z2552 113),Z7364,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z267,(R Z4024 u72 72),Z267,Z267⟩,⟨(R u84 Z1240 84),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2032,Z6866,Z2032,Z2032⟩,⟨Z2786,Z7606,Z2786,Z2786⟩⟩,⟨⟨Z495,(R (R Z4579 u60 60) u124 124),Z495,Z495⟩,⟨(R u84 Z1441 84),Z5634,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2184,Z6984,Z2184,Z2184⟩,⟨(R u64 Z3171 64),Z7784,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4821 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1736,(R (R Z5799 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u45 Z2332 45),Z7155,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1139,Z5173,Z1139,Z1139⟩,⟨(R u45 Z1885 45),Z6761,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R (R Z2653 u20 20) u60 60),Z7504,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z306,Z4162,Z306,Z306⟩,⟨Z1316,Z5532,Z1316,Z1316⟩,⟨Z2051,Z6898,Z2051,Z2051⟩,⟨(R u119 Z2867 119),Z7646,(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4643 u103 103),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1493 93),(R Z5680 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2219,Z7010,Z2219,Z2219⟩,Z3317⟩,⟨⟨Z954,(R Z4855 u72 72),Z954,Z954⟩,⟨Z1774,(R (R (R Z5832 u60 60) u103 103) u124 124),Z1774,Z1774⟩,⟨(R u109 Z2364 109),Z7222,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1172 u55 55),(R (R Z5428 u60 60) u124 124),(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨Z1950,Z6813,Z1950,Z1950⟩,⟨Z2744,Z7532,Z2744,Z2744⟩⟩,⟨⟨Z363,Z4354,Z363,Z363⟩,⟨Z1349,Z5570,Z1349,Z1349⟩,⟨(R u109 Z2110 109),Z6924,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u123 (R u113 Z2934 113) 123),Z7698,(R u123 (R u113 Z2934 113) 123),(R u123 (R u113 Z2934 113) 123)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4704,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1530 93),(R Z5717 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u12 Z2257 12),Z7085,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3384⟩,⟨⟨(R u84 Z1025 84),(R Z4887 u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1821,(R (R Z5869 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u49 Z2491 49),Z7252,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3674,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1076 93),Z5118,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1845,Z6718,Z1845,Z1845⟩,⟨(R u49 Z2524 49),Z7332,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3890,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1222 u20 20),Z5464,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z1978,Z6845,Z1978,Z1978⟩,⟨Z2774,Z7580,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z452 65),Z4538,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u123 Z1396 123),Z5612,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨Z2170,Z6965,Z2170,Z2170⟩,⟨(R Z2996 u124 124),Z7748,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z4799 u72 72),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5771 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2306 45),Z7129,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1118,(R Z5149 u103 103),Z1118,Z1118⟩,⟨Z1861,Z6742,Z1861,Z1861⟩,⟨(R u113 Z2556 113),Z7377,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z290,(R Z4036 u72 72),Z290,Z290⟩,⟨Z1254,(R (R Z5491 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2037,Z6884,Z2037,Z2037⟩,⟨(R u127 (R u119 Z2828 119) 127),Z7613,(R u127 (R u119 Z2828 119) 127),(R u127 (R u119 Z2828 119) 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4607,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1468 29),(R (R Z5640 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2188,Z6989,Z2188,Z2188⟩,⟨(R (R Z3206 u125 125) u128 128),Z7803,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R Z905 u20 20),(R Z4828 u72 72),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1751,Z5807,Z1751,Z1751⟩,⟨(R u45 Z2336 45),Z7202,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3538⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,⟨Z1144,(R (R Z5180 u60 60) u124 124),Z1144,Z1144⟩,⟨Z1924,Z6776,Z1924,Z1924⟩,⟨(R u84 Z2670 84),Z7509,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z322 u15 15),Z4175,(R Z322 u15 15),(R Z322 u15 15)⟩,⟨Z1327,Z5538,Z1327,Z1327⟩,⟨Z2056,Z6905,Z2056,Z2056⟩,⟨(R u119 Z2873 119),Z7655,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R Z562 u76 76),Z4660,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1502 29),Z5689,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u123 Z2229 123),Z7017,(R u123 Z2229 123),(R u123 Z2229 123)⟩,Z3325⟩,⟨⟨(R Z960 u20 20),(R (R Z4860 u72 72) u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1787,(R (R Z5840 u60 60) u124 124),Z1787,Z1787⟩,⟨(R u45 Z2384 45),Z7230,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u119 Z1184 119),Z5436,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1956,Z6820,Z1956,Z1956⟩,⟨Z2751,Z7539,Z2751,Z2751⟩⟩,⟨⟨Z372,Z4362,Z372,Z372⟩,⟨Z1355,Z5579,Z1355,Z1355⟩,⟨(R u109 Z2122 109),Z6929,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2965,Z7705,Z2965,Z2965⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4712 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1534 93),(R Z5726 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2270,Z7089,Z2270,Z2270⟩,Z3395⟩,⟨⟨(R u84 Z1030 84),(R (R (R Z4898 u60 60) u72 72) u124 124),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1825,Z6075,Z1825,Z1825⟩,⟨(R u49 Z2495 49),Z7260,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1095,Z5133,Z1095,Z1095⟩,⟨Z1849,Z6722,Z1849,Z1849⟩,⟨(R u49 Z2528 49),Z7345,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3991 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1227 u20 20),Z5471,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z1995,Z6851,Z1995,Z1995⟩,⟨Z2778,Z7591,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z463 12),(R (R Z4544 u60 60) u124 124),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R Z1407 u95 95),Z5620,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨Z2176,Z6973,Z2176,Z2176⟩,⟨(R u127 (R u123 Z3044 123) 127),Z7769,(R u127 (R u123 Z3044 123) 127),(R u127 (R u123 Z3044 123) 127)⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),(R Z4804 u72 72),(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5783 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2312 45),Z7134,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3724,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1124,Z5158,Z1124,Z1124⟩,⟨Z1865,Z6751,Z1865,Z1865⟩,⟨(R u49 Z2578 49),Z7491,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4042 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1281 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2042,Z6889,Z2042,Z2042⟩,⟨Z2852,Z7635,Z2852,Z2852⟩⟩,⟨⟨Z510,(R (R Z4612 u60 60) u124 124),Z510,Z510⟩,⟨(R u29 Z1473 29),(R (R Z5647 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2207,Z6995,Z2207,Z2207⟩,⟨(R u64 Z3278 64),Z7824,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u84 Z920 84),(R (R (R Z4835 u60 60) u72 72) u124 124),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1758,Z5812,Z1758,Z1758⟩,⟨(R u109 Z2356 109),Z7207,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3767,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,(R (R Z5187 u60 60) u124 124),Z1148,Z1148⟩,⟨Z1937,Z6798,Z1937,Z1937⟩,⟨(R Z2705 u55 55),Z7516,(R Z2705 u55 55),(R Z2705 u55 55)⟩⟩,⟨⟨(R u79 Z340 79),Z4182,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1333,Z5553,Z1333,Z1333⟩,⟨Z2073,Z6909,Z2073,Z2073⟩,⟨Z2885,Z7667,Z2885,Z2885⟩⟩,⟨⟨(R u12 Z573 12),Z4668,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1506 29),Z5700,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2237 u111 111),Z7039,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3337⟩,⟨⟨(R Z988 u115 115),(R Z4866 u72 72),(R Z988 u115 115),(R Z988 u115 115)⟩,⟨(R (R Z1812 u103 103) u115 115),Z5853,(R (R Z1812 u103 103) u115 115),(R (R Z1812 u103 103) u115 115)⟩,⟨(R u64 Z2452 64),Z7235,(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3843,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1195 u95 95),Z5441,(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z1962,Z6824,Z1962,Z1962⟩,⟨Z2757,Z7546,Z2757,Z2757⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4410 u60 60) u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1359,Z5591,Z1359,Z1359⟩,⟨Z2138,Z6949,Z2138,Z2138⟩,⟨(R Z2970 u60 60),Z7712,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4724 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1554 29),Z5736,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2291 u76 76) u124 124),Z7102,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3432⟩,⟨⟨(R u84 Z1034 84),Z5092,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1829,Z6113,Z1829,Z1829⟩,⟨(R u113 Z2508 113),Z7269,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1039 84),Z5100,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1834,Z6449,Z1834,Z1834⟩,⟨(R u113 Z2517 113),Z7308,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3868,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1209,Z5454,Z1209,Z1209⟩,⟨Z1969,Z6832,Z1969,Z1969⟩,⟨Z2764,Z7569,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z415 1),Z4498,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1381,(R Z5600 u103 103),Z1381,Z1381⟩,⟨Z2156,Z6954,Z2156,Z2156⟩,⟨Z2989,Z7735,Z2989,Z2989⟩⟩,⟨⟨(R u80 Z708 80),(R Z4759 u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u64 Z1624 64),(R (R Z5747 u60 60) u124 124),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u45 Z2298 45),Z7111,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1107,Z5141,Z1107,Z1107⟩,⟨Z1854,Z6731,Z1854,Z1854⟩,⟨(R u113 Z2549 113),Z7357,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z261,(R Z4016 u72 72),Z261,Z261⟩,⟨(R u84 Z1234 84),Z5479,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R Z2003 u55 55),Z6860,(R Z2003 u55 55),(R Z2003 u55 55)⟩,⟨Z2783,Z7600,Z2783,Z2783⟩⟩,⟨⟨Z478,(R Z4560 u103 103),Z478,Z478⟩,⟨(R u12 Z1425 12),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2181,Z6979,Z2181,Z2181⟩,⟨Z3158,Z7777,Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4811 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1733,Z5796,Z1733,Z1733⟩,⟨Z2329,Z7147,Z2329,Z2329⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3738,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1135,(R Z5167 u103 103),Z1135,Z1135⟩,⟨Z1870,Z6757,Z1870,Z1870⟩,⟨(R (R Z2650 u20 20) u60 60),Z7501,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z300,Z4152,Z300,Z300⟩,⟨(R u93 Z1299 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2048,Z6894,Z2048,Z2048⟩,⟨Z2859,Z7643,Z2859,Z2859⟩⟩,⟨⟨(R u12 Z522 12),(R (R (R Z4638 u60 60) u103 103) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1483 29),(R (R Z5669 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2214 u59 59),Z7004,(R Z2214 u59 59),(R Z2214 u59 59)⟩,(R u64 (R (R Z3286 u60 60) u63 63) 64)⟩,⟨⟨Z927,(R Z4849 u72 72),Z927,Z927⟩,⟨Z1763,(R Z5828 u103 103),Z1763,Z1763⟩,⟨(R u109 Z2361 109),Z7219,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3795,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1165,Z5425,Z1165,Z1165⟩,⟨Z1947,Z6808,Z1947,Z1947⟩,⟨(R u113 Z2726 113),Z7525,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z357,Z4343,Z357,Z357⟩,⟨Z1345,(R Z5564 u103 103),Z1345,Z1345⟩,⟨(R u45 Z2084 45),Z6918,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2927 113),Z7691,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4699 u60 60) u124 124),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1527 93),Z5712,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u12 Z2249 12),Z7082,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3359⟩,⟨⟨(R u84 Z1022 84),(R (R (R (R Z4880 u60 60) u72 72) u103 103) u124 124),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1818,(R (R Z5863 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u80 Z2479 80),Z7249,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3660,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1044 29),Z5113,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1838,Z6713,Z1838,Z1838⟩,⟨(R (R u113 Z2521 113) u115 115),Z7322,(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩⟩,⟨⟨Z194,Z3881,Z194,Z194⟩,⟨Z1216,Z5460,Z1216,Z1216⟩,⟨Z1974,Z6841,Z1974,Z1974⟩,⟨Z2771,Z7573,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z441 65),(R Z4522 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u123 Z1390 123),(R (R Z5605 u60 60) u124 124),(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨Z2164,Z6961,Z2164,Z2164⟩,⟨(R Z2993 u124 124),Z7742,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4764 u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u80 Z1649 80),(R Z5762 u103 103),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 Z2303 45),Z7121,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,(R (R Z5145 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1858,Z6739,Z1858,Z1858⟩,⟨(R u113 Z2553 113),Z7370,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z281,(R Z4030 u72 72),Z281,Z281⟩,⟨Z1242,(R Z5486 u103 103),Z1242,Z1242⟩,⟨Z2033,Z6869,Z2033,Z2033⟩,⟨(R u127 (R u119 Z2815 119) 127),Z7607,(R u127 (R u119 Z2815 119) 127),(R u127 (R u119 Z2815 119) 127)⟩⟩,⟨⟨Z502,(R (R Z4580 u60 60) u124 124),Z502,Z502⟩,⟨(R u84 Z1444 84),(R (R Z5635 u60 60) u124 124),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2185,Z6985,Z2185,Z2185⟩,⟨Z3183,Z7797,Z3183,Z3183⟩⟩,⟨⟨Z883,(R Z4822 u72 72),Z883,Z883⟩,⟨Z1737,Z5802,Z1737,Z1737⟩,⟨(R u45 Z2333 45),Z7176,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1140,Z5174,Z1140,Z1140⟩,⟨(R u109 Z1905 109),Z6767,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2654 u20 20) u60 60),Z7505,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z310,Z4164,Z310,Z310⟩,⟨Z1321,Z5535,Z1321,Z1321⟩,⟨Z2052,Z6901,Z2052,Z2052⟩,⟨(R u119 Z2869 119),Z7652,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4644 u103 103),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R Z5682 u103 103),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125)⟩,⟨(R u123 Z2223 123),Z7011,(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3318⟩,⟨⟨(R Z957 u20 20),(R (R (R Z4856 u60 60) u72 72) u124 124),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1782,(R Z5833 u103 103),Z1782,Z1782⟩,⟨(R u109 Z2365 109),Z7227,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3808,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1174 u55 55),Z5429,(R Z1174 u55 55),(R Z1174 u55 55)⟩,⟨Z1951,Z6815,Z1951,Z1951⟩,⟨Z2748,Z7533,Z2748,Z2748⟩⟩,⟨⟨Z365,(R (R Z4358 u60 60) u124 124),Z365,Z365⟩,⟨Z1352,(R (R Z5574 u60 60) u124 124),Z1352,Z1352⟩,⟨(R u109 Z2115 109),Z6925,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2939 113),Z7699,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4709 u60 60) u124 124),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1531 93),Z5719,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u12 Z2260 12),Z7086,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3385⟩,⟨⟨(R u84 Z1026 84),(R (R (R Z4891 u60 60) u72 72) u124 124),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1822,Z6033,Z1822,Z1822⟩,⟨(R u49 Z2492 49),Z7257,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),Z5122,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1846,Z6719,Z1846,Z1846⟩,⟨(R u49 Z2525 49),Z7336,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3892,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1223 u20 20),(R Z5465 u103 103),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1982,Z6848,Z1982,Z1982⟩,⟨Z2775,Z7588,Z2775,Z2775⟩⟩,⟨⟨(R Z455 u77 77),Z4540,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u123 Z1401 123),(R (R Z5614 u60 60) u124 124),(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨Z2171,Z6966,Z2171,Z2171⟩,⟨(R Z2998 u124 124),Z7749,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R Z4800 u72 72),(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5776 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2307 45),Z7130,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1119,Z5150,Z1119,Z1119⟩,⟨Z1862,Z6743,Z1862,Z1862⟩,⟨(R u113 Z2557 113),Z7378,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z291,(R (R (R Z4038 u60 60) u72 72) u124 124),Z291,Z291⟩,⟨(R u29 Z1255 29),Z5492,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2038,Z6885,Z2038,Z2038⟩,⟨(R u119 (R (R Z2836 u103 103) u115 115) 119),Z7615,(R u119 (R (R Z2836 u103 103) u115 115) 119),(R u119 (R (R Z2836 u103 103) u115 115) 119)⟩⟩,⟨⟨(R Z507 u76 76),Z4608,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1470 29),Z5643,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2189,Z6992,Z2189,Z2189⟩,⟨(R (R Z3207 u125 125) u128 128),Z7805,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4829 u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1753,(R (R Z5808 u60 60) u124 124),Z1753,Z1753⟩,⟨(R u45 Z2337 45),Z7203,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1145,Z5183,Z1145,Z1145⟩,⟨Z1925,Z6793,Z1925,Z1925⟩,⟨(R u84 Z2673 84),Z7512,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z323,Z4176,Z323,Z323⟩,⟨Z1328,(R (R Z5539 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2067,Z6906,Z2067,Z2067⟩,⟨(R u119 Z2876 119),Z7660,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4663 u60 60) u124 124),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1503 29),(R (R Z5690 u60 60) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2230,Z7019,Z2230,Z2230⟩,Z3328⟩,⟨⟨(R u84 Z967 84),(R Z4861 u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1788,(R (R Z5844 u60 60) u124 124),Z1788,Z1788⟩,⟨(R u45 Z2393 45),Z7231,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u119 Z1187 119),Z5438,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1957,Z6821,Z1957,Z1957⟩,⟨Z2753,Z7540,Z2753,Z2753⟩⟩,⟨⟨(R Z374 u16 16),Z4378,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1356,(R (R Z5581 u60 60) u124 124),Z1356,Z1356⟩,⟨(R u109 Z2128 109),Z6946,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2966,Z7706,Z2966,Z2966⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4716,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1535 93),(R Z5727 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2273,Z7090,Z2273,Z2273⟩,Z3397⟩,⟨⟨(R u84 Z1031 84),(R Z4899 u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1826,Z6077,Z1826,Z1826⟩,⟨(R u49 Z2497 49),Z7265,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3682,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1096,Z5134,Z1096,Z1096⟩,⟨Z1850,Z6723,Z1850,Z1850⟩,⟨(R u49 Z2529 49),Z7353,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4006 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z1228 84),Z5474,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z1998 u55 55),Z6853,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2779,Z7592,Z2779,Z2779⟩⟩,⟨⟨Z465,Z4546,Z465,Z465⟩,⟨Z1413,(R (R Z5622 u60 60) u124 124),Z1413,Z1413⟩,⟨Z2177,Z6974,Z2177,Z2177⟩,⟨(R (R u123 (R Z3049 u115 115) 123) u124 124),Z7770,(R (R u123 (R Z3049 u115 115) 123) u124 124),(R (R u123 (R Z3049 u115 115) 123) u124 124)⟩⟩,⟨⟨(R u80 Z819 80),(R Z4806 u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5786 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2314 109),Z7137,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3729,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1125,Z5159,Z1125,Z1125⟩,⟨Z1866,Z6752,Z1866,Z1866⟩,⟨(R u49 Z2579 49),Z7492,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4043 u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1286 93),Z5501,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2043,Z6890,Z2043,Z2043⟩,⟨Z2853,Z7636,Z2853,Z2853⟩⟩,⟨⟨(R Z511 u76 76),Z4615,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1474 29),(R (R Z5650 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2210 u59 59),Z6996,(R Z2210 u59 59),(R Z2210 u59 59)⟩,(R u64 Z3279 64)⟩,⟨⟨(R u84 Z921 84),(R Z4836 u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1759,(R (R Z5814 u60 60) u124 124),Z1759,Z1759⟩,⟨(R u109 Z2357 109),Z7208,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3773,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1149,(R (R Z5190 u60 60) u124 124),Z1149,Z1149⟩,⟨Z1940,Z6799,Z1940,Z1940⟩,⟨(R u119 (R u113 Z2708 113) 119),Z7517,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨(R u79 Z343 79),Z4183,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1335,Z5554,Z1335,Z1335⟩,⟨(R (R Z2078 u72 72) u103 103),Z6910,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R Z2892 u128 128),Z7668,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4683 u60 60) u124 124),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1507 29),(R (R Z5702 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2242,Z7045,Z2242,Z2242⟩,Z3339⟩,⟨⟨(R u84 Z1017 84),(R Z4871 u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1813 u103 103),(R (R Z5854 u60 60) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2457 u16 16),Z7240,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3594⟩⟩,⟨⟨⟨Z139,Z3847,Z139,Z139⟩,⟨Z1201,Z5445,Z1201,Z1201⟩,⟨Z1963,Z6826,Z1963,Z1963⟩,⟨Z2758,Z7547,Z2758,Z2758⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4411 u60 60) u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1360,Z5593,Z1360,Z1360⟩,⟨Z2145,Z6950,Z2145,Z2145⟩,⟨(R Z2972 u60 60),Z7713,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4754 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1555 29),Z5739,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2292 u76 76) u124 124),Z7107,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,Z3433⟩,⟨⟨(R u84 Z1035 84),Z5096,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1830,Z6115,Z1830,Z1830⟩,⟨(R u113 Z2509 113),Z7272,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3651,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1040 84),Z5106,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1835,Z6451,Z1835,Z1835⟩,⟨(R u113 Z2518 113),Z7311,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3875,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1210,Z5457,Z1210,Z1210⟩,⟨Z1971,Z6836,Z1971,Z1971⟩,⟨Z2768,Z7570,Z2768,Z2768⟩⟩,⟨⟨Z429,(R (R Z4502 u60 60) u124 124),Z429,Z429⟩,⟨(R Z1382 u59 59),Z5601,(R Z1382 u59 59),(R Z1382 u59 59)⟩,⟨Z2158,Z6956,Z2158,Z2158⟩,⟨Z2990,Z7736,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4760 u72 72) u103 103),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R Z1627 u16 16),Z5748,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2299 45),Z7112,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3690,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1108,Z5142,Z1108,Z1108⟩,⟨Z1855,Z6736,Z1855,Z1855⟩,⟨(R u113 Z2550 113),Z7362,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z262,(R (R Z4020 u72 72) u103 103),Z262,Z262⟩,⟨Z1236,(R Z5483 u103 103),Z1236,Z1236⟩,⟨Z2030,Z6863,Z2030,Z2030⟩,⟨Z2784,Z7602,Z2784,Z2784⟩⟩,⟨⟨Z491,Z4576,Z491,Z491⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5630 u103 103),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2182,Z6982,Z2182,Z2182⟩,⟨(R u64 Z3169 64),Z7779,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4815 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1734,Z5797,Z1734,Z1734⟩,⟨(R u45 Z2330 45),Z7152,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1137,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1137,Z1137⟩,⟨Z1871,Z6758,Z1871,Z1871⟩,⟨(R Z2651 u20 20),Z7502,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z303,Z4156,Z303,Z303⟩,⟨Z1304,Z5527,Z1304,Z1304⟩,⟨Z2049,Z6895,Z2049,Z2049⟩,⟨(R u64 Z2860 64),Z7644,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z528,(R (R (R Z4639 u60 60) u103 103) u124 124),Z528,Z528⟩,⟨(R u93 Z1485 93),Z5675,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2217,Z7006,Z2217,Z2217⟩,(R u64 (R Z3288 u63 63) 64)⟩,⟨⟨Z934,(R Z4852 u72 72),Z934,Z934⟩,⟨Z1765,(R (R (R Z5829 u60 60) u103 103) u124 124),Z1765,Z1765⟩,⟨(R u109 Z2362 109),Z7220,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3797,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1170 u55 55),Z5426,(R Z1170 u55 55),(R Z1170 u55 55)⟩,⟨Z1948,Z6810,Z1948,Z1948⟩,⟨Z2734,Z7526,Z2734,Z2734⟩⟩,⟨⟨Z359,Z4350,Z359,Z359⟩,⟨Z1346,Z5567,Z1346,Z1346⟩,⟨(R u45 Z2095 45),Z6919,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2928 113),Z7692,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4700 u60 60) u124 124),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1528 93),(R (R Z5714 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u12 Z2251 12),Z7083,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3366⟩,⟨⟨(R u84 Z1023 84),(R Z4885 u72 72),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1819,Z5864,Z1819,Z1819⟩,⟨(R (R Z2482 u111 111) u128 128),Z7250,(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3671,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1050 29),Z5116,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1840,Z6714,Z1840,Z1840⟩,⟨Z2522,Z7323,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z195 1),Z3888,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1217,(R (R Z5461 u60 60) u124 124),Z1217,Z1217⟩,⟨Z1975,Z6842,Z1975,Z1975⟩,⟨Z2772,Z7578,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z446 65),Z4534,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,Z5606,Z1394,Z1394⟩,⟨Z2165,Z6962,Z2165,Z2165⟩,⟨(R Z2994 u124 124),Z7743,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z715,(R (R (R Z4765 u60 60) u72 72) u124 124),Z715,Z715⟩,⟨(R (R Z1654 u95 95) u128 128),(R Z5763 u103 103),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨(R u45 Z2304 45),Z7125,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1116,Z5146,Z1116,Z1116⟩,⟨Z1859,Z6740,Z1859,Z1859⟩,⟨(R u113 Z2554 113),Z7371,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z282,(R Z4034 u72 72),Z282,Z282⟩,⟨(R u84 Z1245 84),Z5489,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2034,Z6871,Z2034,Z2034⟩,⟨(R u119 Z2817 119),Z7609,(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z503,(R Z4592 u103 103),Z503,Z503⟩,⟨(R u84 Z1450 84),Z5636,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2186,Z6986,Z2186,Z2186⟩,⟨Z3201,Z7798,Z3201,Z3201⟩⟩,⟨⟨Z900,(R (R (R Z4823 u60 60) u72 72) u124 124),Z900,Z900⟩,⟨Z1749,Z5803,Z1749,Z1749⟩,⟨(R u45 Z2334 45),Z7180,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1142,(R (R Z5175 u60 60) u124 124),Z1142,Z1142⟩,⟨(R u109 Z1906 109),Z6771,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2666,Z7506,Z2666,Z2666⟩⟩,⟨⟨Z316,Z4170,Z316,Z316⟩,⟨Z1322,Z5536,Z1322,Z1322⟩,⟨Z2053,Z6903,Z2053,Z2053⟩,⟨(R u119 Z2870 119),Z7653,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨(R u79 Z556 79),Z4651,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1500,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1500,Z1500⟩,⟨Z2224,Z7013,Z2224,Z2224⟩,Z3319⟩,⟨⟨(R Z958 u20 20),(R Z4857 u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1783,(R (R (R Z5835 u60 60) u103 103) u124 124),Z1783,Z1783⟩,⟨Z2381,Z7228,Z2381,Z2381⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1180,Z5432,Z1180,Z1180⟩,⟨Z1953,Z6818,Z1953,Z1953⟩,⟨Z2749,Z7534,Z2749,Z2749⟩⟩,⟨⟨Z366,(R (R Z4359 u60 60) u124 124),Z366,Z366⟩,⟨Z1353,Z5577,Z1353,Z1353⟩,⟨(R u109 Z2116 109),Z6926,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2946,Z7700,Z2946,Z2946⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4710 u60 60) u124 124),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1532 93),Z5720,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2263 u60 60),Z7087,(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3392⟩,⟨⟨(R u84 Z1027 84),(R (R (R Z4895 u60 60) u72 72) u124 124),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1823,Z6035,Z1823,Z1823⟩,⟨(R u49 Z2493 49),Z7258,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3677,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),(R (R Z5124 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1847,Z6720,Z1847,Z1847⟩,⟨(R u49 Z2526 49),Z7338,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3979 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1224 u20 20),Z5468,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z1984,Z6849,Z1984,Z1984⟩,⟨Z2776,Z7589,Z2776,Z2776⟩⟩,⟨⟨Z459,(R (R Z4542 u60 60) u124 124),Z459,Z459⟩,⟨(R u123 Z1402 123),Z5615,(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨Z2174,Z6971,Z2174,Z2174⟩,⟨(R u127 (R u123 Z3037 123) 127),Z7751,(R u127 (R u123 Z3037 123) 127),(R u127 (R u123 Z3037 123) 127)⟩⟩,⟨⟨(R u80 (R u79 Z806 79) 80),(R Z4802 u72 72),(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5780 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2309 45),Z7131,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3721,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1120,(R (R Z5154 u60 60) u124 124),Z1120,Z1120⟩,⟨Z1863,Z6745,Z1863,Z1863⟩,⟨(R u113 Z2558 113),Z7489,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z292,(R (R (R Z4039 u60 60) u72 72) u124 124),Z292,Z292⟩,⟨(R u29 Z1261 29),(R (R Z5496 u60 60) u124 124),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2039,Z6887,Z2039,Z2039⟩,⟨Z2840,Z7633,Z2840,Z2840⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4610 u60 60) u124 124),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1471 29),(R (R Z5644 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2191,Z6993,Z2191,Z2191⟩,⟨(R (R Z3208 u125 125) u128 128),Z7809,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4830 u72 72) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1755,Z5809,Z1755,Z1755⟩,⟨(R u45 Z2338 45),Z7205,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3764,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1146,(R (R Z5184 u60 60) u124 124),Z1146,Z1146⟩,⟨Z1931,Z6794,Z1931,Z1931⟩,⟨(R (R Z2675 u115 115) u124 124),Z7513,(R (R Z2675 u115 115) u124 124),(R (R Z2675 u115 115) u124 124)⟩⟩,⟨⟨(R Z325 u15 15),(R (R Z4178 u60 60) u124 124),(R Z325 u15 15),(R Z325 u15 15)⟩,⟨Z1329,Z5546,Z1329,Z1329⟩,⟨Z2068,Z6907,Z2068,Z2068⟩,⟨Z2878,Z7662,Z2878,Z2878⟩⟩,⟨⟨(R u12 Z568 12),Z4666,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1504 29),Z5698,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u123 Z2231 123),Z7022,(R u123 Z2231 123),(R u123 Z2231 123)⟩,Z3333⟩,⟨⟨(R u84 Z968 84),(R Z4863 u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1789,(R (R Z5847 u60 60) u124 124),Z1789,Z1789⟩,⟨Z2435,Z7232,Z2435,Z2435⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u119 Z1190 119),Z5439,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z1960,Z6822,Z1960,Z1960⟩,⟨Z2754,Z7541,Z2754,Z2754⟩⟩,⟨⟨(R Z375 u16 16),Z4402,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1357,(R (R Z5584 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2133,Z6947,Z2133,Z2133⟩,⟨(R Z2968 u60 60),Z7707,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4722 u60 60) u124 124),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1536 93),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2279,Z7092,Z2279,Z2279⟩,Z3399⟩,⟨⟨(R u84 Z1032 84),(R (R (R Z4901 u60 60) u72 72) u124 124),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1827,Z6079,Z1827,Z1827⟩,⟨(R u49 Z2505 49),Z7266,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3683,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1099,(R (R Z5135 u60 60) u124 124),Z1099,Z1099⟩,⟨Z1851,Z6724,Z1851,Z1851⟩,⟨(R u49 Z2530 49),Z7354,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z244 u77 77),(R Z4010 u72 72),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1229,Z5475,Z1229,Z1229⟩,⟨Z1999,Z6856,Z1999,Z1999⟩,⟨Z2780,Z7594,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z471 12),Z4548,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1414,Z5623,Z1414,Z1414⟩,⟨Z2178,Z6975,Z2178,Z2178⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7771,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4808 u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5790 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2315 109),Z7138,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1127,Z5160,Z1127,Z1127⟩,⟨Z1867,Z6754,Z1867,Z1867⟩,⟨(R u49 Z2591 49),Z7493,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4044 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1287 93),(R (R Z5503 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2044,Z6891,Z2044,Z2044⟩,⟨(R u64 Z2855 64),Z7637,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z512,Z4616,Z512,Z512⟩,⟨(R u29 Z1476 29),Z5658,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2211,Z7001,Z2211,Z2211⟩,(R u64 Z3280 64)⟩,⟨⟨(R u84 Z922 84),(R Z4840 u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1760,(R Z5819 u103 103),Z1760,Z1760⟩,⟨(R u109 Z2358 109),Z7209,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3774,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1153,Z5420,Z1153,Z1153⟩,⟨Z1943,Z6801,Z1943,Z1943⟩,⟨(R u113 Z2713 113),Z7522,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4184,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1336,(R (R Z5556 u60 60) u124 124),Z1336,Z1336⟩,⟨(R (R Z2079 u72 72) u103 103),Z6911,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2893,Z7688,Z2893,Z2893⟩⟩,⟨⟨(R u12 Z575 12),Z4694,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1508 29),Z5703,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2243,Z7047,Z2243,Z2243⟩,Z3351⟩,⟨⟨(R u84 Z1018 84),(R Z4872 u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1814 u103 103) u115 115),Z5855,(R (R Z1814 u103 103) u115 115),(R (R Z1814 u103 103) u115 115)⟩,⟨Z2472,Z7243,Z2472,Z2472⟩,Z3595⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,⟨Z1203,Z5449,Z1203,Z1203⟩,⟨Z1966,Z6829,Z1966,Z1966⟩,⟨Z2760,Z7554,Z2760,Z2760⟩⟩,⟨⟨Z406,Z4443,Z406,Z406⟩,⟨Z1368,(R (R Z5595 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2150,Z6951,Z2150,Z2150⟩,⟨Z2978,Z7715,Z2978,Z2978⟩⟩,⟨⟨(R Z694 u16 16),(R Z4755 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z5740 u60 60) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2293 u76 76) u124 124),Z7108,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3434⟩,⟨⟨(R u84 Z1036 84),Z5097,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1831,Z6187,Z1831,Z1831⟩,⟨(R u113 Z2510 113),Z7273,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3652,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1041 84),Z5110,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1836,Z6547,Z1836,Z1836⟩,⟨(R u113 Z2519 113),Z7312,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3877,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1211,Z5458,Z1211,Z1211⟩,⟨Z1972,Z6839,Z1972,Z1972⟩,⟨Z2769,Z7571,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4503 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1383 u59 59),Z5603,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨Z2159,Z6959,Z2159,Z2159⟩,⟨Z2991,Z7738,Z2991,Z2991⟩⟩,⟨⟨(R u80 Z710 80),(R Z4761 u72 72),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u80 Z1644 80),(R (R Z5750 u60 60) u124 124),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2300 45),Z7118,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3454⟩⟩,⟨⟨⟨Z35,Z3691,Z35,Z35⟩,⟨Z1110,Z5143,Z1110,Z1110⟩,⟨Z1856,Z6737,Z1856,Z1856⟩,⟨(R u113 Z2551 113),Z7363,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z263,(R Z4023 u72 72),Z263,Z263⟩,⟨(R u84 Z1238 84),(R Z5484 u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2031,Z6864,Z2031,Z2031⟩,⟨Z2785,Z7605,Z2785,Z2785⟩⟩,⟨⟨Z492,(R (R Z4578 u60 60) u124 124),Z492,Z492⟩,⟨Z1440,Z5633,Z1440,Z1440⟩,⟨Z2183,Z6983,Z2183,Z2183⟩,⟨(R u64 Z3170 64),Z7782,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4816 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,Z5798,Z1735,Z1735⟩,⟨(R u45 Z2331 45),Z7153,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3741,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1138,(R Z5170 u103 103),Z1138,Z1138⟩,⟨(R u45 Z1873 45),Z6759,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7503,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z304,(R Z4160 u103 103),Z304,Z304⟩,⟨Z1307,(R (R Z5529 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2050,Z6896,Z2050,Z2050⟩,⟨(R Z2863 u55 55),Z7645,(R Z2863 u55 55),(R Z2863 u55 55)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4640 u60 60) u103 103) u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1486 93),(R (R Z5677 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u123 Z2218 123),Z7009,(R u123 Z2218 123),(R u123 Z2218 123)⟩,(R u64 (R (R Z3289 u60 60) u63 63) 64)⟩,⟨⟨Z936,(R Z4854 u72 72),Z936,Z936⟩,⟨Z1770,(R Z5830 u103 103),Z1770,Z1770⟩,⟨(R u109 Z2363 109),Z7221,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1171 u55 55),Z5427,(R Z1171 u55 55),(R Z1171 u55 55)⟩,⟨Z1949,Z6811,Z1949,Z1949⟩,⟨Z2742,Z7531,Z2742,Z2742⟩⟩,⟨⟨Z360,Z4352,Z360,Z360⟩,⟨Z1347,(R (R Z5569 u60 60) u124 124),Z1347,Z1347⟩,⟨(R u45 Z2096 45),Z6920,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u123 (R u113 Z2933 113) 123),Z7697,(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4702,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1529 93),Z5715,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u12 Z2255 12),Z7084,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3382⟩,⟨⟨(R u84 Z1024 84),(R (R (R Z4886 u60 60) u72 72) u124 124),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1820,(R (R Z5866 u60 60) u124 124),Z1820,Z1820⟩,⟨(R u49 Z2490 49),Z7251,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1070 93),Z5117,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1844,Z6715,Z1844,Z1844⟩,⟨(R u49 Z2523 49),Z7326,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z218,Z3889,Z218,Z218⟩,⟨Z1221,Z5462,Z1221,Z1221⟩,⟨Z1976,Z6843,Z1976,Z1976⟩,⟨Z2773,Z7579,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z447 65),Z4536,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u123 Z1395 123),Z5610,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2166,Z6964,Z2166,Z2166⟩,⟨(R Z2995 u124 124),Z7745,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z722 u77 77),(R Z4766 u72 72),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2305 45),Z7128,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1117,Z5148,Z1117,Z1117⟩,⟨Z1860,Z6741,Z1860,Z1860⟩,⟨(R u113 Z2555 113),Z7372,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z283,(R Z4035 u72 72),Z283,Z283⟩,⟨(R Z1251 u72 72),Z5490,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2036,Z6875,Z2036,Z2036⟩,⟨(R u127 (R u119 Z2822 119) 127),Z7612,(R u127 (R u119 Z2822 119) 127),(R u127 (R u119 Z2822 119) 127)⟩⟩,⟨⟨Z504,Z4604,Z504,Z504⟩,⟨(R (R Z1462 u76 76) u124 124),Z5638,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2187,Z6987,Z2187,Z2187⟩,⟨(R (R Z3205 u125 125) u128 128),Z7800,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z901,(R Z4824 u72 72),Z901,Z901⟩,⟨Z1750,(R (R Z5804 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u45 Z2335 45),Z7182,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1143,Z5176,Z1143,Z1143⟩,⟨(R Z1920 u103 103),Z6774,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u84 Z2667 84),Z7507,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R Z321 u15 15),Z4172,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1323,Z5537,Z1323,Z1323⟩,⟨Z2055,Z6904,Z2055,Z2055⟩,⟨(R u119 Z2872 119),Z7654,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R u79 Z557 79),Z4656,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1501 29),Z5688,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u123 Z2225 123),Z7016,(R u123 Z2225 123),(R u123 Z2225 123)⟩,Z3320⟩,⟨⟨(R Z959 u20 20),(R Z4859 u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1786,Z5839,Z1786,Z1786⟩,⟨(R u45 Z2383 45),Z7229,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u119 Z1181 119),Z5434,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1954,Z6819,Z1954,Z1954⟩,⟨Z2750,Z7536,Z2750,Z2750⟩⟩,⟨⟨Z369,(R (R Z4360 u60 60) u124 124),Z369,Z369⟩,⟨Z1354,(R (R Z5578 u60 60) u124 124),Z1354,Z1354⟩,⟨(R u109 Z2121 109),Z6927,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2964,Z7702,Z2964,Z2964⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z4711 u60 60) u124 124),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1533 93),(R (R Z5722 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2269,Z7088,Z2269,Z2269⟩,Z3393⟩,⟨⟨(R u84 Z1029 84),(R Z4896 u72 72),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1824,Z6055,Z1824,Z1824⟩,⟨(R u49 Z2494 49),Z7259,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3679,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1091,Z5125,Z1091,Z1091⟩,⟨Z1848,Z6721,Z1848,Z1848⟩,⟨(R u49 Z2527 49),Z7340,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3990 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1226 u20 20),(R (R Z5470 u60 60) u124 124),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z1990,Z6850,Z1990,Z1990⟩,⟨Z2777,Z7590,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4543 u60 60) u124 124),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u123 Z1406 123),Z5618,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2175,Z6972,Z2175,Z2175⟩,⟨(R u127 (R u123 Z3038 123) 127),Z7754,(R u127 (R u123 Z3038 123) 127),(R u127 (R u123 Z3038 123) 127)⟩⟩,⟨⟨(R u80 (R u79 Z807 79) 80),(R Z4803 u72 72),(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5781,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2310 45),Z7132,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1121,(R Z5157 u103 103),Z1121,Z1121⟩,⟨Z1864,Z6750,Z1864,Z1864⟩,⟨Z2574,Z7490,Z2574,Z2574⟩⟩,⟨⟨Z293,(R (R (R Z4040 u60 60) u72 72) u124 124),Z293,Z293⟩,⟨(R u29 Z1267 29),Z5499,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2040,Z6888,Z2040,Z2040⟩,⟨(R u64 Z2851 64),Z7634,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4611 u60 60) u124 124),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1472 29),Z5645,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2198,Z6994,Z2198,Z2198⟩,⟨(R Z3209 u125 125),Z7818,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z908,(R Z4831 u72 72),Z908,Z908⟩,⟨Z1756,(R (R Z5811 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u45 Z2339 45),Z7206,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1147,Z5185,Z1147,Z1147⟩,⟨Z1936,Z6797,Z1936,Z1936⟩,⟨(R u49 Z2687 49),Z7514,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z326 u15 15),(R (R Z4179 u60 60) u124 124),(R Z326 u15 15),(R Z326 u15 15)⟩,⟨Z1330,(R (R Z5548 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2070,Z6908,Z2070,Z2070⟩,⟨Z2879,Z7664,Z2879,Z2879⟩⟩,⟨⟨(R u12 Z569 12),Z4667,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1505 29),(R (R Z5699 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u123 Z2235 123),Z7024,(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3335⟩,⟨⟨(R u84 Z970 84),(R (R (R Z4865 u60 60) u72 72) u124 124),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1800,(R (R Z5850 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u64 Z2441 64),Z7233,(R u64 Z2441 64),(R u64 Z2441 64)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3839,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u119 Z1193 119),(R (R Z5440 u60 60) u124 124),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1961,Z6823,Z1961,Z1961⟩,⟨Z2755,Z7543,Z2755,Z2755⟩⟩,⟨⟨(R Z377 u16 16),Z4404,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1358,Z5589,Z1358,Z1358⟩,⟨Z2136,Z6948,Z2136,Z2136⟩,⟨(R Z2969 u60 60),Z7709,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z671,(R (R Z4723 u60 60) u124 124),Z671,Z671⟩,⟨Z1552,(R (R Z5735 u60 60) u124 124),Z1552,Z1552⟩,⟨(R Z2290 u76 76),Z7097,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3401⟩,⟨⟨(R u84 Z1033 84),Z5088,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1828,Z6081,Z1828,Z1828⟩,⟨(R u113 Z2507 113),Z7267,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3684,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1101,Z5136,Z1101,Z1101⟩,⟨Z1852,Z6725,Z1852,Z1852⟩,⟨(R u49 Z2531 49),Z7355,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z247,(R Z4012 u72 72),Z247,Z247⟩,⟨Z1231,Z5476,Z1231,Z1231⟩,⟨(R Z2001 u55 55),Z6857,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2781,Z7597,Z2781,Z2781⟩⟩,⟨⟨(R u12 Z472 12),Z4556,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u12 Z1416 12),(R Z5625 u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2179,Z6976,Z2179,Z2179⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7773,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4809 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1712,(R Z5791 u103 103),Z1712,Z1712⟩,⟨(R u109 Z2322 109),Z7139,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1128,(R (R Z5162 u60 60) u124 124),Z1128,Z1128⟩,⟨Z1868,Z6755,Z1868,Z1868⟩,⟨Z2628,Z7494,Z2628,Z2628⟩⟩,⟨⟨(R Z297 u72 72),Z4146,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1292 93),(R (R Z5506 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2045,Z6892,Z2045,Z2045⟩,⟨(R u64 Z2857 64),Z7638,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u12 Z515 12),(R Z4623 u103 103),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1480 29),Z5659,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R Z2212 u59 59),Z7002,(R Z2212 u59 59),(R Z2212 u59 59)⟩,(R u64 Z3284 64)⟩,⟨⟨(R u84 Z923 84),(R (R (R Z4846 u60 60) u72 72) u124 124),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1761,(R (R (R Z5820 u60 60) u103 103) u124 124),Z1761,Z1761⟩,⟨(R u109 Z2359 109),Z7215,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3793,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1154,Z5421,Z1154,Z1154⟩,⟨Z1945,Z6803,Z1945,Z1945⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7523,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z354,Z4326,Z354,Z354⟩,⟨Z1337,(R Z5561 u103 103),Z1337,Z1337⟩,⟨(R (R Z2080 u72 72) u103 103),Z6912,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2916 u59 59),Z7689,(R Z2916 u59 59),(R Z2916 u59 59)⟩⟩,⟨⟨(R u12 Z579 12),Z4696,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1509 29),(R (R Z5705 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u12 Z2246 12),Z7050,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3352⟩,⟨⟨(R u84 Z1020 84),(R (R (R Z4873 u60 60) u72 72) u124 124),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1815 u115 115),(R (R Z5857 u60 60) u124 124),(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u80 Z2474 80),Z7245,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3613⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3861,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1204,Z5450,Z1204,Z1204⟩,⟨Z1967,Z6830,Z1967,Z1967⟩,⟨Z2762,Z7567,Z2762,Z2762⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4458 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1374,Z5596,Z1374,Z1374⟩,⟨Z2151,Z6952,Z2151,Z2151⟩,⟨Z2979,Z7733,Z2979,Z2979⟩⟩,⟨⟨(R Z695 u16 16),(R Z4756 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1606,(R (R Z5744 u60 60) u124 124),Z1606,Z1606⟩,⟨(R (R Z2294 u76 76) u124 124),Z7109,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3437⟩,⟨⟨(R u84 Z1037 84),Z5098,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1832,Z6369,Z1832,Z1832⟩,⟨(R u113 Z2515 113),Z7275,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30028 ok30028)
