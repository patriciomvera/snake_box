import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s41597 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2089213) (lf 1130538755796418572) (lf 57349)) (node (lf 15503532167) (lf 17046683715) (lf 9002983986652628320312) (lf 15503532167)) (node (lf 128107668906121) (lf 10603839518) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852630117) (lf 1144030864859971668) (lf 7852630117) (lf 7852630117))) (node (node (lf 145136608681990) (lf 3326251) (lf 1130534359360454692) (lf 145136608681990)) (node (lf 4362461229) (lf 878301994975412276) (lf 4362461229) (lf 4362461229)) (node (lf 5839167571) (lf 136351656640566) (lf 5839167571) (lf 5839167571)) (node (lf 68726792429613) (lf 8265096203806836424750) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 44531361882121) (lf 3391835) (lf 1062977065811017832) (lf 44531361882121)) (node (lf 16577454263) (lf 12080021520) (lf 16577454263) (lf 16577454263)) (node (lf 9076798001593970114710) (lf 9371729701549977747484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727597867123) (lf 1116998268757852224) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1286299) (lf 3539327) (lf 7674584203072756809742) (lf 1286299)) (node (lf 4362592311) (lf 918833285130780688) (lf 4362592311) (lf 4362592311)) (node (lf 9298167940976408625308) (lf 9150593953745941037086) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2039929) (lf 137998775836694) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597573) (lf 3162371) (lf 1130533258372415502) (lf 1597573)) (node (lf 101716168319113) (lf 107212987547678) (lf 8560262142076933308496) (lf 101716168319113)) (node (lf 59928551710733) (lf 14362673238) (lf 59928551710733) (lf 59928551710733)) (node (lf 7047274567) (lf 900819992575393836) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476787339) (lf 3359035) (lf 108856349327387) (lf 11476787339)) (node (lf 16308920467) (lf 112163608428611) (lf 16308920467) (lf 16308920467)) (node (lf 48933972254741) (lf 15034024032) (lf 48933972254741) (lf 48933972254741)) (node (lf 15906480301) (lf 7822284277342989189172) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220629) (lf 3260771) (lf 1108016360619688046) (lf 1220629)) (node (lf 136902151184565) (lf 85767141687312) (lf 136902151184565) (lf 136902151184565)) (node (lf 136903762026697) (lf 9371900838335818137628) (lf 136903762026697) (lf 136903762026697)) (node (lf 139104933028053) (lf 138551887888462) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 8117414155484147122316) (lf 116561319460880) (lf 8560262105793049591822) (lf 8117414155484147122316)) (node (lf 12819226783) (lf 105558351282192) (lf 12819226783) (lf 12819226783)) (node (lf 17114587295) (lf 819750800967778350) (lf 17114587295) (lf 17114587295)) (node (lf 136905775554777) (lf 1130493675550572552) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 2483200005) (lf 3227913) (lf 1130534358286712852) (lf 2483200005)) (node (lf 3020251149) (lf 13087604814) (lf 3020251149) (lf 3020251149)) (node (lf 8707854109071898132620) (lf 138550008840236) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 197919140266084) (lf 9298113870836938735660) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 95118293049477) (lf 3342661) (lf 138005084799044) (lf 95118293049477)) (node (lf 103916265447589) (lf 1117004870861127756) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269854716052) (lf 17046683726) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 13503584176538181550126) (lf 9372080995515052818484) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 954862087049461892) (lf 3309935) (lf 8560226073697495678984) (lf 954862087049461892)) (node (lf 1548467) (lf 94569274638352) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 7822203200455068467230) (lf 2056413) (lf 2056413)) (node (lf 69827109511283) (lf 9298113888429124780108) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 15033680028) (lf 11677319203) (lf 9076536757075279380502) (lf 15033680028)) (node (lf 1630403) (lf 139646433083408) (lf 1630403) (lf 1630403)) (node (lf 15101272273) (lf 963870387090407478) (lf 15101272273) (lf 15101272273)) (node (lf 9187586568371679461560) (lf 1098963530357309448) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 4764917767) (lf 3375389) (lf 1130537656955863062) (lf 4764917767)) (node (lf 1062952877763674276) (lf 954857684640227372) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100948774286038799349235726) (lf 13423247412) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16712016041) (lf 7084369475098456277038) (lf 16712016041) (lf 16712016041))) (node (node (lf 81605370723237347941498886) (lf 3162451) (lf 1130522267685158992) (lf 81605370723237347941498886)) (node (lf 31339772796951) (lf 1117009263874179139) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804250415315) (lf 6715326497336932417564) (lf 135804250415315) (lf 135804250415315)) (node (lf 15906709713) (lf 1144014369366589494) (lf 15906709713) (lf 15906709713))) (node (node (lf 118209782145171) (lf 3506553) (lf 8707691942095406694412) (lf 118209782145171)) (node (lf 4362575901) (lf 918828887084204048) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 1144024267119116318) (lf 6510321693) (lf 6510321693)) (node (lf 136905775440087) (lf 1135043453861691470) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 125906229469349) (lf 639011) (lf 8781587017975575740452) (lf 125906229469349)) (node (lf 127008023060679) (lf 112160655638556) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892581) (lf 138551888248956) (lf 1892581) (lf 1892581)) (node (lf 16980549869) (lf 891797947766325260) (lf 16980549869) (lf 16980549869))))) (node (node (node (node (lf 90119) (lf 17114800321) (lf 1130504671069667342) (lf 90119)) (node (lf 15503646855) (lf 109964250284060) (lf 9076861034940148318264) (lf 15503646855)) (node (lf 1044953874296258696) (lf 136350046027806) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7852564517) (lf 1117015864165466208) (lf 7852564517) (lf 7852564517))) (node (node (lf 92368171745412) (lf 3211569) (lf 138001057873976) (lf 92368171745412)) (node (lf 167130062766124) (lf 1008913530995081268) (lf 167130062766124) (lf 167130062766124)) (node (lf 14295916691) (lf 112163071557696) (lf 14295916691) (lf 14295916691)) (node (lf 13429720636300764741676) (lf 9150548926545760272430) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1204243) (lf 3539291) (lf 1130537662458789992) (lf 1204243)) (node (lf 35737953558581) (lf 13690830864) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526963769431) (lf 9150449837458353291292) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727597867093) (lf 9298113881832055013440) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1286173) (lf 1597456) (lf 8560117990604973473806) (lf 1286173)) (node (lf 4228309039) (lf 1135006070465789968) (lf 4228309039) (lf 4228309039)) (node (lf 8523620447) (lf 9372080983420424912926) (lf 8523620447) (lf 8523620447)) (node (lf 66528440295513) (lf 138003205521435) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1204363) (lf 3260675) (lf 1130485979774369812) (lf 1204363)) (node (lf 1044936279962452104) (lf 1116999920575774750) (lf 9003056057440805912656) (lf 1044936279962452104)) (node (lf 59929625468997) (lf 17047027838) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040927463) (lf 9371765739143089799212) (lf 16040927463) (lf 16040927463))) (node (node (lf 1155085) (lf 3350935) (lf 138002668585028) (lf 1155085)) (node (lf 64324987412517) (lf 116561655914580) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632900) (lf 13690847308) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104127393965) (lf 954873084245606452) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10182981059645083369476) (lf 3211625) (lf 6789032397843495747592) (lf 10182981059645083369476)) (node (lf 1116998273120780468) (lf 1144000075715018768) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1117012018962530504) (lf 9298275991627431346204) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 136905641074869) (lf 1144030867007455316) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10551960982613777399822) (lf 138546787147792) (lf 9003056021156922195982) (lf 10551960982613777399822)) (node (lf 4362592313) (lf 1144019866924613648) (lf 4362592313) (lf 4362592313)) (node (lf 53332555800657) (lf 963865989043896366) (lf 53332555800657) (lf 53332555800657)) (node (lf 16712130745) (lf 137997836648456) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 10000343173) (lf 3195149) (lf 1130504671606538262) (lf 10000343173)) (node (lf 7315234853) (lf 123158389915744) (lf 7315234853) (lf 7315234853)) (node (lf 52232238784583) (lf 105564793733166) (lf 52232238784583) (lf 52232238784583)) (node (lf 16712016103) (lf 9371909854331165917228) (lf 16712016103) (lf 16712016103))) (node (node (lf 774704907278172292) (lf 3260743) (lf 1130517868967493702) (lf 774704907278172292)) (node (lf 134702591025301) (lf 116553870327875) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232775721031) (lf 138552693194836) (lf 52232775721031) (lf 52232775721031)) (node (lf 16040911023) (lf 9150449851752004452406) (lf 16040911023) (lf 16040911023))) (node (node (lf 47830836371475) (lf 3424627) (lf 7969633027961332547596) (lf 47830836371475)) (node (lf 1564851) (lf 105564391079952) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 7822230222052832739358) (lf 2056415) (lf 2056415)) (node (lf 69826975260759) (lf 9371909871923351961676) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 15033958556) (lf 13087703092) (lf 7969930271034297679894) (lf 15033958556)) (node (lf 46734412128261) (lf 1144037459110920208) (lf 46734412128261) (lf 46734412128261)) (node (lf 876645) (lf 109964049055808) (lf 876645) (lf 876645)) (node (lf 2072827) (lf 698136016963354636) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13355786375) (lf 3522845) (lf 891802896575283236) (lf 13355786375)) (node (lf 1062952877763625100) (lf 1135014320024813612) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750412365) (lf 117659824472116) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449976939) (lf 8264961095818015064110) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938911367) (lf 3424597) (lf 1130533262801600592) (lf 96217938911367)) (node (lf 65424633258007) (lf 1144030866671910996) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804250415303) (lf 918826693429919772) (lf 135804250415303) (lf 135804250415303)) (node (lf 1990771) (lf 9150593966940080570422) (lf 1990771) (lf 1990771))) (node (node (lf 118209782145159) (lf 3391869) (lf 7969930265536739541004) (lf 118209782145159)) (node (lf 4094009373) (lf 1135001672419213328) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 9298077834343338311710) (lf 8389369933) (lf 8389369933)) (node (lf 140204310421687) (lf 9298167936022699835476) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 125905692565637) (lf 14228676692) (lf 8781713118765142343716) (lf 125905692565637)) (node (lf 1035937878814244998) (lf 123155772080156) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1925351) (lf 1008918477992099916) (lf 1925351) (lf 1925351)) (node (lf 2089087) (lf 972862741059141644) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 286731) (lf 2072825) (lf 891797947900542990) (lf 286731)) (node (lf 126456052383878) (lf 1116999920441557020) (lf 972891874627551300) (lf 126456052383878)) (node (lf 5302231115) (lf 11678318638) (lf 5302231115) (lf 5302231115)) (node (lf 15638241445) (lf 1144050656069271672) (lf 15638241445) (lf 15638241445))) (node (node (lf 109962438189190) (lf 3277107) (lf 1044936279022436408) (lf 109962438189190)) (node (lf 1466419) (lf 1008913531129298998) (lf 1466419) (lf 1466419)) (node (lf 8929188018558074372242) (lf 123158187999296) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104127639757) (lf 9372080992216517935150) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3422740499) (lf 3440993) (lf 1099008061853302892) (lf 3422740499)) (node (lf 1405189058262908980) (lf 15033171984) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1549304248956297300) (lf 1117002669220626460) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 68727329169461) (lf 9372062987713613070400) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478164998020038606860) (lf 107214061027344) (lf 1071934784022282254) (lf 10478164998020038606860)) (node (lf 8523341871) (lf 100060793061392) (lf 8523341871) (lf 8523341871)) (node (lf 6376054815) (lf 918828893258481708) (lf 6376054815) (lf 6376054815)) (node (lf 66528306077753) (lf 138005219033115) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1089541) (lf 3416479) (lf 137998641954836) (lf 1089541)) (node (lf 11745468587) (lf 94569274638371) (lf 9076843038133824847960) (lf 11745468587)) (node (lf 100344827939109294114947084) (lf 105564659515436) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577847527) (lf 954873083708735532) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143965709) (lf 3506497) (lf 138003205521476) (lf 42333143965709)) (node (lf 64324987297813) (lf 139651400097918) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510599237781) (lf 136353133035596) (lf 121510599237781) (lf 121510599237781)) (node (lf 69826438324271) (lf 9298077846437966217268) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 117110136283283) (lf 3342697) (lf 7674485120582419595272) (lf 117110136283283)) (node (lf 516157) (lf 864777994168942608) (lf 516157) (lf 516157)) (node (lf 761939) (lf 109962438361118) (lf 761939) (lf 761939)) (node (lf 134705544077493) (lf 1135043458961997944) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12819095695) (lf 13087506460) (lf 9002839851673342902292) (lf 12819095695)) (node (lf 12953559225) (lf 139651399532560) (lf 12953559225) (lf 12953559225)) (node (lf 1585320401457348688) (lf 109963243749428) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 16712114393) (lf 1130517864806744072) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 11074183301) (lf 3457297) (lf 936833944711200790) (lf 11074183301)) (node (lf 90673421238057828838834188) (lf 138551552704636) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 61028331806735) (lf 116559910174766) (lf 61028331806735) (lf 61028331806735)) (node (lf 136904835915945) (lf 9298276000423524368428) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 918828892453707908) (lf 3457357) (lf 1062958374113345606) (lf 918828892453707908)) (node (lf 134702322458773) (lf 123158389325902) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003847) (lf 138552827412566) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144045712696983726) (lf 1144024268729729078) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10256632915856606773254) (lf 3162487) (lf 6789140486433576091660) (lf 10256632915856606773254)) (node (lf 1466539) (lf 116559507521552) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 7527091324072197799966) (lf 1728667) (lf 1728667)) (node (lf 69826975031351) (lf 1135023662652096590) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1351717) (lf 12885450816) (lf 936838887815807012) (lf 1351717)) (node (lf 11953940565910645915652) (lf 86871887822876) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 876647) (lf 1116998271979421760) (lf 876647) (lf 876647)) (node (lf 2072701) (lf 698140415009931276) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1237127) (lf 3490079) (lf 936838890701586468) (lf 1237127)) (node (lf 11142328850567594852366) (lf 109964250431534) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1513254010252525584) (lf 139650057355316) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 16040943819) (lf 7527136368864564609070) (lf 16040943819) (lf 16040943819))) (node (node (lf 95668115988618) (lf 3424599) (lf 1130538760359821392) (lf 95668115988618)) (node (lf 12819308727) (lf 1135043458626453624) (lf 12819308727) (lf 12819308727)) (node (lf 118211661586583) (lf 8264916049926136627228) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577896691) (lf 9372080996614564446262) (lf 16577896691) (lf 16577896691))) (node (node (lf 963870385950048390) (lf 3506557) (lf 9003056020057410568204) (lf 963870385950048390)) (node (lf 12953559213) (lf 864786790262095888) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 1116979577060179998) (lf 15101305037) (lf 15101305037)) (node (lf 140204310192311) (lf 9150593984532266614870) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1026915284316102788) (lf 15033172035) (lf 7969885253729721565240) (lf 1026915284316102788)) (node (lf 128107132035271) (lf 11275583518) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925315) (lf 117659019165774) (lf 1925315) (lf 1925315)) (node (lf 14093884496544902529086) (lf 1062934733606715404) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2040033) (lf 1130522263255973902) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 878297595452440606) (lf 1108015258624950340) (lf 15637749925)) (node (lf 1053954476615417994) (lf 1638568) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1099008067021611172) (lf 9371729710346070769708) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 2885804043) (lf 3178809) (lf 1071957876786708536) (lf 2885804043)) (node (lf 12148170899) (lf 105558351306816) (lf 12148170899) (lf 12148170899)) (node (lf 46734814781461) (lf 13691846732) (lf 46734814781461) (lf 46734814781461)) (node (lf 15906676941) (lf 9150404814656219037748) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161191059) (lf 3539297) (lf 1108015258960576620) (lf 14161191059)) (node (lf 136901614297269) (lf 774704900767711248) (lf 136901614297269) (lf 136901614297269)) (node (lf 123709622509769) (lf 9371864809538799108124) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905641320629) (lf 1117004871196672076) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12684861581) (lf 112155286855696) (lf 7969930266636251168782) (lf 12684861581)) (node (lf 12953575583) (lf 1135007169977434128) (lf 12953575583) (lf 12953575583)) (node (lf 15101321431) (lf 1116987276863143980) (lf 15101321431) (lf 15101321431)) (node (lf 13872496543863466033208) (lf 698139315229851656) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 1044920335634071572) (lf 4630585349)) (node (lf 15772016811) (lf 13423370408) (lf 9076861061328427384936) (lf 15772016811)) (node (lf 130306960629901) (lf 116559775957036) (lf 130306960629901) (lf 130306960629901)) (node (lf 2023655) (lf 918828887218683948) (lf 2023655) (lf 2023655))) (node (node (lf 81000834017446539126980612) (lf 3195205) (lf 138004547862596) (lf 81000834017446539126980612)) (node (lf 134702591025331) (lf 954875284275494988) (lf 134702591025331) (lf 134702591025331)) (node (lf 990910679573217428) (lf 14362001486) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 13503584176538450182222) (lf 8265105214304626065460) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 117110136283269) (lf 3162479) (lf 7969822176946659196936) (lf 117110136283269)) (node (lf 516123) (lf 1008893184392282128) (lf 516123) (lf 516123)) (node (lf 104576584825608356753915930) (lf 774706002561171486) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9150688575524852891828) (lf 1117004865827618892) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 15100797085) (lf 1376323) (lf 9076897043945958047764) (lf 15100797085)) (node (lf 565315) (lf 1135019264605519888) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 1008905283852566580) (lf 1843423) (lf 1843423)) (node (lf 136905641107641) (lf 1062934733338279944) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1543577607) (lf 3162391) (lf 1130531059885998102) (lf 1543577607)) (node (lf 103915460010125) (lf 109962706051116) (lf 103915460010125) (lf 103915460010125)) (node (lf 61029271330887) (lf 138550143057966) (lf 61029271330887) (lf 61029271330887)) (node (lf 15638241449) (lf 7084360467899201519662) (lf 15638241449) (lf 15638241449))) (node (node (lf 43432789811215) (lf 3457359) (lf 1130538759688732742) (lf 43432789811215)) (node (lf 9002839869819446395028) (lf 138551552344142) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151174) (lf 139653010145376) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1958121) (lf 9150503894947532996662) (lf 1958121) (lf 1958121))) (node (node (lf 10256777044239291965446) (lf 3342711) (lf 9076536751577721241612) (lf 10256777044239291965446)) (node (lf 2056347) (lf 138549740404752) (lf 2056347) (lf 2056347)) (node (lf 1810525) (lf 9150404802561591132190) (lf 1810525) (lf 1810525)) (node (lf 113039213249465437307715638) (lf 1144031961552699470) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 99517413531813) (lf 1638595) (lf 9076689887159191650340) (lf 99517413531813)) (node (lf 12027736550504854511682) (lf 98966515908636) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 876611) (lf 116561655693396) (lf 876611) (lf 876611)) (node (lf 14020088513050675347516) (lf 828747552983023628) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1188959098322862084) (lf 3227941) (lf 1130531060825522212) (lf 1188959098322862084)) (node (lf 12819226767) (lf 1008913530592428078) (lf 12819226767) (lf 12819226767)) (node (lf 15101206733) (lf 12214452278) (lf 15101206733) (lf 15101206733)) (node (lf 1941613) (lf 9371810776238875213870) (lf 1941613) (lf 1941613))) (node (node (lf 1140973581) (lf 3277145) (lf 1130533263338471512) (lf 1140973581)) (node (lf 12282388631) (lf 10603446288) (lf 12282388631) (lf 12282388631)) (node (lf 8191327264458147414166) (lf 6641611578635998052380) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880243) (lf 918839882334961728) (lf 16577880243) (lf 16577880243))) (node (node (lf 237595) (lf 3408255) (lf 7674512145478718750734) (lf 237595)) (node (lf 12684992669) (lf 1135002771930857488) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 9298113863140357341214) (lf 14832803997) (lf 14832803997)) (node (lf 9372063017957968232630) (lf 9372063005305799114848) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 11745435783) (lf 16644595832) (lf 9002947957855609290808) (lf 11745435783)) (node (lf 128106595147913) (lf 100066161770526) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315726437) (lf 963886879764824148) (lf 7315726437) (lf 7315726437)) (node (lf 17114718431) (lf 1098963530625744908) (lf 17114718431) (lf 17114718431)))))) (node (node (node (node (node (lf 155653) (lf 17114833121) (lf 698140415144149006) (lf 155653)) (node (lf 12282355847) (lf 17047249022) (lf 9076770962947600744504) (lf 12282355847)) (node (lf 1044953874766045382) (lf 116558836432926) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7315693637) (lf 1008923975550238806) (lf 7315693637) (lf 7315693637))) (node (node (lf 145136608681988) (lf 3391789) (lf 1130537657895387172) (lf 145136608681988)) (node (lf 3154485265) (lf 864790088998453300) (lf 3154485265) (lf 3154485265)) (node (lf 102158438002440724053245970) (lf 138550679928886) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68726792233005) (lf 9150539919346505515054) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5435957261) (lf 3440987) (lf 1130533264412213352) (lf 5435957261)) (node (lf 16577388695) (lf 12214255632) (lf 16577388695) (lf 16577388695)) (node (lf 1777753) (lf 900818891990007836) (lf 1777753) (lf 1777753)) (node (lf 68727329415253) (lf 1135012667535769664) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1302683) (lf 13087604771) (lf 9076536752677232869390) (lf 1302683)) (node (lf 4362592303) (lf 98961281417232) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 9371954882630858309662) (lf 1826911) (lf 1826911)) (node (lf 66528440393833) (lf 138001057775643) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1138823) (lf 3187075) (lf 1071941932995690510) (lf 1138823)) (node (lf 128105521160357) (lf 954870333990141982) (lf 8781623070961850581072) (lf 128105521160357)) (node (lf 59928820162629) (lf 15033761888) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986864231) (lf 7896026213243641315372) (lf 7986864231) (lf 7986864231))) (node (node (lf 13624270987) (lf 3391803) (lf 108862053597252) (lf 13624270987)) (node (lf 1089971177462849682) (lf 112163609403468) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 64327403610133) (lf 16644636792) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104127590605) (lf 9150449850652492824628) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46731190509587) (lf 3309923) (lf 1130538762373087342) (lf 46731190509587)) (node (lf 136901614280873) (lf 954848888546885648) (lf 136901614280873) (lf 136901614280873)) (node (lf 136904298930377) (lf 9150593952646429409308) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104933028021) (lf 139651399532622) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1302559) (lf 117660831105040) (lf 9002983963562884136974) (lf 1302559)) (node (lf 17114325167) (lf 954868679756480528) (lf 17114325167) (lf 17114325167)) (node (lf 1144037465621446814) (lf 864786797241565230) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 136905775554745) (lf 828747552714588168) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 4630683653) (lf 3260681) (lf 1130537656821645332) (lf 4630683653)) (node (lf 7315234859) (lf 116561320149076) (lf 7315234859) (lf 7315234859)) (node (lf 1062970472097464460) (lf 139649520484396) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1621361843598311524) (lf 9371900847131911159852) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 112710479093893) (lf 3162439) (lf 135250333057092) (lf 112710479093893)) (node (lf 103916265447573) (lf 1135019269370642508) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 117661971955796) (lf 1761367) (lf 1761367)) (node (lf 17114718443) (lf 7527136373262611120182) (lf 17114718443) (lf 17114718443))) (node (node (lf 7822230220957683957892) (lf 3342703) (lf 9076861008551869251592) (lf 7822230220957683957892)) (node (lf 1548459) (lf 95668786282512) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 9150368773764572102686) (lf 1810587) (lf 1810587)) (node (lf 69827109511255) (lf 8265105227498765598796) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 123158188507292) (lf 11677491246) (lf 9002839852772854530070) (lf 123158188507292)) (node (lf 1663171) (lf 1117009263874179088) (lf 1663171) (lf 1663171)) (node (lf 1843417) (lf 1008906383364194358) (lf 1843417) (lf 1843417)) (node (lf 2056315) (lf 1130537656016338952) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9597689991) (lf 3391773) (lf 1130504672546062372) (lf 9597689991)) (node (lf 1062944631225090188) (lf 963877534184423468) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644900102929465358) (lf 112162266251316) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15638012073) (lf 7527091332868290822190) (lf 15638012073) (lf 15638012073))) (node (node (lf 81605370723245044590043146) (lf 3293523) (lf 1044949473161969744) (lf 81605370723245044590043146)) (node (lf 65424767508531) (lf 1135023662652096579) (lf 65424767508531) (lf 65424767508531)) (node (lf 119311441748119) (lf 9150296715071022415900) (lf 119311441748119) (lf 119311441748119)) (node (lf 1941713) (lf 9150539923744552026166) (lf 1941713) (lf 1941713))) (node (node (lf 100615985488007) (lf 3187075) (lf 9002839847275296391180) (lf 100615985488007)) (node (lf 8389140541) (lf 94563234840592) (lf 8389140541) (lf 8389140541)) (node (lf 6241820749) (lf 918821190637289502) (lf 6241820749) (lf 6241820749)) (node (lf 136905775440055) (lf 1144052852273938510) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 125905424130181) (lf 639043) (lf 9002947946860493013028) (lf 125905424130181)) (node (lf 118210990497927) (lf 10469621788) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925349) (lf 139651399876734) (lf 1925349) (lf 1925349)) (node (lf 16980549853) (lf 1130512367516958732) (lf 16980549853) (lf 16980549853))))) (node (node (node (node (lf 155655) (lf 2089185) (lf 85221681168398) (lf 155655)) (node (lf 100067236446342) (lf 918841536836894748) (lf 9003083065844430651448) (lf 100067236446342)) (node (lf 8560262142083443769480) (lf 138549069316126) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 6778560549) (lf 1135030262674980960) (lf 6778560549) (lf 6778560549))) (node (node (lf 109960357789828) (lf 3244337) (lf 1130512370469748792) (lf 109960357789828)) (node (lf 167128854790160) (lf 918834384642531382) (lf 167128854790160) (lf 167128854790160)) (node (lf 16309215443) (lf 12885540928) (lf 16309215443) (lf 16309215443)) (node (lf 16980484331) (lf 9371909855430677545006) (lf 16980484331) (lf 16980484331))) (node (node (lf 1543675923) (lf 3318163) (lf 1130538761970434152) (lf 1543675923)) (node (lf 66524279136309) (lf 638992) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769429) (lf 9298023790048298139676) (lf 66526963769429) (lf 66526963769429)) (node (lf 68727597867061) (lf 9150548936441364922432) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10478020865789331144716) (lf 107212987154448) (lf 9002839848374808018958) (lf 10478020865789331144716)) (node (lf 4228309023) (lf 864791188308672528) (lf 4228309023) (lf 4228309023)) (node (lf 6510338079) (lf 783720904437121068) (lf 6510338079) (lf 6510338079)) (node (lf 66528440295481) (lf 138004279394331) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1597579) (lf 3285391) (lf 1130493676355878932) (lf 1597579)) (node (lf 1400875) (lf 1134993975838007326) (lf 9076843033735778336848) (lf 1400875)) (node (lf 59928551661581) (lf 95669054717996) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577798375) (lf 864785691690139692) (lf 16577798375) (lf 16577798375))) (node (node (lf 24740957888523) (lf 3375425) (lf 118753161936923) (lf 24740957888523)) (node (lf 31339638464533) (lf 123158725681248) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762089264516544363790356) (lf 116561923440716) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9298226494919463764140) (lf 1135017069340753972) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10182981059645553156100) (lf 3228009) (lf 7674476113383164837896) (lf 10182981059645553156100)) (node (lf 1116994424628740264) (lf 783713199668314128) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1117015867454570696) (lf 9372062967922403770396) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139104664461525) (lf 1008923977697722454) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10671546511) (lf 138551552344080) (lf 9076842997451894620174) (lf 10671546511)) (node (lf 4362575929) (lf 117661166649360) (lf 4362575929) (lf 4362575929)) (node (lf 12986944728738600517712) (lf 1008901985317683246) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136905775456473) (lf 891797947497889800) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 11074084997) (lf 3244301) (lf 85222218039318) (lf 11074084997)) (node (lf 4094009357) (lf 136350717116451) (lf 4094009357) (lf 4094009357)) (node (lf 61028331806791) (lf 13423198254) (lf 61028331806791) (lf 61028331806791)) (node (lf 15638257865) (lf 9150593961442522431532) (lf 15638257865) (lf 15638257865))) (node (node (lf 918820095354028164) (lf 3293511) (lf 1130522267014070342) (lf 918820095354028164)) (node (lf 103915996881045) (lf 116561319460942) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426915254343) (lf 139652204838996) (lf 65426915254343) (lf 65426915254343)) (node (lf 17114718383) (lf 9298023804341949300790) (lf 17114718383) (lf 17114718383))) (node (node (lf 47830836371463) (lf 3178869) (lf 8781289767206029213708) (lf 47830836371463)) (node (lf 1564843) (lf 13423149072) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 9150395795362336374814) (lf 1826971) (lf 1826971)) (node (lf 69826975260727) (lf 9150593979034708475980) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 303139) (lf 12214362166) (lf 9076734915458884042774) (lf 303139)) (node (lf 11953940565911115702338) (lf 1135043453861691408) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 942181) (lf 954868685393788992) (lf 942181) (lf 942181)) (node (lf 2089211) (lf 1130481581190922252) (lf 2089211) (lf 2089211)))) (node (node (node (lf 10134610055) (lf 3359007) (lf 1130512369127571492) (lf 10134610055)) (node (lf 1433647) (lf 1144021519279570988) (lf 1433647) (lf 1433647)) (node (lf 44535523155985) (lf 123157382692916) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040960235) (lf 9150404811357684154414) (lf 16040960235) (lf 16040960235))) (node (node (lf 783713206178758790) (lf 3539285) (lf 1071971070926241872) (lf 783713206178758790)) (node (lf 11437512784544570728498) (lf 1135024766928781398) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 119311441649815) (lf 1008898685977493532) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986913395) (lf 9298167919530025418806) (lf 7986913395) (lf 7986913395))) (node (node (lf 819742003734659206) (lf 3416479) (lf 8707800028486463782924) (lf 819742003734659206)) (node (lf 8389107757) (lf 1144008871808172048) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 9371864810638310735902) (lf 6241755165) (lf 6241755165)) (node (lf 135805995245751) (lf 9298276022413756923988) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 125906229436549) (lf 14362001475) (lf 9076861023945032040484) (lf 125906229436549)) (node (lf 8486466154191170060422) (lf 136349911810076) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990887) (lf 1117004869049188428) (lf 1990887) (lf 1990887)) (node (lf 69826975227999) (lf 1130522263121756172) (lf 69826975227999) (lf 69826975227999))))) (node (node (node (node (lf 548875) (lf 2072801) (lf 1130512367651176462) (lf 548875)) (node (lf 126456052433030) (lf 1135014318951071772) (lf 1098992666072973380) (lf 126456052433030)) (node (lf 15772262603) (lf 12080971828) (lf 15772262603) (lf 15772262603)) (node (lf 16443613413) (lf 7527055302971760164908) (lf 16443613413) (lf 16443613413))) (node (node (lf 109962438189188) (lf 3391797) (lf 1130531062167699512) (lf 109962438189188)) (node (lf 3691421747) (lf 1135014320695902262) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 136352327729216) (lf 1744981) (lf 1744981)) (node (lf 139104127639725) (lf 7527091336166825705524) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5570224147) (lf 3473761) (lf 1130537662727225452) (lf 5570224147)) (node (lf 1405189058732695606) (lf 16643981328) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 123709622509781) (lf 1135017067730141212) (lf 123709622509781) (lf 123709622509781)) (node (lf 112434676557187077582389332) (lf 9372081002112122585152) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10537312397) (lf 107214463729680) (lf 1098956382189158414) (lf 10537312397)) (node (lf 8523341855) (lf 954863182198259728) (lf 8523341855) (lf 8523341855)) (node (lf 8523604047) (lf 94569274916908) (lf 8523604047) (lf 8523604047)) (node (lf 66528305946681) (lf 698134917183275016) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 872488965) (lf 3449251) (lf 1130512368053829652) (lf 872488965)) (node (lf 11611234443) (lf 107213927809068) (lf 9003074076237361938520) (lf 11611234443)) (node (lf 114912724082829) (lf 13423181868) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911047) (lf 1117002670294368300) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217707533) (lf 3522881) (lf 127553751547972) (lf 42334217707533)) (node (lf 93091568025198314593337380) (lf 112155421147203) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771093) (lf 138552156323916) (lf 134704738771093) (lf 134704738771093)) (node (lf 69826438291535) (lf 1116991671688085556) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 99516339626117) (lf 3195245) (lf 7969633025762309292040) (lf 99516339626117)) (node (lf 499763) (lf 918821190502694928) (lf 499763) (lf 499763)) (node (lf 761931) (lf 918826693564137502) (lf 761931) (lf 761931)) (node (lf 9298276040563618513108) (lf 1144052857240010876) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14966579343) (lf 10603749406) (lf 9002983966861419020308) (lf 14966579343)) (node (lf 1581245) (lf 112155421147152) (lf 1581245) (lf 1581245)) (node (lf 1585320401457315920) (lf 918833291304992820) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 16712114361) (lf 1130522262853320712) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 738671712145571973) (lf 3195157) (lf 1130517865746268182) (lf 738671712145571973)) (node (lf 95119232770189) (lf 139649252048931) (lf 95119232770189) (lf 95119232770189)) (node (lf 61028197556295) (lf 117659421818926) (lf 61028197556295) (lf 61028197556295)) (node (lf 128108608430249) (lf 9372062976718496792620) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1171471) (lf 3490125) (lf 1130533262130511942) (lf 1171471)) (node (lf 6936804533563976614036) (lf 136347495546947) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426781003799) (lf 139652339056726) (lf 65426781003799) (lf 65426781003799)) (node (lf 16040960233) (lf 918834384776822838) (lf 16040960233) (lf 16040960233))) (node (node (lf 10256777031044682629126) (lf 3252619) (lf 7305649320498383061004) (lf 10256777031044682629126)) (node (lf 2056371) (lf 117659019165712) (lf 2056371) (lf 2056371)) (node (lf 2056395) (lf 819741998834958366) (lf 2056395) (lf 2056395)) (node (lf 113039213253971786519593014) (lf 1144030862041055310) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 10773348923200854310916) (lf 13087801408) (lf 7674737337554715590692) (lf 10773348923200854310916)) (node (lf 1630279) (lf 11275567132) (lf 1630279) (lf 1630279)) (node (lf 843843) (lf 1144019869743693888) (lf 843843) (lf 843843)) (node (lf 68727329366109) (lf 1130485979237498892) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13355901063) (lf 3522847) (lf 1130517866685792292) (lf 13355901063)) (node (lf 11745452175) (lf 918841538044854318) (lf 11745452175) (lf 11745452175)) (node (lf 1513262256791060496) (lf 105565330604086) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 16040943787) (lf 7822284274044454305838) (lf 16040943787) (lf 16040943787))) (node (node (lf 95668115988614) (lf 3490135) (lf 1044953871208480856) (lf 95668115988614)) (node (lf 12416639127) (lf 1144052852273938499) (lf 12416639127) (lf 12416639127)) (node (lf 135804653068487) (lf 9150359765465805717532) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443662547) (lf 109964048318528) (lf 16443662547) (lf 16443662547))) (node (node (lf 963870386419851398) (lf 3539325) (lf 9076842996352382992396) (lf 963870386419851398)) (node (lf 12685058221) (lf 109962840096784) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 1134993975838097438) (lf 15101304989) (lf 15101304989)) (node (lf 135805189939383) (lf 9298167937122211463254) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1026919682362613892) (lf 15033983072) (lf 9002902921859335503928) (lf 1026919682362613892)) (node (lf 114912455614601) (lf 94568603549726) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990851) (lf 123156577386574) (lf 1990851) (lf 1990851)) (node (lf 14093884496544902398014) (lf 1130533258238197772) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1106053) (lf 2040001) (lf 1044920335231418382) (lf 1106053)) (node (lf 12416524425) (lf 878300893987373086) (lf 7969930297422576746566) (lf 12416524425)) (node (lf 1679437) (lf 13691584588) (lf 1679437) (lf 1679437)) (node (lf 1892455) (lf 7527082324569524437036) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 3211577) (lf 1130534360702631992) (lf 9597722763)) (node (lf 16308936883) (lf 954868679756505152) (lf 16308936883) (lf 16308936883)) (node (lf 64327135158293) (lf 1638478) (lf 64327135158293) (lf 64327135158293)) (node (lf 15906676909) (lf 9297978767246163886132) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013723795) (lf 3162467) (lf 1130538762238869612) (lf 12013723795)) (node (lf 106115288719529) (lf 783712100156669968) (lf 106115288719529) (lf 106115288719529)) (node (lf 136903762043081) (lf 1134992876326469660) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104664576213) (lf 1135019269706186828) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14832345229) (lf 112163272884240) (lf 8560226076996030562318) (lf 14832345229)) (node (lf 12819292335) (lf 1144014369366392848) (lf 12819292335) (lf 12819292335)) (node (lf 15101321375) (lf 1135001675372658732) (lf 15101321375) (lf 15101321375)) (node (lf 13872496542763149099064) (lf 1130484879457419272) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1130531059751780372) (lf 1409392645)) (node (lf 1053937981860438154) (lf 112161460944931) (lf 9076897090125446414440) (lf 1053937981860438154)) (node (lf 1062970472298815690) (lf 117659287601196) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1892551) (lf 9371864818334892130348) (lf 1892551) (lf 1892551))) (node (node (lf 95118293049483) (lf 3227973) (lf 130852286480452) (lf 95118293049483)) (node (lf 99517816152213) (lf 1008918473160097859) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406036) (lf 15033172046) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13503584176538450182190) (lf 9150593965840568942644) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 810733704834072708) (lf 3211631) (lf 9002839845076273135624) (lf 810733704834072708)) (node (lf 1007679) (lf 1116979577059786768) (lf 1007679) (lf 1007679)) (node (lf 1827037) (lf 7895981169550786134046) (lf 1827037) (lf 1827037)) (node (lf 9298262528114529304756) (lf 1135019264605536332) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 15101075615) (lf 1597608) (lf 7305649325995941199894) (lf 15101075615)) (node (lf 581699) (lf 117653516173328) (lf 581699) (lf 581699)) (node (lf 15101305049) (lf 1144013272673927220) (lf 15101305049) (lf 15101305049)) (node (lf 16712016089) (lf 1130533257969762312) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 4764803079) (lf 3277079) (lf 1062934734277804054) (lf 4764803079)) (node (lf 130304812884133) (lf 109964250415148) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232104501263) (lf 139649654702126) (lf 52232104501263) (lf 52232104501263)) (node (lf 136904835899593) (lf 7896017207143898185774) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 43433863553039) (lf 3178833) (lf 972891874627551259) (lf 43433863553039)) (node (lf 9002857884217955877012) (lf 139651063988302) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103366625961301253300994070) (lf 138555109113976) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16040927441) (lf 1008906378532208694) (lf 16040927441) (lf 16040927441))) (node (node (lf 84023517546408279781031942) (lf 3408249) (lf 7674674273965792755724) (lf 84023517546408279781031942)) (node (lf 9224227824150015983770) (lf 139649252048912) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321749) (lf 9297978755151535980574) (lf 6510321749) (lf 6510321749)) (node (lf 136905775538391) (lf 1117015860944044110) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 95119098552453) (lf 13690830883) (lf 7969930278730879074340) (lf 95119098552453)) (node (lf 12027664488512300269574) (lf 100066027552796) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 942147) (lf 117661167321174) (lf 942147) (lf 942147)) (node (lf 14020088513050675216444) (lf 1130504670935449612) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1188959098322862084) (lf 3309861) (lf 1062939682415673380) (lf 1188959098322862084)) (node (lf 16040583343) (lf 1116999921649516590) (lf 16040583343) (lf 16040583343)) (node (lf 15101206729) (lf 116560447045686) (lf 15101206729) (lf 15101206729)) (node (lf 68726792478797) (lf 7822338317239982850094) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1140973577) (lf 3293529) (lf 1130534362850115672) (lf 1140973577)) (node (lf 16577388723) (lf 1376272) (lf 16577388723) (lf 16577388723)) (node (lf 9076798002144061571222) (lf 8264925057125391384604) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16309182643) (lf 7822338327135587500096) (lf 16309182643) (lf 16309182643))) (node (node (lf 253979) (lf 3441023) (lf 7305586271203111387150) (lf 253979)) (node (lf 16980091053) (lf 1144009971319816208) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 8265105202209998159902) (lf 16980353229) (lf 16980353229)) (node (lf 9150697582724241866934) (lf 9372081019704308629600) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 15503581353) (lf 16912449603) (lf 9076734934150581715000) (lf 15503581353)) (node (lf 128107668971721) (lf 105563719991326) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852597349) (lf 1008922876038611028) (lf 7852597349) (lf 7852597349)) (node (lf 17114718399) (lf 1130537656284774412) (lf 17114718399) (lf 17114718399)))))) (node (node (node (node (node (lf 286725) (lf 17114833089) (lf 738675560569667598) (lf 286725)) (node (lf 15503646895) (lf 878296495806578716) (lf 9003056044246666379320) (lf 15503646895)) (node (lf 972891882211819656) (lf 117658348077086) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7315693605) (lf 1117010366607327318) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261111943) (lf 3457325) (lf 1130538757407031332) (lf 110512261111943)) (node (lf 4362461201) (lf 918833285130903604) (lf 4362461201) (lf 4362461201)) (node (lf 14430150867) (lf 139650191573046) (lf 14430150867) (lf 14430150867)) (node (lf 13429788191944845590604) (lf 9298113871936450363438) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 5435957257) (lf 3473755) (lf 1071984265065775208) (lf 5435957257)) (node (lf 9076653869361651925142) (lf 12885426192) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 8264961085922410414108) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329415221) (lf 1144019866924728384) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1269907) (lf 116561319460899) (lf 7674674275065304383502) (lf 1269907)) (node (lf 4362592287) (lf 954862082686615568) (lf 4362592287) (lf 4362592287)) (node (lf 6510338135) (lf 9298275992726942973982) (lf 6510338135) (lf 6510338135)) (node (lf 66528440393817) (lf 16844881947) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 1204359) (lf 3195139) (lf 1130534357884059662) (lf 1204359)) (node (lf 128104447385737) (lf 1008913529518686238) (lf 9002983999846767853648) (lf 128104447385737)) (node (lf 44535388872717) (lf 16644374648) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927751) (lf 8264961094718503436332) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624500363) (lf 3506491) (lf 138001997414468) (lf 13624500363)) (node (lf 1482805) (lf 13422411843) (lf 1482805) (lf 1482805)) (node (lf 51132995510293) (lf 16913072252) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104127590573) (lf 9298023803242437673012) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46732801187861) (lf 3342691) (lf 1130538762775740532) (lf 46732801187861)) (node (lf 136902151184553) (lf 1116978477548142608) (lf 136902151184553) (lf 136902151184553)) (node (lf 1008925627905638600) (lf 9298167905236374257692) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 136905641205973) (lf 1117009269243183188) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10551960965571011592206) (lf 123158389325840) (lf 9076770939857856561166) (lf 10551960965571011592206)) (node (lf 17114325151) (lf 1116998268757737488) (lf 17114325151) (lf 17114325151)) (node (lf 1843297) (lf 109962841096238) (lf 1843297) (lf 1843297)) (node (lf 16712130793) (lf 1130504670667014152) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 4630814725) (lf 3293449) (lf 1130538756333289492) (lf 4630814725)) (node (lf 4094009381) (lf 117660831776854) (lf 4094009381) (lf 4094009381)) (node (lf 1062970472298815628) (lf 98967723868206) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 197920146923622) (lf 9150548925446248644652) (lf 197920146923622) (lf 197920146923622))) (node (node (lf 112711552835717) (lf 3211591) (lf 138005219033156) (lf 112711552835717)) (node (lf 101716973625493) (lf 1144026463994478659) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106587207) (lf 123159530176596) (lf 48934106587207) (lf 48934106587207)) (node (lf 16040943791) (lf 864791189248278582) (lf 16040943791) (lf 16040943791))) (node (node (lf 954862087519248516) (lf 3482023) (lf 6789041407241773760524) (lf 954862087519248516)) (node (lf 1548443) (lf 98967321214992) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 9297942726354516951070) (lf 1827027) (lf 1827027)) (node (lf 69827109511223) (lf 9150548943038434689100) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 123158188507292) (lf 13087653934) (lf 936831191234412566) (lf 123158188507292)) (node (lf 1728707) (lf 1135023662652096528) (lf 1728707) (lf 1728707)) (node (lf 1843409) (lf 1116992774421282870) (lf 1843409) (lf 1843409)) (node (lf 1024123) (lf 1107970729612066824) (lf 1024123) (lf 1024123)))) (node (node (node (lf 10134560903) (lf 3473693) (lf 90170355908644) (lf 10134560903)) (node (lf 1062952877763674252) (lf 1008913530458210348) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100949364644900102929432590) (lf 12080234548) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150634525732254580904) (lf 7822239238048180518958) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 81605370723245044590043142) (lf 3342675) (lf 1130531063778312272) (lf 81605370723245044590043142)) (node (lf 34638441930775) (lf 1135023667417153620) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610110881991) (lf 774711505353801756) (lf 122610110881991) (lf 122610110881991)) (node (lf 1908945) (lf 9298113876334496874550) (lf 1908945) (lf 1908945))) (node (node (lf 118208171532423) (lf 3219847) (lf 9076626823570268815372) (lf 118208171532423)) (node (lf 4094074909) (lf 1008900880973791248) (lf 4094074909) (lf 4094074909)) (node (lf 8389369941) (lf 7822338308443889827870) (lf 8389369941) (lf 8389369941)) (node (lf 136905775308983) (lf 9150548947436481200212) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 99517413499013) (lf 1597518) (lf 9076734923155465437220) (lf 99517413499013)) (node (lf 127008023044231) (lf 116558702215196) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990885) (lf 954875282463555660) (lf 1990885) (lf 1990885)) (node (lf 16980549821) (lf 936833944040112140) (lf 16980549821) (lf 16980549821))))) (node (node (node (node (lf 548871) (lf 2089153) (lf 137998239301646) (lf 548871)) (node (lf 126456052433064) (lf 107212853329948) (lf 9076897063737167347768) (lf 126456052433064)) (node (lf 1044953874766045320) (lf 139648580960286) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 15906709733) (lf 1144037461929738336) (lf 15906709733) (lf 15906709733))) (node (node (lf 900812293645844612) (lf 3309873) (lf 1130517868027969592) (lf 900812293645844612)) (node (lf 167130062766096) (lf 100060793167926) (lf 167130062766096) (lf 167130062766096)) (node (lf 14430134419) (lf 116561118134336) (lf 14430134419) (lf 14430134419)) (node (lf 15906726093) (lf 9150593962542034059310) (lf 15906726093) (lf 15906726093))) (node (node (lf 3422724115) (lf 3375457) (lf 1071986464089030764) (lf 3422724115)) (node (lf 66524816023607) (lf 14227767312) (lf 66524816023607) (lf 66524816023607)) (node (lf 1549304248486510676) (lf 918844285615964188) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 66528305913909) (lf 9371909865326282195008) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10478164980977407000588) (lf 13087604752) (lf 9076626824669780443150) (lf 10478164980977407000588)) (node (lf 8523341879) (lf 109963377033232) (lf 8523341879) (lf 8523341879)) (node (lf 6376054863) (lf 864785697729937452) (lf 6376054863) (lf 6376054863)) (node (lf 66528440164409) (lf 127553751703656) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 1597587) (lf 3326211) (lf 1130504671472320532) (lf 1597587)) (node (lf 3154485291) (lf 1135014319085289502) (lf 9076861048134287851600) (lf 3154485291)) (node (lf 100344827939109294114947140) (lf 98967589650476) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257863) (lf 918844286689706028) (lf 15638257863) (lf 15638257863))) (node (node (lf 42333143932939) (lf 3408193) (lf 118757658394692) (lf 42333143932939)) (node (lf 64325255864357) (lf 136352865214584) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632852) (lf 117661435084876) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1957999) (lf 918833285265195060) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626131) (lf 3260777) (lf 7969624018563054534664) (lf 99516339626131)) (node (lf 1116998273120780456) (lf 810734797835190288) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1117015867454554312) (lf 9372080982320913285148) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 139104664461493) (lf 1135024767264325718) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12819095703) (lf 139651063988240) (lf 9076861011850404134926) (lf 12819095703)) (node (lf 1441187619047702584) (lf 136352864600080) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 1116988376374771758) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136905775325369) (lf 1130512367248523272) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 10000375941) (lf 3162383) (lf 137998776172566) (lf 10000375941)) (node (lf 7315234829) (lf 136352529449080) (lf 7315234829) (lf 7315234829)) (node (lf 44535523106831) (lf 112161863598126) (lf 44535523106831) (lf 44535523106831)) (node (lf 15638257833) (lf 9298167914032467279916) (lf 15638257833) (lf 15638257833))) (node (node (lf 918828891447050372) (lf 3342663) (lf 1044943975603830854) (lf 918828891447050372)) (node (lf 134702859460773) (lf 117653516173379) (lf 134702859460773) (lf 134702859460773)) (node (lf 48934106488855) (lf 123159664394326) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203773485231) (lf 9371810780636921724982) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 47832447049751) (lf 3195253) (lf 9002650696090946486284) (lf 47832447049751)) (node (lf 1564827) (lf 112161460944912) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 9371756724247253647390) (lf 1728715) (lf 1728715)) (node (lf 69826975162455) (lf 9372081008709192351820) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 352291) (lf 13087719478) (lf 9076861016248450646038) (lf 352291)) (node (lf 11953868503918561476612) (lf 1144050653250650128) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 827459) (lf 963875884648546368) (lf 827459) (lf 827459)) (node (lf 2056435) (lf 698139315498287116) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1171591) (lf 3408159) (lf 936838887815544859) (lf 1171591)) (node (lf 7449600047) (lf 810743593928343587) (lf 7449600047) (lf 7449600047)) (node (lf 53331750412305) (lf 136351522422836) (lf 53331750412305) (lf 53331750412305)) (node (lf 15906726091) (lf 9297978763947629002798) (lf 15906726091) (lf 15906726091))) (node (node (lf 86871016292486) (lf 3359063) (lf 1130534362313244752) (lf 86871016292486)) (node (lf 93696104730989123407855638) (lf 1135030264486920288) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415255) (lf 6715389547731715719196) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852679251) (lf 9371954895824997842998) (lf 7852679251) (lf 7852679251))) (node (node (lf 963857191810515078) (lf 3441021) (lf 8560262104693537964044) (lf 963857191810515078)) (node (lf 8389107741) (lf 810743593928343568) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 954849988058923038) (lf 8389369885) (lf 8389369885)) (node (lf 140204310323415) (lf 9372062998708729348180) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 810742502202318980) (lf 14362894422) (lf 1098979471933341752) (lf 810742502202318980)) (node (lf 1035945575395639430) (lf 138548935098396) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892547) (lf 1135019267558703180) (lf 1892547) (lf 1892547)) (node (lf 69826975227967) (lf 1044920335097200652) (lf 69826975227967) (lf 69826975227967))))) (node (node (node (node (lf 286739) (lf 2072769) (lf 936833944174329870) (lf 286739)) (node (lf 12416524453) (lf 1144021518205829148) (lf 1107999865461932100) (lf 12416524453)) (node (lf 13758980235) (lf 12215189558) (lf 13758980235) (lf 13758980235)) (node (lf 15906676901) (lf 7822203208151649861676) (lf 15906676901) (lf 15906676901))) (node (node (lf 1138699) (lf 3359031) (lf 1062950677531951160) (lf 1138699)) (node (lf 92487031301390908245950482) (lf 109964250579008) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48933972369477) (lf 138551351017536) (lf 48933972369477) (lf 48933972369477)) (node (lf 130307900154029) (lf 819754093462863924) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10134659219) (lf 3490145) (lf 1108015258624950299) (lf 10134659219)) (node (lf 106115288719541) (lf 16912449552) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441764553) (lf 7822338307344378200092) (lf 119311441764553) (lf 119311441764553)) (node (lf 112434528969722038816768052) (lf 112163608445004) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12684861589) (lf 107214597963792) (lf 7969885230639977381902) (lf 12684861589)) (node (lf 12953575607) (lf 1008906378532012048) (lf 12953575607) (lf 12953575607)) (node (lf 6375989279) (lf 954857690277511212) (lf 6375989279) (lf 6375989279)) (node (lf 66527500640313) (lf 1130480481410842632) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1130517865612050452) (lf 1409359877)) (node (lf 15772000427) (lf 107214464679988) (lf 9076861052532334362712) (lf 15772000427)) (node (lf 130305886871693) (lf 112161729380396) (lf 130305886871693) (lf 130305886871693)) (node (lf 1958119) (lf 1135017068803883052) (lf 1958119) (lf 1958119))) (node (node (lf 42333143932933) (lf 3547567) (lf 138004279394372) (lf 42333143932933)) (node (lf 101716973740197) (lf 112163272900684) (lf 101716973740197) (lf 101716973740197)) (node (lf 134705007206549) (lf 139651667968076) (lf 134705007206549) (lf 134705007206549)) (node (lf 69826438291503) (lf 1135006070466002996) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117108525670533) (lf 3244397) (lf 7674584199774221926408) (lf 117108525670533)) (node (lf 499739) (lf 86866653331472) (lf 499739) (lf 499739)) (node (lf 778323) (lf 1008898686111711262) (lf 778323) (lf 778323)) (node (lf 9298276040563618513076) (lf 954875276826361932) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8191210140077751713934) (lf 13087522846) (lf 9003056024455457079316) (lf 8191210140077751713934)) (node (lf 1581241) (lf 954875276826345488) (lf 1581241) (lf 1581241)) (node (lf 1585320401323098192) (lf 98967321428020) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 136905641238745) (lf 1044920334828765192) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1105927) (lf 3277077) (lf 1130522263792844822) (lf 1105927)) (node (lf 130303739125925) (lf 139651064332414) (lf 130303739125925) (lf 130303739125925)) (node (lf 43435743043599) (lf 123156980039726) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712016101) (lf 9372080991117006307372) (lf 16712016101) (lf 16712016101))) (node (node (lf 17043571204107) (lf 3359055) (lf 1130534361642156102) (lf 17043571204107)) (node (lf 9002857885867424759972) (lf 136352529055822) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65427317907527) (lf 136354475212896) (lf 65427317907527) (lf 65427317907527)) (node (lf 1958125) (lf 7896125297933001785398) (lf 1958125) (lf 1958125))) (node (node (lf 10256777044239291965458) (lf 3277175) (lf 7674584201973245181964) (lf 10256777044239291965458)) (node (lf 1400987) (lf 123156577386512) (lf 1400987) (lf 1400987)) (node (lf 1663131) (lf 7822239229252087496734) (lf 1663131) (lf 1663131)) (node (lf 113039213253971786519461942) (lf 1008923970718318670) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 10773348927598900822020) (lf 1638435) (lf 7969885242734605287460) (lf 10773348927598900822020)) (node (lf 47834057990151) (lf 94568469331996) (lf 47834057990151) (lf 47834057990151)) (node (lf 843811) (lf 112163609182284) (lf 843811) (lf 843811)) (node (lf 68727329366077) (lf 738675560435449868) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1630343) (lf 3178789) (lf 1130522264732368932) (lf 1630343)) (node (lf 16040452267) (lf 95662746656814) (lf 16040452267) (lf 16040452267)) (node (lf 123709085556937) (lf 13423263798) (lf 123709085556937) (lf 123709085556937)) (node (lf 15772246187) (lf 9150449847353957941294) (lf 15772246187) (lf 15772246187))) (node (node (lf 783713206178758790) (lf 3178841) (lf 1130531064315183192) (lf 783713206178758790)) (node (lf 16577405111) (lf 1144052856904466556) (lf 16577405111) (lf 16577405111)) (node (lf 135804116066455) (lf 9297933718055750565916) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662515) (lf 954873085050912832) (lf 16443662515) (lf 16443662515))) (node (node (lf 7896026205551422750854) (lf 3359103) (lf 8781713105571002810380) (lf 7896026205551422750854)) (node (lf 12685058205) (lf 95662746484752) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 1144001175227056158) (lf 14832804045) (lf 14832804045)) (node (lf 9372063017957968363734) (lf 9371954913417183887446) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1026919682631049348) (lf 16643981347) (lf 7969930289725995352120) (lf 1026919682631049348)) (node (lf 128107668906183) (lf 95668115193886) (lf 128107668906183) (lf 128107668906183)) (node (lf 1089999768121016514) (lf 136350717116494) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 14093884496544365527102) (lf 1071941932861472780) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1138821) (lf 1843393) (lf 1130531059349127182) (lf 1138821)) (node (lf 15637881001) (lf 878301993499017246) (lf 9076734941847163109446) (lf 15637881001)) (node (lf 59928820162635) (lf 1376334) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449944167) (lf 9297969755648862617644) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476770955) (lf 3277113) (lf 1130537659237564472) (lf 11476770955)) (node (lf 12282388627) (lf 1116998268757762112) (lf 12282388627) (lf 12282388627)) (node (lf 51133264076869) (lf 14228717652) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980484301) (lf 7527136372163099492404) (lf 16980484301) (lf 16980484301))) (node (node (lf 14161207443) (lf 3195235) (lf 1099009161364930670) (lf 14161207443)) (node (lf 136901614297257) (lf 819740897712504848) (lf 136901614297257) (lf 136901614297257)) (node (lf 123709622493385) (lf 1144000075715428380) (lf 123709622493385) (lf 123709622493385)) (node (lf 139104664576181) (lf 116561655005262) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 103914386137229) (lf 13086867472) (lf 8781587005880947834894) (lf 103914386137229)) (node (lf 12819292319) (lf 109964048203792) (lf 12819292319) (lf 12819292319)) (node (lf 17114587351) (lf 1144008874627416108) (lf 17114587351) (lf 17114587351)) (node (lf 16712130805) (lf 1130485978969063432) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 2483134469) (lf 3178761) (lf 1062934734143586324) (lf 2483134469)) (node (lf 1417261) (lf 112163273637964) (lf 9076870070726705397868) (lf 1417261)) (node (lf 990906280989769868) (lf 123156845821996) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1908841) (lf 1008900880974069804) (lf 1908841) (lf 1908841))) (node (node (lf 112710479093899) (lf 3260741) (lf 138004682096708) (lf 112710479093899)) (node (lf 134702322573477) (lf 1008918479804039244) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098997070630109332) (lf 16643981390) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 13503516619794991923246) (lf 9298167918430513791028) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 954848892909928580) (lf 3244399) (lf 9076626821371245559816) (lf 954848892909928580)) (node (lf 94905178124558540946620442) (lf 1134993975837704208) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810643) (lf 6641611579735509680158) (lf 1810643) (lf 1810643)) (node (lf 9298276040562678857908) (lf 1144026463994495052) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 15101075613) (lf 11543273516) (lf 7674584207470803320854) (lf 15101075613)) (node (lf 614467) (lf 136347495546896) (lf 614467) (lf 614467)) (node (lf 1843421) (lf 109963377967158) (lf 1843421) (lf 1843421)) (node (lf 16712016057) (lf 1071941932593037320) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1543626759) (lf 3293463) (lf 1130533258909286422) (lf 1543626759)) (node (lf 130303739076749) (lf 918841537910636588) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028197523471) (lf 100067638165556) (lf 61028197523471) (lf 61028197523471)) (node (lf 136904835899561) (lf 9150395804158429397038) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 43432789794827) (lf 3211601) (lf 972891879123910736) (lf 43432789794827)) (node (lf 9002857885867424645268) (lf 1008922871206674499) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151126) (lf 139654620758136) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1958097) (lf 1116992771199713334) (lf 1958097) (lf 1958097))) (node (node (lf 100615985488019) (lf 3424633) (lf 7969822179145682452492) (lf 100615985488019)) (node (lf 4362575925) (lf 819749693805658128) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 9371765731446508404766) (lf 6510321741) (lf 6510321741)) (node (lf 136905775538359) (lf 1135030259721961550) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 125905692598437) (lf 13690830915) (lf 8560226089090658467876) (lf 125905692598437)) (node (lf 12027736546106338197510) (lf 105563585773596) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 548899) (lf 123158725460064) (lf 548899) (lf 548899)) (node (lf 14020088513050138345532) (lf 85221546950668) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1188959098322862084) (lf 3326245) (lf 1130533259848810532) (lf 1188959098322862084)) (node (lf 16040452239) (lf 1135014320159031342) (lf 16040452239) (lf 16040452239)) (node (lf 123159329734856) (lf 117659958689846) (lf 123159329734856) (lf 123159329734856)) (node (lf 68726792478765) (lf 8265060175009817395246) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5435957263) (lf 3342681) (lf 1130537661385048152) (lf 5435957263)) (node (lf 135801968418967) (lf 11543085072) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076770979996205891734) (lf 9150368772665060474908) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9224480056519836713138) (lf 9150503900445091135552) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 221203) (lf 3473791) (lf 7969669057857863204878) (lf 221203)) (node (lf 16980091037) (lf 819754091852234768) (lf 16980091037) (lf 16980091037)) (node (lf 14832738461) (lf 9298122870339612098590) (lf 14832738461) (lf 14832738461)) (node (lf 9372063017957162926262) (lf 9372081032898448162936) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12282306695) (lf 16913031292) (lf 8560262128882793775160) (lf 12282306695)) (node (lf 119311039013001) (lf 13423067166) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047258181) (lf 1117009267095699540) (lf 7047258181) (lf 7047258181)) (node (lf 9408965512754617893054) (lf 1107962482066153484) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 548869) (lf 2089209) (lf 1130493675953225742) (lf 548869)) (node (lf 15503581319) (lf 878297595318222876) (lf 9076843020541638803512) (lf 15503581319)) (node (lf 1044949476249747592) (lf 123155906297886) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7852564549) (lf 1144031964371599446) (lf 7852564549) (lf 7852564549))) (node (node (lf 110512261111941) (lf 3457327) (lf 101165472186424) (lf 110512261111941)) (node (lf 4362444817) (lf 107214463942708) (lf 4362444817) (lf 4362444817)) (node (lf 16309199059) (lf 13423345728) (lf 16309199059) (lf 16309199059)) (node (lf 13429788191944845590572) (lf 8265105211006091182126) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10035389073414974177288) (lf 3490139) (lf 1130534363923857512) (lf 10035389073414974177288)) (node (lf 1515577) (lf 1638416) (lf 1515577) (lf 1515577)) (node (lf 66526426882133) (lf 9297978754052024352796) (lf 66526426882133) (lf 66526426882133)) (node (lf 64329148440629) (lf 9150539929242110165056) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1269899) (lf 548880) (lf 7969822180245194080270) (lf 1269899)) (node (lf 8523358271) (lf 1116991671687872528) (lf 8523358271) (lf 8523358271)) (node (lf 6510338127) (lf 9372062969021915398174) (lf 6510338127) (lf 6510338127)) (node (lf 66528440393785) (lf 138002668584987) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 1597575) (lf 3219847) (lf 1130537656418992142) (lf 1597575)) (node (lf 128105521160329) (lf 1116979577060089886) (lf 9076770976141740277840) (lf 128105521160329)) (node (lf 59928820162573) (lf 16912810108) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986798663) (lf 9297978762848117375020) (lf 7986798663) (lf 7986798663))) (node (node (lf 7453250302387237781643) (lf 3522875) (lf 114359611818052) (lf 7453250302387237781643)) (node (lf 31339638579237) (lf 13423370318) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 17047289982) (lf 64327135043605) (lf 64327135043605)) (node (lf 130307497500845) (lf 9371810779537410097204) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10182836931262867980292) (lf 3178857) (lf 5239505895649074839560) (lf 10182836931262867980292)) (node (lf 864792845495992488) (lf 1134992876326060048) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1117015867454570708) (lf 9371954881531346681884) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 136905641205941) (lf 1135023667752697940) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10551960982613777399830) (lf 136352529055760) (lf 8781695092272004923406) (lf 10551960982613777399830)) (node (lf 1581121) (lf 1135012667535654928) (lf 1581121) (lf 1581121)) (node (lf 53332690018385) (lf 954858789789138990) (lf 53332690018385) (lf 53332690018385)) (node (lf 16712130777) (lf 85221278515208) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 9463472261) (lf 3326217) (lf 1130493676490096662) (lf 9463472261)) (node (lf 3020201997) (lf 123156577386531) (lf 3020201997) (lf 3020201997)) (node (lf 61028331806795) (lf 100067235512366) (lf 61028331806795) (lf 61028331806795)) (node (lf 197920146923620) (lf 9298122878036193493036) (lf 197920146923620) (lf 197920146923620))) (node (node (lf 112711552966797) (lf 3227975) (lf 936857584546742342) (lf 112711552966797)) (node (lf 134702591025317) (lf 1144026468625399884) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106587159) (lf 136353669906516) (lf 48934106587159) (lf 48934106587159)) (node (lf 17114718439) (lf 7896071254737473241142) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237015) (lf 3391859) (lf 7674485122781442850828) (lf 1237015)) (node (lf 2056381) (lf 100066832859152) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 810734799580200990) (lf 1827019) (lf 1827019)) (node (lf 66528440148023) (lf 9298122895628379537484) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15033958558) (lf 12080144436) (lf 7674737329858134196246) (lf 15033958558)) (node (lf 55531042086981) (lf 1117015860944044048) (lf 55531042086981) (lf 55531042086981)) (node (lf 843877) (lf 1144014372185554998) (lf 843877) (lf 843877)) (node (lf 1040507) (lf 1130538755527983112) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1122439) (lf 3490077) (lf 137999715696676) (lf 1122439)) (node (lf 8707709974640019669132) (lf 1116999921515298860) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1712209) (lf 116560312827956) (lf 1712209) (lf 1712209)) (node (lf 1925227) (lf 7896026214343152943150) (lf 1925227) (lf 1925227))) (node (node (lf 96217938911371) (lf 3391829) (lf 1062963871671484496) (lf 96217938911371)) (node (lf 65424767508503) (lf 1144030862041055299) (lf 65424767508503) (lf 65424767508503)) (node (lf 122610110881943) (lf 109962438344732) (lf 122610110881943) (lf 122610110881943)) (node (lf 130857723298000) (lf 8265105215404137693238) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 118209782210711) (lf 3375485) (lf 8707754992490189996044) (lf 118209782210711)) (node (lf 8389107765) (lf 1116987273641295888) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 9150503881753393463326) (lf 6241820701) (lf 6241820701)) (node (lf 140204310421719) (lf 9150593983432754987092) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 125906229502117) (lf 14227767363) (lf 9076770951952484466724) (lf 125906229502117)) (node (lf 963880284776317062) (lf 117658213859356) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876163) (lf 963882481718313036) (lf 1876163) (lf 1876163)) (node (lf 9335178535360133824700) (lf 1130517865075179532) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 155659) (lf 17114603713) (lf 891790796242771982) (lf 155659)) (node (lf 126455515512966) (lf 954870333855924252) (lf 936857579513495620) (lf 126455515512966)) (node (lf 1663051) (lf 11544100908) (lf 1663051) (lf 1663051)) (node (lf 16443580645) (lf 1135043456814514296) (lf 16443580645) (lf 16443580645))) (node (node (lf 900812293645844612) (lf 3195187) (lf 1130522266074546232) (lf 900812293645844612)) (node (lf 167130062749712) (lf 107214598160438) (lf 167130062749712) (lf 167130062749712)) (node (lf 16309182611) (lf 117660629778496) (lf 16309182611) (lf 16309182611)) (node (lf 15906726061) (lf 9298276001523035996206) (lf 15906726061) (lf 15906726061))) (node (node (lf 5570207763) (lf 3408225) (lf 1130534364192292972) (lf 5570207763)) (node (lf 66524816023605) (lf 14362001424) (lf 66524816023605) (lf 66524816023605)) (node (lf 1549304248956297302) (lf 954873082634993692) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 68727329300533) (lf 9298276011418640646208) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10478164998020038606868) (lf 107213926793232) (lf 936826793187901454) (lf 10478164998020038606868)) (node (lf 4228243487) (lf 918834384642424848) (lf 4228243487) (lf 4228243487)) (node (lf 8523604055) (lf 109962706878508) (lf 8523604055) (lf 8523604055)) (node (lf 66528306077785) (lf 138005084799003) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 873778601320824964) (lf 3350935) (lf 85222083821588) (lf 873778601320824964)) (node (lf 90068884478223274941366282) (lf 1144021518340046878) (lf 9003056061838852423768) (lf 90068884478223274941366282)) (node (lf 100344237589254090412032012) (lf 100067101294636) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1908967) (lf 109962706141228) (lf 1908967) (lf 1908967))) (node (node (lf 24740957921293) (lf 3440961) (lf 118755510911044) (lf 24740957921293)) (node (lf 64325255864341) (lf 138551888470140) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311307530389) (lf 123158993305676) (lf 119311307530389) (lf 119311307530389)) (node (lf 69826438324303) (lf 9150503893848021368884) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 117108525670547) (lf 3309929) (lf 6789041405042750504968) (lf 117108525670547)) (node (lf 1116998273120764072) (lf 819741997224149008) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 778333) (lf 774711505488019486) (lf 778333) (lf 778333)) (node (lf 139104664330421) (lf 1144031966519083094) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14966579351) (lf 10469531676) (lf 7674584206371291693076) (lf 14966579351)) (node (lf 1581247) (lf 138551887888400) (lf 1581247) (lf 1581247)) (node (lf 1585320401457348696) (lf 1144009974139043886) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16712114409) (lf 936833943771676680) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 11074117765) (lf 3244303) (lf 1130512368188047382) (lf 11074117765)) (node (lf 59926403915789) (lf 138549740404771) (lf 59926403915789) (lf 59926403915789)) (node (lf 61029271347279) (lf 11677581358) (lf 61029271347279) (lf 61029271347279)) (node (lf 136904835915977) (lf 9371954890327439704108) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 918828892453707914) (lf 3391821) (lf 1130531063107223622) (lf 918828892453707914)) (node (lf 134702859460757) (lf 117660831105102) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254295) (lf 136353804124246) (lf 65426915254295) (lf 65426915254295)) (node (lf 140203773452463) (lf 954873084379824182) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47832446984199) (lf 3228021) (lf 8707538819708075819020) (lf 47832446984199)) (node (lf 2056383) (lf 11274928144) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 900819991635869726) (lf 2056403) (lf 2056403)) (node (lf 69826975162423) (lf 1117009263874179150) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 417827) (lf 12885426211) (lf 7674674287159932289060) (lf 417827)) (node (lf 11953940561512599404548) (lf 1144052852273938448) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 827427) (lf 1008911880922333248) (lf 827427) (lf 827427)) (node (lf 2056427) (lf 1130484879725854732) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13355835527) (lf 3473695) (lf 936838892849070116) (lf 13355835527)) (node (lf 7449468943) (lf 878300895061114926) (lf 7449468943) (lf 7449468943)) (node (lf 53331750395921) (lf 138550545711156) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906726059) (lf 9371765740242601426990) (lf 15906726059) (lf 15906726059))) (node (node (lf 95667109314694) (lf 3408215) (lf 1130537660848177232) (lf 95667109314694)) (node (lf 12416639155) (lf 1135043453861691459) (lf 12416639155) (lf 12416639155)) (node (lf 135804116164807) (lf 7822194192156302082076) (lf 135804116164807) (lf 135804116164807)) (node (lf 111830139851395719213236274) (lf 9298276005921082507318) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 963870386419851410) (lf 3473789) (lf 9002983962463372509196) (lf 963870386419851410)) (node (lf 12953559221) (lf 819750793317302288) (lf 12953559221) (lf 12953559221)) (node (lf 15101305045) (lf 1008893184392675358) (lf 15101305045) (lf 15101305045)) (node (lf 140204310323383) (lf 9372081013107238862932) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1026919682631073957) (lf 15033172003) (lf 1107986671322300472) (lf 1026919682631073957)) (node (lf 119311039013063) (lf 139648446742556) (lf 119311039013063) (lf 119311039013063)) (node (lf 1990891) (lf 1144026466813460556) (lf 1990891) (lf 1990891)) (node (lf 14093884496544902529118) (lf 1130531059214909452) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 548883) (lf 16980385985) (lf 1130517865209397262) (lf 548883)) (node (lf 11342749833) (lf 878296495940796446) (lf 1098997064119550020) (lf 11342749833)) (node (lf 15772246155) (lf 12886278208) (lf 15772246155) (lf 15772246155)) (node (lf 16443547813) (lf 8264925065921484406828) (lf 16443547813) (lf 16443547813))) (node (node (lf 1006739467) (lf 3424567) (lf 1130533261190987832) (lf 1006739467)) (node (lf 12282405043) (lf 918839882200670272) (lf 12282405043) (lf 12282405043)) (node (lf 64327135158341) (lf 139650862661696) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980484325) (lf 7822239241346715402292) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013707411) (lf 3514795) (lf 1108015261108060268) (lf 12013707411)) (node (lf 101717107974313) (lf 17046683664) (lf 101717107974313) (lf 101717107974313)) (node (lf 136903762043093) (lf 9298077833243826683932) (lf 136903762043093) (lf 136903762043093)) (node (lf 136905641320661) (lf 954875284611039308) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14832345237) (lf 13423370256) (lf 9076689875064563744782) (lf 14832345237)) (node (lf 12953575599) (lf 1116992771199516688) (lf 12953575599) (lf 12953575599)) (node (lf 8523603999) (lf 1008900885806055468) (lf 8523603999) (lf 8523603999)) (node (lf 13872496543863466164312) (lf 1130481580922486792) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 1130522263658627092) (lf 2483101701)) (node (lf 11745452171) (lf 13423149091) (lf 9076897081329353392216) (lf 11745452171)) (node (lf 121510062301325) (lf 11543363628) (lf 121510062301325) (lf 121510062301325)) (node (lf 16577781959) (lf 1144024268058640428) (lf 16577781959) (lf 16577781959))) (node (node (lf 42334217805837) (lf 3178821) (lf 129752774836292) (lf 42334217805837)) (node (lf 101716973740181) (lf 954875276826345539) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269854716114) (lf 14227767374) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69826438094895) (lf 8265096207105371308084) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117110136348821) (lf 3309933) (lf 7674674271766769500168) (lf 117110136348821)) (node (lf 1007677) (lf 954849988058529808) (lf 1007677) (lf 1007677)) (node (lf 778315) (lf 1144006674933071902) (lf 778315) (lf 778315)) (node (lf 9298276040563618382004) (lf 963882476215320652) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12953313437) (lf 1376291) (lf 9076861015148939018260) (lf 12953313437)) (node (lf 1597507) (lf 1117004865827602448) (lf 1597507) (lf 1597507)) (node (lf 15101321433) (lf 954862088324022324) (lf 15101321433) (lf 15101321433)) (node (lf 136905641238713) (lf 1130531058946473992) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1006706695) (lf 3326229) (lf 1044920335768289302) (lf 1006706695)) (node (lf 130303739125901) (lf 878297596391964716) (lf 130303739125901) (lf 130303739125901)) (node (lf 61028197556239) (lf 136351119769646) (lf 61028197556239) (lf 61028197556239)) (node (lf 15638241481) (lf 6715425586424339398702) (lf 15638241481) (lf 15638241481))) (node (node (lf 25840603766799) (lf 3408207) (lf 1130537660177088582) (lf 25840603766799)) (node (lf 9002857885867424759956) (lf 138546787237955) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 138553498501216) (lf 65426780905495) (lf 65426780905495)) (node (lf 16040960209) (lf 8265060179407863906358) (lf 16040960209) (lf 16040960209))) (node (node (lf 10256777044238822162438) (lf 3309943) (lf 8781388846397831544844) (lf 10256777044238822162438)) (node (lf 2056363) (lf 136350717116432) (lf 2056363) (lf 2056363)) (node (lf 9224371956932425629850) (lf 8264961087021922041886) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 113038991888536552793096246) (lf 1117010363385823310) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 88255274414894044026257412) (lf 1638467) (lf 8707755005684329529380) (lf 88255274414894044026257412)) (node (lf 56630151012359) (lf 95667980976156) (lf 56630151012359) (lf 56630151012359)) (node (lf 942187) (lf 13423149134) (lf 942187) (lf 942187)) (node (lf 14020088513050675347548) (lf 1130493675819008012) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1122313) (lf 3195173) (lf 1044925283906158628) (lf 1122313)) (node (lf 131403384971407) (lf 107214061289518) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027432137) (lf 112162400469046) (lf 14027432137) (lf 14027432137)) (node (lf 9224444023324234301610) (lf 9298023799943902789678) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9346855575561) (lf 3211609) (lf 1062968269717995608) (lf 9346855575561)) (node (lf 135802102669463) (lf 10469212176) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571270) (lf 9371720694350722990108) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880275) (lf 963880284305670208) (lf 16577880275) (lf 16577880275))) (node (node (lf 1269787) (lf 3383707) (lf 9076861010750892507148) (lf 1269787)) (node (lf 16980091061) (lf 1116988373152940048) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 9150539910550412492830) (lf 16980353237) (lf 16980353237)) (node (lf 9372063017957968363702) (lf 9298276029010826690656) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12282355881) (lf 16643981379) (lf 8560226100085774745656) (lf 12282355881)) (node (lf 119310502125705) (lf 98966650126366) (lf 119310502125705) (lf 119310502125705)) (node (lf 1876069) (lf 139649252048974) (lf 1876069) (lf 1876069)) (node (lf 17114783983) (lf 1130534357749841932) (lf 17114783983) (lf 17114783983))))) (node (node (node (node (lf 1204357) (lf 1144052860462039232) (lf 1062934733740933134) (lf 1204357)) (node (lf 15637749897) (lf 918841536971112478) (lf 9076861042636729712710) (lf 15637749897)) (node (lf 59928551710789) (lf 14228455508) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986815079) (lf 7084369473998944649260) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624254603) (lf 3309881) (lf 1130538758749208632) (lf 13624254603)) (node (lf 16308953267) (lf 112163608428579) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610181) (lf 14362935382) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980484269) (lf 864790089736650804) (lf 16980484269) (lf 16980484269))) (node (node (lf 7748434236364146507923) (lf 3228003) (lf 1130537662861443182) (lf 7748434236364146507923)) (node (lf 106115288703145) (lf 109961631989776) (lf 106115288703145) (lf 106115288703145)) (node (lf 136904298930389) (lf 9298113862040845713436) (lf 136904298930389) (lf 136904298930389)) (node (lf 134706483601589) (lf 136352864600142) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 121506572181645) (lf 116553870237712) (lf 9002947934765865107470) (lf 121506572181645)) (node (lf 17114325175) (lf 918839882200645648) (lf 17114325175) (lf 17114325175)) (node (lf 14967038111) (lf 810743601713020974) (lf 14967038111) (lf 14967038111)) (node (lf 136905775554793) (lf 738675560167014408) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 4630618117) (lf 3211529) (lf 1130533258775068692) (lf 4630618117)) (node (lf 3020251173) (lf 11274928163) (lf 9076897092324469669996) (lf 3020251173)) (node (lf 1062963875027697804) (lf 136350985551916) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1621361843598311524) (lf 1135001672419491884) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 112711552835723) (lf 3293509) (lf 134150821412932) (lf 112711552835723)) (node (lf 134702322573461) (lf 1117004865827602499) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269653364884) (lf 16912449614) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13503584176538449985582) (lf 9372062981116543303732) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 954862087519248530) (lf 3285391) (lf 7969930263337716285448) (lf 954862087519248530)) (node (lf 1564861) (lf 1144001175226662928) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 6715398556030482104350) (lf 1810635) (lf 1810635)) (node (lf 2023543) (lf 8265096220299510841420) (lf 2023543) (lf 2023543))) (node (node (lf 12886196380) (lf 13087637548) (lf 7969732112650693017622) (lf 12886196380)) (node (lf 680003) (lf 138546787237904) (lf 680003) (lf 680003)) (node (lf 15101272273) (lf 100066833055798) (lf 15101272273) (lf 15101272273)) (node (lf 16711884985) (lf 1130534357481406472) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 4764852231) (lf 3326231) (lf 1130534358420930582) (lf 4764852231)) (node (lf 846771849111306380) (lf 107213927071788) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100949364644900102929465414) (lf 105565196386356) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16712016073) (lf 9297969756748374245422) (lf 16712016073) (lf 16712016073))) (node (node (lf 43433863667727) (lf 3244369) (lf 972891876976427088) (lf 43433863667727)) (node (lf 1499191) (lf 1008922877850550356) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 139654889193596) (lf 119311441748167) (lf 119311441748167)) (node (lf 1941737) (lf 1135007169977630774) (lf 1941737) (lf 1941737))) (node (node (lf 118208171532435) (lf 3449251) (lf 8560117989505461846028) (lf 118208171532435)) (node (lf 4362575917) (lf 109962705862672) (lf 4362575917) (lf 4362575917)) (node (lf 8389402717) (lf 1117002669354844190) (lf 8389402717) (lf 8389402717)) (node (lf 140204444672215) (lf 1144037459110920270) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 99517145063557) (lf 13691805772) (lf 8707800041680603316260) (lf 99517145063557)) (node (lf 12027736550504384708614) (lf 13423050780) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 106994141370981130044981282) (lf 136352864993400) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 114852565098911132447113276) (lf 137998105083916) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 145136138895364) (lf 3195179) (lf 1071946881670430756) (lf 145136138895364)) (node (lf 1071961176664260750) (lf 1144021519413788718) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 123157516910646) (lf 1728595) (lf 1728595)) (node (lf 59930564993069) (lf 9298077843139431333934) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1140957193) (lf 3359067) (lf 1130538760896692312) (lf 1140957193)) (node (lf 12819292311) (lf 11677319184) (lf 12819292311) (lf 12819292311)) (node (lf 9076798002144061472918) (lf 9297942725255005323292) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007157) (lf 954868679756595264) (lf 2007157) (lf 2007157))) (node (node (lf 221195) (lf 3506559) (lf 9076473702282449567758) (lf 221195)) (node (lf 1564735) (lf 864790088797028368) (lf 1564735) (lf 1564735)) (node (lf 16980353181) (lf 9371909846634584522782) (lf 16980353181) (lf 16980353181)) (node (lf 9372058511608756486326) (lf 137997836312584) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 15503646889) (lf 17046683683) (lf 8781623057767711047736) (lf 15503646889)) (node (lf 128107132035209) (lf 112160789856286) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047258149) (lf 1135023665605214292) (lf 7047258149) (lf 7047258149)) (node (lf 17114833145) (lf 1107970729880502284) (lf 17114833145) (lf 17114833145)))))))
set_option maxRecDepth 524288 in
private def p41597 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24a9cac06f07d10b760ef813905b30b741a082d8a55705ec3e3858907261fcc92781a69c3b01d4955417386c60d741af8e1c82df05cc012816ea727187c2fd86eb0c7e249c4b189510ea51cf608a813a8e6f1cf42f28736910b25bc4a288849e131c2c3868f08a7231884321538f813603229c6c6f10e6948a6059916aa3430e741d08212a31346848c45171a71a48a48b89220a2db45b48ae915f0f1e458a8c4d18723121e3c8c55229a71a47da8d0d1a10f2a1e448d151a1a3421e4c8d451718f2648a28b7c8a9126145b68b8916f0f2245b28b8c7950f2645c20e9c1cb007a093c0e9538da71a48943c891f4a71b1e543c791f8a71704540a05389826e0b5a9c3c09b01d54e1604d80cca7071f2c3e4881e8efb1bc439c47798ef217ac3be53818c72084a9bfc39725894df607782330136099a453c33d116a229a9bdc48d0b3e13da44bc95f112d4de63a3874319094dde31887f70eed4dd613082690466032a9b9c7770eea0c0c27c53718136032a9b7c1870302032a9b6c4870df925364b2894ca6d7026c0765369846600ba9b3d35b010148de02d935c87bb0eec1ee5203a46e1e443c79202a46f48343ca9236a6cb0a5c1ad51fd8f0e1e148fe4b898c6a17d25c2d36517121c245c253658e161c345e2536380fa21de43b936192ca20fa9afc92b1117254c445535d87760f7403e935b9186258c41e5313804a4c4a9acd09d0556410a9abc4a912da23a64af88e8a6ab17d43e686f70aad4d4e1868c8292d315b49a9883192d220c448785aea6a715b43eb495d92da1e64419c83312b94d462af87d6a69f0ee41e7534d92c6230a9a5c1cb03a51f663e287d8a6930194045534784524d160fc808aa6831f349a05343877217f41e753418de6155a99fc2ab0bfe01040ea533d8bfa190a050c231014203aa99dc11502790346208855d085d033e067801d01a14ce62ba843ca66f05ec1c780df03514cd6395871b0be94cce3e387430fdd4cc61b586830fb94cbe48a891711614cb63e485770e421f9a995c1790b5e128c0c7413f827e007c0a248278096185c163822103e5024e049801b0121209600c882710494ca63388418a64701cc99153278b621fd4992c97512194a4e006800125254c8e1e084f50c6e0fb2990c3a30ff94c7e179821d04214c7630e8644a63717fc0e952f187824bc298cc4e907d5226631782109057028413980ea9047226444e88231056254449693178eae172c3215315835605b4989c02901d94bae006800125d54c4614f835aa61f15d4220530d8e521f02915d22b23ea47dc3c491faa4574c34910878d24554c363ca878b244d4c2e27583eca61320ac47c850ca547060495151aba61246ac8d2879523194c2698491a10f16461a984c78d0f1246223fec7cb0ff94c1e49f889ca60b12142ab530389261432980c23104bd4a4600580012521214e4b288529273258c49c5023a04a408c2ab52ffa5f624a245fc90b117d4bf60d5816b005203aa948c1292522143297dc96510ed4be641383ed11ee130c28652f78de21dea97ac3f125e718b497252f189d60fbc1f552ef89423272976c11706b525f602882d1028121f60d5897c905f20bc43e4857905e215a053c187014d4bae2fe8643251a0f42949c50d25260f42974c93f11f14b9e05180eca547155c1a381a090d74a8c43543e787820f9a972c3c107d14b8e1e092d4a5c30af430b86f50e754b7e0ed802e82eb00a40ba52c9a59221aa96ec6ad04fd4b6e139835aa5b3118441a886e907720ec43547d78f8a1f5a4bec0ed005205aa46cc97d11b14b5e3e582130c6a18e43fe52d58c760fa2969c63904214b4608d816aa59f04540b552cd97f606e45ee52cb83120722964c97712194b1e09a812f005d4b16118827ea58715d425c52c187820fb295fc1bb037a2f4295ec3c10c760fb295dc63b04254ae62b8847508794ade118869f04c94ad624284bea56722ec425c953109523564bb88d4a56324fc42a493592a624d2957c6f10e654a469488852a55b259445c52ab8c760842954c90d11db25dc47652a790c6243a41ac83511b1220e4b58882907720ec48685b0a54b495c48752a392ee259a479c91711e54a8641988f0a53f303494ecc97036e2fba94dc8bf121621ea94cc57b08854a5e1b8927aa52b1434949c8b92523259447b528f8c864a3645c896512514a2e0c1818701d94a2638583670fb54a1e11886a703ba0982942c5e10eed4a0e41b8970a50302a433c927aa4ff04e4260527d92ea259a93ac36524e949ee1188264a4f31f241bd86a90fcd03ce3e280f2a4ef007407652758f8a15b438587daa4e749741d65271915a218e4b58862a4df07641b9825e912722b44b58892a4db0f0c1e28556a4d710cc2ab52698a0e12042565267856a4982932c1210dfe12ea931c29724c308c41b9835aa4bf05e42b6818ea4bb495c45648b3861e3182079c56d0fb503c6078802301e520e641c88b29237208c48d85de92fb25144be4887928a221a92dc115005d496624284baa4af25ac4b4525580c603b2929c8ab24a325dc435524f92fe21c648b887092eb25dc4ba524d81520992925c37304c149262ef892712c6246a923c97512ee22aa433c5870b1635c241bc83710cd49162c385b0a48705e42b08361031d49060bd858b070a069a2dac413087516ce2da852f0b65) (q (ReplayFast.packedGroup 6 0x2546023808a90b3010c250810b07a2055c377c8b7002b258c42c4003a3ba000c377801482eb05d4075477d89661df48e8494185ee0cb215bc2c3056e0d6a00ac01523a64fb427f91bd00b2250403f44ff81fe13fc8aa4015802a1e944a853e78cd21a229e0c2c9027d4e7e0c980caa6cf042c0ab4015802a016402b80ff237a46044a49154a4b7013492d5361832606fa98cc62d07824c6298fc5bb096214b200ad3ed00294c661fa939ea3bf06ac076401580fe00548e98941907e4fac4b288b923b625048e850718bda00ba00ac01512a3479402d80fb01fe46048aa89511186258c41e93ed20db016c03f495187764ecc8de894983564daa4a3c8b912ca20fc03f40158dbe00521d9c4ef0aad005600a91d30766476c8e88039128222e44b2883f00fe016499191bc928300e41dc80ff22aa0f3c1e8841b0942227c8d743b3878218ac1fa9318802b477c315805b0766083c10882df060646f400a86e9a7da01fa00ac26b00b60eec315883f108e20f44b288a912c62474466894310b203ec07f918122aa09f48f086690c4a1aec1ef87e909864dac3ba81a30dd2054400a85de913f013407d93c123010ece02d83bb01f603fc8c0915501360ecc8ed91d1007201fc41f896511720f3c1e8841b094246bc0c9804d01950ece8ef862b12821be4839906f0b86227c109827304f20d6c1d981990391250602d889f04264f9c3bb937704d6232c3f491e1121619a431289410d75227e04d81f701dd000e8ee86ef00051f9630186df23bd1df630391e28eab4d6c040430180b6125217dc2fb06020d6a377c6df23be180c8e8467f89860fb225ac965123a177a24ec96312a1020e41f807a810302040008082831b0bd41084159877200e41e84003a3ba1b7c00141118de21f843994003a3ba06348ef93eb23b618b408891cf263e08748de8211041e016416f82f504d602048f2883f108e211441e84cf12ca22a44858963123a22e44a1888d10b2055c00b8015000605643de8c2482b31b648e8828b23c20f3c33f862326ce1aea088d1df0222056470e419d84720d6a0acc62d0cc64b92088d3eb23b60f0416f811102b246f417c82ff23a200e40ce808304db4d8445c419da0e641bc1dc803907a20f3c2508083092610ac8d7884522aa0454485804d113e00bc188809d054a0d6c0ce814282b30b7c9f591db00b2020441f8847108a20f44b288a91216258c45c88fd12b2227c42c831306220a94136849d23ca133c286850f02b2156c2c5838520e21ebc8f186eb0eae1d543119326893b1e7c8f191d1059f00e49e8426d80b2476c8e883b900720f441e7826d0926128421591e5235e4554267804d02ae04240c9814284db00e41e893d10926478c307877c82230b7c9f591db0c5a0f043c0878d0f2647948f1830305f60c0430786f1237a17d402c8081107e211c41e89651152258c48e88b91286216408885d304da055c9f693f084db1bc4839906f021646bc25a92c109de13cc2ab867506b60b3c3f287348223199c8f291e30de2183c316907320de4b0426184ef09e605640ab80150006042c0898111235e12d42ab867123c2005c83885df0dde251c4a4896b12be25e4481849d0d7a1ae413685970fe512d625a87e30e651276838906d0b2a47441e883cf093a107c29c53f18a0e4fc29f5c62d07820fd41f453678e82177a0c6d1dd23a606348ee93eb00b647749f6807d108e22a446683bb26ce1e0441f896511720f7c26185c327e6149a9fac62f263d4fce24993f187a247429b3c7bb26cd4fbe33486baa7db00e48e853679946198c612418da3a6016c8ed818d27da473c317821d04220bd49b353ed8f02016c1dd878d0f2602048f291e3108e18ac37888a9119a4f9c18191bd099a0f7c9f5c62527d31b648f053e787761dec9bb84c323c218941ef5367a3ca4d9c24a418da3be476c8e9862f031a087498f8211237a0bd4266845b89fa30820c6d1d300b6476c8e78081108e22a4466849523ca20f44b18859108a242c44f88fd00ee063422d9181092a47941dd906d099a0f7c1ed850d0a1e18942c3855b23c209f49c082df062605641d4883b035106368e9805b23b6020442388a9119a12548f28077031a116e22d91bca79b064c026933a892b0eec31384cb07bd116e317830304224f343d28bac831b474c02d91db0102211c45488fd119a20fc4b288b9077601dc838906d099a4ecc1ed850d0a1e479422d84550ab647442028039079e4f4424a84a10856478c29c91af22aa1e7c47f819312ee3444430818ca7cb042c0a853e38b86149a9f0c78109da4f7e2e1852aa7bb4ab446253db8bf2190a9ecc4e709c6155a9ebd3d30c854f5632183dd27a74d3449353d18772181c24f83d0a79f127c8f153cd8cc6102a27fc0fb230206ac07d936b230113f627e854509fd4f2e03a92e2a793121427d53c789420f429dbc3b900c2135c9d993b702ad4f1602c8157000601fa9e1c04d2783064c9b853bf8c864ef62fe91d0a77700dc0199154a7730eec1ef8153276f4e6c46453b5899a327a9d9c62709ae0f7a9d8d39100b624bc9d7c07f275b242c42253ab80ca023a9d4c60f0f6a19929d3c04727094e9630787b70cc94e8e02e809700314cfe0e5933ea7431ccc14d8736909f254c427539f89d60faa9cec6f10f461dea9cdc93f10b54e6611393978802) (ReplayFast.packedGroup 6 0x68c48581c1125e06249c8830b024d4bde02180030bfa18841dd83b10c8624a44b288b907a2129c97b5155a35e042c001862107760b7c0ff81f7282e24fc42d815702a2130c8aa80d901aa035c1ee89c1104a23128aad1cf27fe2bfc3d0826f16261ba637491e098c346bc08591cf000618841dd816f13aa31844a8915523a200ec9d185c3283220b48f288a90f42233429584c307bd226600191af0216473c31083bb23a217f402188992832479431c86411252249c4b289631172230c1e883df094e130c97bd1e30f424bdaa0cc2e7276d226600185fd05be07dca0b893f10b622640a85417800618844968640a82b103497242c385ea1eb41964145858606540a253df8f7e4f7aa08c4a9121e239e4b588e6a78f0ee42fe93c6a77f00e403f52d587764b5289ad3410aae047424842798c3e09e24acc5fd0c81250e1dc83d08dd3000c3c0879123c61bc42e4c7f70ee913fe07b807c89e701c418193808763000c3c087910ef61bc48f141118c26044213cc93112b24c5a0b7c4f3226a05bc13c84c30762474c2e491bd09ea000c8f287890c3e0ec48e980750dd222a442384ff01011ba600189310c89172602c86e90006211c45489310b92479430f87890c89172626183b123a601d4001884711524efc95d826b128624c431d85c90d76171c32346bb8c8a000a2e4c0030f021e3c8f186f126ee1ddc8f087e90c3a1aec2e48640a77f2564498800305be0bd48f2861f0f124c5a1d8c0030776188402d83b0a777064c09d53b58bf61e3c9c84279914209e2294c03500fd13ce001816f0a0618f420680030c7a13ca13cc003226a05bc281863d23a6102c294805b000618849da91af006a01fca088847092a22a48f2893104f14ed69da91bd00e2506296ac4cd07bd14a6001816f0a0618f420584f3845230621e7c79d23c505be0b784f30782476ca0d851b25a905be89a91db02de13cc1e791af0a52473c01a84f323b605bc89a941500fe4eec423941723c94eee17a8e1c8a53476c0018c250f221e2c8f191e50de213a431b877b0a520c0c8de4529806a016403f8847115224c49dd852923c94eee1e0863700ea0fb24afc4d90a7223c6478895f12050f3e27991db02de44d400193bb239e506c27484eb23ca46f430f8059283a0f3c9df541d80061e0c8f182c9076a0cbaa0dc8a109e5506608a82f302e1505e45489310a510f3e1e791d0a82b01648de93e385e638729ddc4f323b605bc00193bb09d247943c58c24a7c3027c2ab531fa63e000a9ddd1db02de000c612931f8f22478c25993e2a61701bc9604bab8bfa187432044f389e6476a44fc0ff00f921169d987a723c920ae4098c26831b18e40c644f3800605bc31e84c1880e30621d8d41107bd09e631c82f5273a19042fd91e282df000c31e82290f7e13cc8de807102de0f0431d930a82df000c31e822909e646f489a91d3080e016c001862107760bcc038816f09860f7c4618963107a09e48d7811509ce016c839906f263e4f6493684c100624eec04f802e84f3016c179807120e641bc01a807d01f603fc8c0915503564bf4968882b04f20d6c0cc83b1037d05be0b781ab230203ec5d58bad171a1d1c9f091e4879f00e400185fd077224a44978965121622e442283cf00fa106c07f889f22a9228603a92bc8983000c31083bb27be130c1ef88c512ca22e426088a08eab4a349c844f3a26a016427983c100ea18ec8e8803900fe211c45489310a52479427483ec8a53000c8e885fd0c3e1902279c4f3000618f420344f3a26a000c31e822909e60b7c2948754a2df45bc423452980b2000c1dd862128224ecc1ef91e5098618e49ce91e30bf614a48d78035282701fc3bec847115224c432045298efa14a2a08c8c312c620f4374540f8bf219023bec3bb09261df48e88039128e0f42279c4f30ea94b5603a92d48eab4f2c8e944f380b20eec63a82f5063607dc8f28c8718964ecc1428754876713cc1d9540d908a0a2c485888ca63301cc98c44af895e155a48ec6bd0bbe24ec4b2891ca81715d425d53278b124c9aa04c3a7037d24ce4b28932909b258c426493d92a624f2a03c24d0c0610ac9f3540584d60a2aa01c049011d50060d5816ca7e700748ef48a18b8614b23f2c97711420cf2001c00300ea1f9232ec65d0be94fb625080430251477616f83b506591f968ee87e500054fa6251850ca79f1bc43ba4899834603c23f2c067226a01b48c080fb226a4fb48e9913500da460402a807b108e22a4466809127d113063be93f287d303ec03d40918c4a11741ee4003a3ba000c89a83e90121116e024808a8123000c89a91dd01224fd4001913523ba02449cc845a8123474c8e784c1237a087c0488089080201248ed91d1113246ba260c3bb00c2087c04880890fca100402491db23a246bc26684c091330eec317821105be0c0c8f2862709961e3447b4859a79e14323f2c2df113113063f2885887d30f0431683f907d112f625e853d09814ffe8d791cf23c60b641578b0091ef1284021850d11ee23ec4b2890b1172255c1e885cb0ead23f608584a102ae143442f88a911f931868d791cf23c60b641578c60918f1d9427e445ba3a6476c8de84cd23ba000c89a82270c5e084417a845a909f038442788c6a7fb15342a384f6a7f746bc9fcc04901114fde21593f1849a30d29f5c0470111))) (q (ReplayFast.packedGroup 6 0xfae3e7867687b30f041f543b1878a12420dac18303690bde3e487e681e70db4079419580e21ba20b7c07127e9051603a92ba81ab15ec93c40038006474c06a816f028a01940ca805f23024fcc04441958006474c06a805f230205bc0a28065032a21f4134c16703ee03c20cac16f0006474c06a805f230221540a241558c420eec9eb83d88007000c0a2863b02de0194972400382de05141fb91db032a09e48e78269022a012431d8155000647442fe83c100ca4c8c1f691e50986187c3218823125a0c4449f82a511f24c0c0a0427984364f8a134c16f07ee476c0ca863b000647441e0814500ca46bc25091e125f222e20cac14500061e543c4878f239e47948f184f50c6e0bdc9ce4155800605bc8e885fd07ee476c1e0814500ca41bc83982df0c76387495d821b010e473c1d8932307da4794261861f0c8623c449691af127e045496788f9005e468428682370926127c99d814123c6065415f835a829f4a3c8f0414582de019c8de826900c2474c31d92e5000605148e7816f237a09a402e918100c2474c31d83c10016019c1fb91db23a21e542fe814f07da130c94984930942127c8d791e3009219fc8f2861f104609e418888a9054a217c0a08155005223ea33fd1bd00c2474c0a291cf0f3a21621e7c0670111053e00191bd04d201848e9816f23a217f40a291cf07ee476c3ca82e7029e4794949849f079e2162134c1450cfd098e131834304d105160b78067028a476c47e88f701a923f60b7814523b6019c8de806123a623de31d83f725c9051600191bd11fa01748c0816f0436019c03091d30c76083c839906f1c3a0bbc178827306b60b7c006884523ca133c3c488f723a246bc2fe92930092124c0a248f780061e2430f88f723a123f60b7821b00ce035470e82df108a47948de84cf00061e248e888fd27f523ee0d180ec90b714e419e885b120d19fe00191cf24c6476c8de879502de19fc30f84cf05ce208c13c831111520a9442f936702ae46bc08480490282124c28688f911f624fc485892d12ae4c5a33fd1e5000603548e885fd24c6476c8e788590c761e543ce91e30c8e498c8ed849f00061e540b780d500d20f04496893f11f219fc28651e180864f1a44ec193027600a4064485980061e540b78069162647442fe92db0c3a478444e8859262a23e244ed277113a4c5649f892d0c8d4b6e0018795237a2c4c31e907320de23c499e91af125a24fc44e88f924ee216496d86e70a1a124c24f811123c521663fb93770ef21bc42618858a4ef49dc612526382de498c06a52f787ee01a4969c63325c9498e1fb91dd80d24b8a630c72f103d0ec600187950762476a4dbc1a3038d230e1cd926290b7245c45246bb854a050206ac16f00061aec06a91db0f2a1e248e791e5108b019c10d818c8657188432040d582de035435d87810092474c0018067108a46f442d91cf043606348f2878323a2478c25982c90656050416f8109276d216e06a91dd0d76000c8e986211132000c3c0862107760f7c261931e908b1aec0018c61239e0ec63c591e50c7213b418183b08d77474c35d91db01aa21148de80030c420eec4db4845a3b6474c08a885b02de019c001862107760f7c24a84c323ca0c0c0b846bb81aa474c8ee816f000618841dd8067108a473c10d818d0d7647948de93d72765211696991bd02de019c42291dd000618841dd907320de30943218927125a2c4c4b1893f118622741ef93b323ca49dc96dc63909864e0464087790ef605341d186f918121684406880b036a07240ca92daa5a705bc42291dd000604540338621077630943218927125a2c4c4b1893f118622741ef84c302e249de16f81f7062645561428c56908b1efc8e79155237a477400186210776190c4938963118621128aac16f00ce4774001862122aa190a8eed3bd00054556001811502de012431083bb124e24b44b1893f118622741ef84c302e20b7c18882a50282148422d48f5803a03ba2e4c6310b91035606a91af0006474c0b78067043606348f2915523b6132c3c484951186258c47a850d094247428aac16f01aa086c033818d23ca46bc8e991550f02474463091bd021647749db4c61800605bc10d8067031a47943c191e30f02474c839906f05e6082c108832b065a18d41b782b9072e47841ad8c6104e6139c8c0932108ba33043a28c78a2ab05bc10d8067031a47941dd86bb237a216c9d946bb82de086c03380030c420eec1798c6109861aea630c16f02e2007c04449318b3a4c8206ad1d301aa000c31091af23b6473c3ca8930936f133435dc3df1196242c49786ba92634744478c043267a4a349e3485b9196242c49780030c421aea1e8c53911e2137206ac0d5237a0f448e946e986064b4a1e8d1af239e474402180030bfa18841dd86e923ca1e2c3218929124e25944b188b911860f441ef8493094e130c8f185c30f62149a42ac06526291ba627683030c724bda06ad1d302de019c42a91af0216473c00191d10bfa010ca0c91e50c72084416f9417127e216c0ab84c302a2068c4db83bb18c2460437488a9105a006406a8afa8dd3000c466893101221ba49c84c6182de49dc044485590aa474a44cd3d30c8121568d7810b239e000c31083bb1132460463091d10bfa010ca0c91e522aa18e4a0b893f10aa216c97b84c30a320f7c9dc81571196) (q (ReplayFast.packedGroup 6 0x47768f586210bfe169c8ee92090f2a190c49492ad25f64cfc8db8115088a48622d3c0310092011c2d39218a3bb086c95f4bbba55a4eda5a9c3ab0096085c95f46bb8bfa48622d4c04b257d09e691a82790062012c0248047243247ac2d3d1b722ee1284287c247226909e61d58065246a4d241fc9219247217f413c92090f2a191449492ad25f647848db81150112085c35d43ab96a645dc0238bbb243e01a41d5923907f2022a1d5cbbb243e01a4287861b25ca48d45a99177008e49dc5dd921f00d2143c30e91dd24121e5431e91ad07e648b407e8b130f82206c40c8811100e1bfc5828b11162a2c5c1d483ab0b4e16a43ef927d0fe9477610d808884b309640f6450f9776487c034850f09864af2287cbbb243e01a493b91ad16a645dc023923523ba0fcc91680fd011248642fe83f3245a086c10b93a3241247ac494892d0f2a011495692e90a1e4d3c998c469161547765dd91dd243d2eee8e69277235a01745a99177008e48d41e984cd09fa2eec03391bd011a48e410d82170c4248248f583df0f2a17fc9984bbba39a13348d6805d177648e431083df119624bc46292ad00ce48648f091b727f24e8e10d933d0f2a48225ddd1cd099a46b41ff922d089a03f45dd527796a645dc023806301122d4c8bb91cd246a085c8f5821b043e482491c87950bfe49dc90f8061099a18841ef9331a7a64e4293bc09b00c6011c1e09219266e187491e91c104fa4cc25a9d277235a2d4c049806301524e8c12393d5842e47aa9d1c08b1866012c13151358c164d2c94d894296a749dc8d680630152473491a93a3226a2d4c90f83f3243248b421f842516992d4e91a91cd24ee46b403193a3226a0f4c26684fd16a544d6081922d07e60ffc9fc921f243248e48db8061099a00fc3109135278d4e8e8e692352746040c91683f307fe487c91c921900c2133431085fd11320f7a9dec8fd27734bec9dbc9290c814e8e054821727454ece3178611274f084410781f3118607c293bd3a701f2473491a93b3243e13f493b53b381520fcc90c922d087e109458453a781f22c1a9d1d1eb04c6091c57e539d869609929cad1bb099a4e4e98488c8a6e7012c044536d8966050299bc0450bfe190449492ad25f64d3c9a5841b047a4e9a8f2d34b269e08f48f246bba3d61116022894303aa124c35d443f887e14fc22252f180864bc2999c6a10dcd1d562fe87551241470613e86350425245e13e8916a37f46fc26691c0a66300bc075829d25ab0e74182448f891e1be408f44b18c4224a449392ad269a4d0c23583dc895f12c425751bb80c24b524a9c6eb27a21d5c47088bc8cdf254c490425784ae19bc8dd48db807e109446d49558b5e217c48748db88e2237446d92ad269a2552427c05f012209bc427532b852e0b4a994c639041d4c7e11c85f481cb4a3432240e381ca0024071531b823e00ba98bc6210bfa4f5298ac6732377027411d5069a0d246ea981cc9f12414ace3018097007e093405c92b3269d4bf625b8140a5f3108c9a152f189420f3296dc39f06b54b362d281c0a57f019404452bb8c664b02949c88110c14a262828c20a4ff15bc25c52798ade155a93bc4cd161d498e2848b0ea3fb064c09f51e7829220928f2c41b0199478e2b8843aa3b704c408f51d98bf61e443214921807e24828e9c6071285474694683caa383135c8f351bfa37e132c8e051cf8532047a8dec21f235f019c04651818c561e7c9e75135a7ba0f7a839c57520df12e42a6843ca0d3133426791d8993f237c45d464790e614e2322c6470b8e19124bbc5a1036925ae20a80a692cb41a4835855692c710949a74955a69e171c1ee4953a51a25624a2c9590bfa010c49492ad128524fe2848c9e924b18841ee49238c660f62490c4252685247e16f877e922f18d410749159032328a00cd2b10031242e2b0932a921349b489a49078c724dca44ec04d113924163c19392920701ac97e487d80d621f2480c3bb276523fe3c191fc91fb072c98d48f98f8a4cc247bc58f2665034623480d091cb4afc96648e38aea49fa0c7c179031d06a60bd81a88fbf1f143ef41d78396075a0eac1cb03a906460bc8190831705e40c543cb87720f2a1e6c3b90799069e0bd81a6834b05ec0d243df87760f7a3f8c7c70fe11fce3e387f28fdf1f1c3f748b58f8a4a223edc7c50fb50f6e1dd83da8fbb1f143ee47f58f8e1fd2088c79d022121ce45a887290d322d4434487f922e21fa469c917122922a648b88d2904722a441147e791521f9a423c8a9108d215648588549197242c465485d92162172468c94511a121464a2885090bf25ac42f482d92d620b2467c96b119d22064bb8880912b25dc44a4829927e20a2470c93f12a9237e4a988de852b259414a422f92ca08ba424c965109121664b188589043258c41045df924a177a45cc9230bbd229649085de9147247c2ef4539921214e2448c9030a71223e4828538910323fc29c487f920e14e242fc9010a71120e472848290b32384241485591c6120a19ec8a5067920b6451833c852b223c14a482991220a52117c87f045d208e440822e803320a400c4821904200623f3c82d0031024602f80908dfb01949f546e987824e5233fc7cd26d9074e30281d28cef0f0c994450d8b2a4cda248c07325e1047e0c2811e88331f3437e43ed878610620d0c1810341) (ReplayFast.packedGroup 6 0x1cdc3f1855702a64d0408c83b0a3cb12cc28d8738a3bf17bc2f18738a37b17fc30e91bc89ff00cc02b84fe91f704541628140801f23ec00751dd842a4f8a007c00f22ee089c8a1911981fe02022e5c77d00f9137e946934e82a7139426f8556801f089c8a1800f00aa016402b91cd129246b2007c00f2472054c8f585ff0b9648f430e82272826450a88ac04d03264f3439e8493054a0eac4a141538b96089c8a18153235a015c03f88fba47a003c91c861d08a74eb449789592431054e02785cb08a6487c1e082272286026c037802f02124dac0d1911500fe20f400a88fb0986057c0a991cca22b089c8a18059239a057c95e48fb80de4af221bc04f078201bc04d802f0232446c88b88fb245a4dac04d939f036610dc93548fb844e04148a1489984a60d6a447c92f109b4eb404046bf8bfa504a2e5c22701c6450a229c2272286038c229921888b31874225889888a7089c8a1805b128e003c91c85fd044e450c02d80a9247a187488a911900fe20f49a683dd07be114c22c844b1099003e1139143001e172c08280ff245a45dc9ae921f00b6486401c888f07f648d447d86bea34301ac8ef48fb844e450c01c804f009a23ec8f591b70c164e8a447c2272286172c082922d01fe45dc90c8039001e4d7490f888f009e01348f591b70c1623ec9d1934f246a106c2e0847c91f7089c8a1803900b6251a447c2272286172c082922d243200e4007935d243e016c35fc6bf00fd220e2e085248d7f089c8a185cb01fe45dc90c8039001e026c88d9117107e4ab497d806d0ba247ac30591e48b97486491e85cb243e1894113914300b6003c88a9119007248dc03e845308b2112c41f883d255a4bec9a6801507be1afc8f5860b007a21364a1934f0ac6120421888d1111d1afe036862f044e450c02d911b222e174410c801d00a208448db82df0d7e473408588fb02a11afe036911b222e4fcc2e845cb801e48f411391432236445c037935d245a172c0008059239a020441f92ad25f6486435f91eb0ba2013c028917723ba46da35fd35d245a01bc1e089630d7e45dc8db809b24b51b06123828a8b9748f411391430b9646dc01a8079107e4bec956800f26ba48b4037911b222e48648ee91770d7e47ac02785d08d7f089c8a180350c5a182c0ea93a327fe0ac491a9209247e0fd410e93a48b97089c8a180e3001e4d74916806f0782089c8a1807d107e2104956888b0d7e45dc04d804d0b9600bc08a91cc8d7f1afc02891eb12c6486235fd11b222e48644b191eb0ba308649d945cb828e003c037862d0782026c02685cb0426083c017829d043a0c148d080f48b970134007826b051608f4070c193271d003e91e8227228646b402b826f01f6003c90485cb269a2134317821d0ba2038404a809722ee024490f80751c3a083c178827f04621afc0c9804d01911afe8d6800f2412089c8a1923d0b9608749a680570122487c70e82df0c5e01d40b791cd002a46dc085815782ae130c96045d188a21174916921f00ea4bd22e5c00f2412172c113914301f6015c41e80788b97089c8a18031006e00d48f591b70447088c30882a7858a07ca007c2272286003c071c0392431003e113914301f648f402b9425107a4d34048800f243d0046156941c801f48f488c911504de089c8a180fb2732015ca12883f107a24e4420888b2846213407180e10022003c04c92fb05160a342e8835f0752165c3f9897912fe220c416887104a20a9c0d381d505c2172c14a45d18d7e17443605423a47a1144a1183f124594e66113914301f648f413780570066025ca12883d109a0384228845d28464e649165425844e01e48a15423a47a117490f807525e5508603992f2a83f182c9a7535d8c5a4d72a0ec60903a9258e3058962a837104c1f553d5852e0c129ccc3f1243d477611391430202477490f535d87e21ba28eed2f525e648b41fa842525e248d235dc071276509e631d820e8203189402d8033089604049ae425985820962113c27923ba089c90f806907ee2542113d1dd008e09e435d92092732188491c8401044e46ba9ccc2790d7648249ea939924714f5603391dd008e022c13c83fd245a4f5490c541991ea022aa0bc3fd012547768bb8279243247741fb83fd0802487c916923925ef188433751dd81261aec10d9208a37b4ee401e46bb84f21aec20091dd245a46f48bb810325ee08948f58263048e2d7a8dec6bb008e09e420091bca807109460d52f784f24e5c35d51dd8dca1aea44cc89907b91aee033923904f24bdc91685bf2432477413c83fd0d76116c23e91b70836010c9fdcbbb269d4bde13c921923ba4bdc1fb921f27ab19bc8bb804712b2249c9a6806727f60f7402f93d523594bde90c91dd0cde45dc0338950a3bb09e48ee92390c3a188491e92f7243d477613c84010c360c1c88d911700ce087c8ee9403275247ac8db82d9055636c201ec03d048e4d2a9ffc043055607529ead33727aa02229fdc62100ce112c226923d235a4cdc9ea8916a7eb185c0f952ff808a075497f9390a7bb0a5c1cd8304a6bf0a2c9af8644a7af14ec27d53d38bc24b929dbc5e103e149de1b9927aa3bb0894025806727652d4e30881f08b4f011430593a305560eae460882f03a909e691a8b5323d6169c91a83ab04f2487c5a991dd24ee48e29d1c4a1128549de032821f0111)))) (q (q (ReplayFast.packedGroup 6 0x156c28585aaa3cb16248f247df8d0615a43ef545f8ad223e2a2ec6610451516e2088430a8b31a6c34785f4a8af0e1ca1fc58f287d51561c387f2a8a725cc91a545186ce1c443ed544f83b20a64169544d84620e8c13f544b852e0b5aa24c5470881511e2cb91e6a88b12ec2a68440a8871b2c1d1806d04fd51064ba87f491d721a4475543f8e861fcaa1ec25f287718540f9543986da15b433c87dca86f076416a5435890a13e2681c8b51a0550ce37f82d6a86301b40174ea98e121c2c754542f92e2234c2d5542b8a1216caa14c3930fe6509e92781a8a81b164c208935aa80319e413253e58d6e1fd29d9c97926db495c45a535b8fea2364231529586a2098291fc5650e121f6a91cc59323cd48d638480f2a45b49f43ed521f8f3220cc4bd521991d212a2904c39704fd47ae3a887f2a3cf0e348f2c7450fe5473621788d110c923ce479897e915322a44b851b787da155a8bbc05103d9450e0a3873f0609446e428886e938301fc9ad83de807b182c01e48878942010c94a89428bab2c2c57f80df15f113963088437809607c2138c05707d109a608a804d26d90966022801125364f42007d3b3001d089e0828080833f120442d4095807a03fc9b1400fa84e096400782272286025402a805900b6473490f863504fa051413492c0812b025490f923904e246dc272922d086e089c8a18035285620fc97d8853255a509c90c85fd269e250c490841b033e45da272c00f04b2508c113914307de50ba21bd239044e450c13891b7006a2264a154271812a487c113914304e210dc8bb8033275e48e413885d4886f50a48f5923904b2089c8a184370763223c3224271a85247ac0288259012a487c037800f0c664b04a1192392236445c44392090f2a1e4491a923f07de139428a861705a225f48f283b1005217bc1f68271087d221ea139429042a47aa071c11705450256113914301c60252138d40d03e9025691c8621077650a48f5942704b2003ca15883f107a4eb49a68015125e0f7ca0091bb246a09c4036827d042a470490482df23b248fc12c80950346221a04ac9c101ea2fd404a91e684e30964007827105be470603691c084e350a48f59239285620f49a68621280246ec91a83df07ba4eb44978015107e0eeca138259001e1ab403682152412476491f8271110f4f940a891b7021212cc4be427184d6034c0d1850d02920e3c07a886f012a221c41281cd04e15006a0091cc82eb06ac0ba542fa432507491a417580d605d2a00c25900d648e4a15883d0c424d341ef84c3001e470413e94010052057407a540184b201aca00542b844e01fc8a1542984b201b41139143247250a490f805b285645dca16c03701fe4d8c3f1542b84b250ac007542984b2003c037942922ee50ae04d827d01dd50a691c800f04b201bc1139143006e0744a1380ff0fc608a443d91c1275a0bcc03e80592399509e007891704b150962ff8640a84701bc96949478072251c9e8541d806a14a413693c6a3a7129c8e9491780da245aa06c0c7027d4e8e01a93a2a7e7013c0f8412b894e0abc09553e389d64b029d9c6d9001d4e7e9d6807c8447014411144458c1611129ccc21903e54bd61ad92bd8dea0a8a8d6c20f11860842229c07105e60842177c0510c2e0b440f94259844e450c8d680fb00ae096422982ee8fc717fc01e4453801e089c8a19219007217f403e883f275a4ab442992fb125e250c9a7864512b2106c310921f0dba48b40cf892122ed067e007863500ea1e0424992190bfa089c8a180390c7a114c8f5821524121e543c89235247e4b94007911b222e4b0428c84eb239a19dc0a987e30b021cdc0c4819f054a46dc085812688a7003c36e80750f02124c1139143243200e431a911b222e0754152870d247e1cdc3f18453081a4b040a98677813e19da229c07525a6003a178c3ef25c90bbe177800e84b346b4007825905df1b6491c4259844e450c07d800f0c6a015c12c8453041e09ac17791eb006e17fc03e883f10824eb497d888b125e0754146830f0c890bbe007822722860bbc02791772432020441f92ad0dba248491642ef801e18d4107827b04d6084418382f106820c14113914305de487c96084eb246a02043ca8899a75a1756497864488a7089c8a18057001e01d490f8621010220f49a683dd089a1b7491642f1801e446c88b826b04f609d41ad822722860bbc90f8e1d052e07b495e808085df18840408841275a222c497828b0c8208f42fb81f084b3089c8a180fb001e18d402b911b222e482412c820d1c3a084413d8275243e009400d923d23d6114c1ad82b5054617940f94259a412089c8a180fb001e015c88d911705e60bc417791cd113209ac13a835b04b200c497a91eb009e01448bb9219236e025c1dc85fd021601f441f93ad104a24bc2ea8640a5eb00c411392f5228509669048227228603ec02b825923d600dc97ac5ff00fa20fc42093ad25f6222c49781d5051a191415283a70f020cba12cc227228603ec12c82c122ee07b427f92bd847a503292dc88b0515114e113914300ae48f48f5825908a645da91ec6212479226617782f1001e18d4113914300ae083c011801b00ea487c310889923d648f601b85ff0b95226688d9117247a114c8bb82591131114e31082272286114c27f523d83da07c416085e304760d6a1d8c4b30f62) (q (ReplayFast.packedGroup 6 0x446441f884110864ab4429888b11be4c1c8e991110db60fc486882190c5e083c0f794b7042209ac152909505be0c441d487810cca1b9420243a98302060c28193a907f6439c14688db084a11342398449075233a4699856128fd0fc6308862d07e21ed41fa82190cc90fc681e90b70302150c2a890f709724bc4250842521ce0fc471880b71a1d1b6e308800b00b60164868905b04324c640f790f7054a4fb22e5c0ff007a21ec9d686db2202172c868805b00f91b6e01e887b275a13fc8de901f221a09f407a45cb807a21ec45f93ad09fe258c80f935d21cd01e602c807883a7504c1a2835504ca15542a18e130b961b6c126916f088638ec9fb94b903a6429ca65877c83a70ffc1f990b303a6428a71dc5430aaa110c36d824d1c760934a5c901125a6428ca6481d38c0a18840e953a3812e03e405c516fa826384c2e5834506aa099436d85550a863e9c215844322dd074e9dc81d2a2df504c70985cb068a0d5413293f10db51df60818b608db700c42aa85431f26012c02484431fba53047ea8fcd0efa1b6c7f65011a99630d23bec60311fa21ec97d88bf12524be49e38fe51fd20ff4969832b1fc1172e709941300621df42e58fe129863fb42fc916f202252f443d516f806201447ee8fcd27463f94082916ea74718cc97283ef1fd24f1c4608847297545be7ee8fe525f23f2646088470101172e3be8e13282600c49458fc901f6172c7f68629006203ec2e58fed00b601f441f92ad25f64e8c10c916ea7473f543029010a2df00c40288fdd1f9a180c9a793a323a6532c7f4916f1ff14046a60934b1fa91df6709941300620d141aa826501fe530ca6b90110efa172c959d28b2035172e02d85f90c42172a3bec77d216603fc959477d8bf218843be84fea02300c4a0480ff049a4334a6d883f11120a2c13580f504e24042a6dc5f9255a428ca6cc42b269d502607f85550a8618cc97283ef088653649459408a9b303fc12694d904d60a2c27f93ad1119502612694092015536607f92b300ae42cc85685f9041e13fc04a93ad20ca24bc10a86450f2a421aa6bd4cb0aaa150c22080ff049a0d141aa826516c11b6e36d8c34a98f4d3c136c26d00f9530e36c8e12a56710ac95954bfa5f62222a5ccfa700964192a04c42b16c1384e1aa834d1c26501e945827ea2df0fec9d450058abe38e62c5947e9c270d141aa8265282638e48b794c11c263f5430280310302060c9a58879111603d47e4826f28120a22709c5430aaa110c1a2835504ca38e48b794c1030e060c70981d310f224d44459407200a03ac805500584de03e41454e13830e060c832842b1c2609bc0759004a2df53047fa85550a86110c85d8e3b885630d271cc34506aa09942aa8543088638e485d93f71fe938e62a185550886504c025834506aa09948b78e391fba180c107861b0c5e52fc7f64e39849a52e42158e130a960d3410786390ffa38ec35b8e38a97309347d380ff168145be02580312972530c7d3821921661874a07916f223153162748304a98710ac3018937a80e24dc45f934ea9733f7430182191fda1874a5f5413868a0d541328555030a150c0c394c729720744a6a802f0886504c1e08ff1221a42dc8688625007e085c10c8fb9220203fc02d94cca973531c1a2835504ca06140c394d92982534401794c329965314a5c86e51fd953160c094c4a98753040c08a0529863fc2a60d4d729823fc2a6cc5550a86110aa6bc247049a41ea07ac187030603d2a6ac185030e07c42f3802ea9a70e141d654d1830a061c52e802ea997532c21384231fb9532e7f2842b214d531e1a2835504ca15540c28543030e00bc1e085e70886532c7f890b721a200fca63907b03e2085c10c8fb9220203fca67c05b0c4253362fe85caa98f060412394c6a997150c2aa84430782504c124860514ba532c7ee8fe1008a53347f68621277953362a185550886092452e86dba9963f7421186db1fc9532e21584270dba429aa64c6db2165504e2f383c10302504c12694c794ba531650294c38162263aa09cfdd1fc23f5430181f1042e08647c98fed0072016c3109412a9733fc47fa861d0bf206140c3802f0c82249c9a694b8a98309247ea54bf8062012c7c98641125e52f69d694bb830e060c13880ed1f9152e61e08fe101224e4e9458fc8892b132c9c98494a96f0b1c0f754b5816e0642a59c68d0d3217d2a58c613096d52be2af92730fb952b62cf876502ce13ea457c897115d52ae3e786710aad52a623b840ca94f057c0b2802ea94b11dc34e857b090a1454a4284b70b6a4cd2a51c5890f8e05e42b0885ea94313f428084850a59527e2428515097151e61689478a93b08dc13f549b878610ea345c6970d1617d2a4cc71d0e5a17d2a4bc58923ca4c942d754958bd6178439c5493881a101431692c0a9231584a3d51e5871a4792a47c56128f64a9c2d7548d88da161ca45c56128f6522695385b0a90f036423681a9259216caa42c64b07c2100aa41c0c3034152062a6854709f551fe0d4947da59216baa3dc369015e064233bc6770aad51e630b81f491f31574a1788f8a8ef1a7421d54758e161c34793420d8c720832a39c55f116951c6246811ea8df0a441ad546d80da082aa35c3930b2e1fd2a34c61503e150ce0909432a8cf0b2439a54658df2038a96ec0d325b9518e4ba91e6a8c3) (ReplayFast.packedGroup 6 0x6140c383c10c7600bc04392e483a73f9487590e3237a000a0bbc24b0aaa150c03d843d06aa06141a28181030e05dc0e98fe521c609041e08279005e09ac025825f00061f8c6728d9110f202c492d424183a643ac7f281870306431c42780ed2029074e03d8355069a061c0c181d30096112412041d380f6092c0bb85550a8610f40e98355068a097c17280310092113c13c826b0752040c1fd90b320ca143ca5f87e287530ea47ee444f8aaa150c21e8d930107020c1fd90a3089642ea172c185030e00bca6885e70be21aac52f8469102629920bbc23d089e0b940bb444f80965352172c0f5030a061c1728123078200bc01880490752091c83b907f088f187433743a983023f547f68ff51f9a182c30e8945175612844948fe925f60fdc0ea812519cd0b9607a80ab1faa3fb47fa860b08b2017c9c940ab8206091c212907720fe4c0c055424b80f60d541a681870306087c3178241841e03b413f41779fca091c00140f581ea3f72004c44b084a0022091c5550a96150c2a88fe1048e259207ac24720c9020e0918fe0801300fc23888db11ba002442480b880f701ec1d480f50b9e020a091c44b1fe902ae2258470810715540c281810a86061c7f68fb521c643340198f9f0776016c0bb8241048e41dc21e84072166343454f8aa3015600bc028903901064ab44128123079909067f68fb521c643347cf817700b600cc03e883f10924e8c9594177884a42ca03dc3a901ea173c8718e31220a3ed47cf8f8d1fda061c0c283c1005e00c431d81772166109427f907700a240e4360824b04821b8482b805902ae01ec16f883f1082387495688df042a0f342389091094a1264227844705ca0b8442d46e1830e06141e0802f00623fb487184ff20ee014481c84250c76384c41f92ad25e24f8c879415780b2042c03d883d002a055a360c3a90b9e3fb47da80f51f3e438c8598425030e06141e0802f006213fc83b86c10aaa150c21e8c348d83061c0c283c1005e08f40ed827904d62134446828a8b9f1b7c0e9450f8d82419227fc03d2536258a07ac3a90dc23fb47da8e3b01ea0f040c28187005e01448599077007a21ec9d684ff256503d61d486e11f6a38ec2e792e32072150c2a883ef09723fb485983ef21e61284287907701fe0604040883f10824ab444592f101ea02dc59140f5830e06141e0802f220a501407a901b04de38540ed8da68a1f00cc2874e3b87521b842e78355069a4334a0383a90dc2173c8828fed030e060c42780eb20351b8637081d299d306040c181c096bf189491b466b86320b5a2e7c6d703a5172e0289478875338ec5af81d31f3219ac2e580331f3e0ea485190a70c4248dc226928b20150ea601983a9299e431a2e5ce3b03a62d7c7cc866b0b96437485683a9875224822e5c1d316be38ec7cc866b1f3e3e8c36a85cb20fe000c30e866f20c9172e7cc81d31c762d7c33586d51f3e0f040198555030a06042a18187005e10f40288ce9217640bc30e8fa7263a19043c085cd0b9e17ec85f87e10b963ee4825805900f2042c41f8fab10493ee630a81df03b61cd47d7c5ef0d553eae60d80ad17a53e9e0198929125e4ab49d680790b963e9a674c03319d224a449792ad275a248403c85cb20a133a65d589590c36187c67491209f4f4144490904a9f47091c3f1942d10f2015c02c888b051609ac2e580f5200519ae7cf8fe91f4619ac7ea80371f4e4eb44978fdd17561b547fa466b9f460f040c281870c2a00bc7ee803100a23f343358fa780f2172c7e8466b907e4eb4956892f23a62eac4ac8ff91fea187c3358fff0de22e227d1cfe10c42016c7ee803929993e7e08280ff1fc93e6637181d29f27016c91e4e3b83a61b8c7188fbd0c3a3e9c7c9866f1f5d213e04b80f908ba213a718c6d503a533a627492c096bf2d7c7d38ce91fba226644c911899d3140c0e987810f2a1e3c3c48ce89c27020488c81051fc933a62a18551210e42fc70990c296bf140c0e98b5f0f021e543c7878919d2150c2a88fa31f823f14709c61302221bc43f09467097133a60e98b5f0f2a38c467492ad12522eac3c4878f0f02140c2a185511c2612dca5884b90daa448484c86f10fc2519a709ce1303a538c601c87890f1e17f441f93ad255a24bc4a18bab0926384e36a912102224472699c05b07bd33a601c85fd23c2250c9e8849319d244647ec4ce9a23206047e693c11ff12d7e2fe8185030233a432188f1125224bc95692fb275a2d7c7c98f99007e00f44a193d11f3e124c7e0805105a2050a674cce912521912674c621030a061c95692fb23c2191449793ad16be3e4c7d58f99007a3e7c02883c1005d2d7e01c9119297522fe3358b888efb17140e046db8c3e1e2432145cb830a060c275816c889306140c3907087532304423911883df20bc2ef41d3a82600c41a2835504ca15542a181d31fe2110c85b81ef1f72012c02494c120f640f41d483fb21ce0ff487b84a122690fee081842516c10ea61d480f916bd0ea6945901e83df4a2c0e9834506aa0994a0990b700623fc42a185550886172c83d805103de44042fe903d203e015c27f941d107e20f49d690f7255a4d3449789211286439c2498bab221a0ea432187810b7e0fc486883df0986149a1f8c3ef25a50ea630f8621222e434427483ef07cd07be85b85cb20f6184481e80ff00ee))) (q (ReplayFast.packedGroup 6 0x5164043926d03364dc29d7c57508754ea637f938986ea4e229ccc6790fb143ce2b4868321e54e4e2538944a6c70dcc1a882bb04bd4d761b982d505ae079c0cb9327a4da17d298fc13703914b5e27992d700da25da98ec1d90452021496b51c1a3824b5c03881b486ab0d441a1835524794c661a8834305a94c0e073802ea5ff0a6c20c52f18aca3312971c2d505ae01440f849318ebe24c296ac299005d4ace930829b0be93cfe2b485651e7d06360c68c90a12b15d484a84b682ef0dac2b6817720fd4a6e2be81a0a51f113c16d52678dfe0b6a92dd11d04fd494e2098415047548f698f835aa46f3b6c06c8d569c2f0a141438e16a407013c9c7476987061da20c6ccd918d606348f5c287187944760368210856b0a1c6cb418d9922063415a4769870239a20c6c6d5038e16841d287fd031a25dca2684f2831b1b7c371880701061f2c1d285a10ffa1a6c0c68769065a072431c81d90d361a3c1b9911d080647ac41285f5005603ba8f5c29b0de21d9c16d81370a4d44761e091ea8ed31dbc3b4418d81061a6c347911d01d206347da81c9033649b28f5d45900de1d9c96051d385360d6a880c3c108053a3606b81a899f71cc430c49418bca17843bd47fba0ca0b6a15ac2b5100e1fec67d86570cc6192c4a04e8186b608d42fa4941838e060c2d083a50ffa25040da832d0ed30dcc3e582970ed20d6c1198235104a03ba67dc2b5060e1b9c23b8e81062e076413180a9050a33ec7464e81856a36aa73ec09b04c9258e0f382628ff71b6436e87fb0ff2071c15a89630d8e0c1c73e831703b2098c05481c922020a1467d4e7d83060dcc3e5832d052e0d6c0e4891712ee058c0b3815d258239f4131819b018249b49b44e7d83ca02242034cfb86c639a473e83810ad20eb4456886324ae374470987db19f63a0437f917d826e42624b1c2851d190ad61b987cb07461b2c118944304c20ad44b192610a961ff28b7c02902e136ae1428daa8def1bdc2fa513580c625da890c40d080601a4960511d84620dcc041926704bd445e06c85950351444615a835aa21b16841d287fca20b04dc0d0510186e615f406381a1058a098a87bc6cf0be943ce059846b28b543ae11a941aa1cf064c22150e3870249ca868c8390759433607981210dfe12f2863c6cb0cc61b9a861c591035142fe9288385035142ee1bc80c704c942de366941aa1670e741ad50ad83b23e3416950a3829a16440d3509986e607647c682daa12b153421d509186e604dc06381a0a10f0784114507f8ada51ea83dc04b081941de10285f4a0e307842fa506586a2099a3b1c70309691d763ae87630be9416e7fc83491f69415e0c982d2a0a30a5c96a504b83b208a281ec37303ce40e61188260a05f1b1436485f4a03f1f1c993501b86c652ba80ac587290d04ae021812aa023182c97f46bb84321aea335c7290cd5402e30e93da909f17ec427500380b60f7203cc03500f13ffe2cb94289ff30dcca1b4ff5808a44d242ac3bf10a921661df885889070efc2414829839e20a214ac1cf0529208e0e68822845f07341174fdd86d23f727e8c5971fa13f161c68fc49ba30db46e8488d80d222327f8c045283d3fb62b294509fd3010c8e947df86d61f7a7f2c61127312406030890094cb480c3c1878b0f12480246dc61514c9139615f88da844b089427243e780ea0f9a7f0c39324a225d42cb8fd1034e1cfc0a384fa9fbb15aca5a4fd9826a0682335c297026e19aa7eac59712ce49444ba81a904de51aa7e8c3930fe53f361b6856d10c6495c0c7943301e53f162c791ea9f83159ca3d4fbd8b2e49444ba81a705ce1fca5afc56b16bd3ee62c485ae9f6b07ec2fa87cd053649827d5c2310f960e8c36592611f4f0a6471d44dd8b1614240a684dd248214c4a3e4fa38b0a15842d740979fd63fa42ab4019812e00ec00c4f9f8b5e3e6699287f29f1b0d441a081d904c138ee13f809b286138c61b9929505a938561b9832303b24a54a1b4e1386c648fa6e8c56d032136b6265917c9b4f01b49c04d0d8b4a071a5afc0b103212a7e169812d26d125de1d2897694cb013c12e81f492c708540c648dd8c2622fa283c0390bfa188403f93b1107e20f4956934d1286141c69948db822e4af2447c5fd059e1e3c947488d87e60fea222d2ad25f6111243dc0450c16250a3d5c62b0f56199242dcdad050a374227fc185030e13fa427c61f0f06190a426c74909691b8630580450dc12126022860b2695209601385f48dc34d3c94d934a8b9f173c9d7887a8d83112c5af45cf8c164ffa287cb01024a2bda27fc04f005d12964478baa8933106c9a14495a54a1f72227c04f0c2a09740f844498f1a12521fdc04701190ea69b1934a869b165c0d44345993e4d3a172c56d06da1f7213cd2530759092e03a8278848315b43ee41c58302060c0e241d38302060c0df417790d225cc3ee41438fc652fc1454019803204a2091c7e5121903d63af84f6810706040c181c1103a06fa03dcf9900f500f6022860b010600f2055c62112b1020e94d934e80f738c403d81850302092c0bb821b042e020c7ea8fed1fea3f747ec80450bfe2eac49492ad25f6250c0ea933f09260a947e680490285020e03d824b02ee085c0e98241010603d405581228107155403d8543087a092c0bb834506aa085c12f81d30482040c0418b628483) (q (ReplayFast.packedGroup 6 0x53eaa82c37306b6095416a5503a8a23242a80d4511b5736ac6e754fb84ba0682a77c37303ca5372959c37303ca4acaa28c81503194d1e1d081c6a5ff0db45af51ad8d5a51aa7d5c7431ffd28961b6925e831b06345128c909e97122c3ad871925fd28961d79347076a289411891ad1f56076493781f9038227cc7a54fab944a3eac1028a9113e651427d5ca25235a0704a77881b06e638746038fab0c7218d4103862f26fe034c43e936b24f6441440686e3080e14b427e8cd91ffe53ec773cee90e863b9a7d5c1810462084492d80271f5553ee1c5834d10e225fca238cd4a8a344543e687cf0be9510e0c9825ea35b335c0db91ad28a22fa28d6ca2503060dcc54891ad052e081446194330f9a27cc2fa51ad944a206c0db8cd7235a33645f48c7f19aa32ec1b6838d0e8a164ca2189790fe546b60c187cb0d9e230c8d6911d00e225daa7ac593288128960c68a25192144d60329134a4cf0db493354df8152537a512c3b514495356204847ca8930db42b69448953f415c6e84a7992ce25d47e24a25831a324466b837318460764a808a9f052e07f47fc82d30dfe07040c093c1032604dc0cb812d24de098c1ab93690cf2044453c8a2524da2b7c18280d70b0615940a381a510d61f5a54fc1d906e62a7c11481c129f6076454f94f504512a7e0ec837300ce535410985ed03823d2c9378351153d540666b8c2328a253fe0db8be8a9df019ca77545183b20dcc1b694511ff20b4c37f812101e64a0c92f54518ada0db41a88f8d24de19e4a2854fd83b20dcca7a94fb85a6064c36f8262a9f301940b554f78c9a17d2a7ac6df1f1953ce92b80f2a9e31d147ff54ef86e64fe49f5808903ca0b4ca76c35104bd53560ec83730092011ca6a54eb92ea1fc2848c579212153a62cf8778a9cf0d6c2a980a6a9cb18e4036820ea8a70db492f886928a503ae00e80eaa8f316441c98fc5029a51e2a71c391287d538615d835aa9bf20dc6e853c186e6079409982d29e9703047a5539980ca05c29a3c18d19214ace023825ea22b020c4614e3183ce38c282dc01f02e140f603382109f572a4436286c9205e1f349594f4b86e6064c05d92d505a53cfe114806727013b5e0229114831b0e9c0c68cd695231a6c81e418da9a208c40e4818106e60a941b18c2303b207dc937826101821a6c3478ed7064619849a381fb031a0e1c79f896712e620e41d68f4b1522416a7a5c38704620dcc0ec82610d1e1a6c7de89f3180e0e847da4f3f83b20dcc79f813727313b5ea68823106e6308c0ec82610cf2072493780c703ee0d8c9e08fab070e0eb445588ad12ea495c3ee852f0ad21fcc76b87451e953eaea688c2303ee4f040e4823124de03040ec8181054a06347d5838106c649cca6f4fab95223eac77654df86e6098433c8f3f0fb215e409b86ff097e12f4242852a9e7f097c13080c70cf23cfc3ee54dd8182097aa6dc3a10d961b3c92d54d78eca059c18254d5a4de0d4416954d1850a3152882c5792209533e2b484270fb953361068145041601c427e5267a4be03cc0909266a88b15d4a2251c18b420e948e054cb86c61f6aa64c7710ff9530e11883770d3e0bdc16382608d870604361835a9c7b164c71e54c18b261fca7e0cfc11ed152f6318877ea0b7516438c905aa0cb0dcc83282d2a977076413154b98d42098a96bc1df05a51b3e36786392219470696b91c1221952de1b08b5ea96b1ab439f910ca7cb164c9f24dc39c12370c91c8df29b03355c8f38d80a95f0e1488b5487a1a226027d3c34906a23e9aa3cd24f034d450e7e89143034d519e29e945b8a9a110aa14c38728514b76a3592dd0699514605494498fba4a0c6e85443a4ae218c2b68dd10fba02a433c9276a86f14eca2454338f9e08d41ad543186e6079c39382d49d1b165c746542d8d5a1b9aa14c96712e6507e7de90d0a7330dcc0ec9398a537031c94d541d85360b4a9ccc2d305b23e3437f9398a82702a49875409871e06a2a03d2570fb950060c2829924c14fb62b6836d20ae063a981c0e926054ee63b883049153517c45490f2a6bb04cca41532781ae0e3c861531d80da03ba82bd28301e539a638084b49c2f14fc0d042ed88ee4cca0c6c1c719b231ac0c693b927da0bb470b476989761b1e37f87da85db201c0e483a503061f2c1b985a105da0d6c11a86c30ed2443473493270d8d39a63788ff91b551da636c931c8d8f1b1c34d89628d8f4d742fa87330af249b2361c37304a6415a176d3c106e61da41b18351075a22b492b82ed04be0aec0d0855928021f72176c3630ed24f0414886c3221a1cfc1d688ab112a0a6414d835106e6066c06080bb032639a4176814712ee1b1c34d94069cd30a1473446c783061f2c2d0926d005e443443e806f0d8e4c9e325931c8d8f1deca2c882507d6153427c85150e6642646d546c385360d440c187cb06e6168436186c70daa098413281e703364c9aa03c1e704c14ffe34d81e704cd19de0cd80c70ced4c761d285a1263a36aa9fbc071041d4fb60e393ed23d54fc639982d6a7db060c1cf82970f960dcc1ad823303920dcc14b82851b5629e40ec81fd05a64f1e0968133005d4ee666c818d18d64ee40e353c1a78233529dcc28727714f061868c7ea77330f4365910d0b42060c1d187cb04624984a269443053618e48d6866303b249bc7c682290d42) (ReplayFast.packedGroup 6 0xdd40c08251025a065c0c9802f046e52740518d270e66184c22186f39be622a46f446bb9c1a450c69a422b8456335a219c375220a04dca96422baa1e04644f9822b08661aec14d91d318451aee0db8375101a543c1cb818d187a10cc35d8caf0dba1b5416b8193087d10ce0db880d13e6063461e950f072e10cc1a8829b04fe01b461181fb26d64b9c35d8caf0afa52cc22146bb86d6517c45489671db6348c6b7443386ea27cca8783970302067416b82d5026604b461181e11a0a08dc0fc802e845704640db880d13e6063461e836b2a1e0e5c37f822b0d5a1aec21987310e3e40ba35dceed1aae48dca3583930b2e509a219cc071a461aea115c119036e206c1ba880d031a30f4a87839704560d4414d82bf04fe1bcc03692d1184607ec3bb8433110a44149d0861322c2453c678800e910b09fc3ecc06d26d510ce1a8827f00da0a644f986790d0632bc2be935d1f4e10ca115c11913e6063461e950f072e308ca99822b025a065c0c985cb03f21f641ba8181033a00bc11b835b1a0a184c7f9824720f91f664f986790d0632bc219c02f082a110a128c2d32a4e07c2115c11906ea063461e86f305a60744a93950f072e06040ce86ff06d63414219822b0fb2221412846f3815202cc0d0857d195d10cea878119072e0dd40c0819d2a4e0b4c682823706ae54cc37f818d036e206c4068c3d06d619e43418caf0afa06840fd85f50e3e10cc35dc96725e21f6a219c6f312ea07e4017811f028e1aec37384332682160c6928d811b0534969288d23246e0692691d25105c629247af4d0586ea060469381fb0be933c61738c7e99d71c9c38c9076833b1f3c0ce4aed890a145454fc575096d29264ba91ad0f8e0e2c0bd925112ea0d340bb80d30fca08ac13f48f788ce1b9a3f8c16302ba00ba174c0712a7904660e481192a1e543417481f71c150ba61b7950f072e206c406829703821fc416b82d500a20ba454f86ad03ee0a5c7068a4919d638247258fcd026225e498188f72a16380a54fc1f71492392c0989303293a080c01742e985d2543a3f8c6ff05d307dca9c42e38716445a0bbc38d0b2e3f4417481a682332a7c041836f2a1e0e5c406881b19e254340bb81190d5a1b6436a81c11c4a370c1718d251eed0b8e3f88d0505c641fc7bc8e4d1eb653d443047f1801e2bb43e98d230fe2540ca3d4dc38ef24ddc2cf85f30536349c16b82d5046e014413b95228fe33de472687f09a4b0b8c576d1650f2245ca171c7870f06457a0bbc0af17d10466a868cf106de543c40d880d153e020c0e08e25023205dc7ae8aed1dd6382c7bb8d251ef6164c1b4838d0e8a1fcc4bc88631f82062c16e812126060a6416b4177aa1e020c08c8dc304e60b8c7278d050f0e1e0c0bb915f049208648a84e4f9c9e2fa2171c36b0f8a020c1b7950f072e3ba46918e4d02f205dc83f8e4f048621843f2829105c63f6c1ad4dc39c1a33ac6e1950320fd04661cb836f04fe52741a8835726320b5c0288c2303f207ec0f089f3005e48f408a8119036a53a420c4e4f81060dbca8783971a4e07ec3bb9165200251bc7fe836b0f8a05dc83f8243049221848ac87e5043245cc3c88e4d9ef20e347744e4b9bf61c247044e3d92ce164ca314cf18dfe203440d8cf11c4b335c82b8be899e306347268e4f1c96389467880f312ce25d471e91e6953f20340c6836f2a1e0e5c54f8cfb271e0324a9f802b030e08dca4e8d2723a71b6436a902f2307078430c4d278f9a474a67dc04d009e0b6254fc0a906de543c1cb818d0dfe550454f881b1a4e4b5ca94941d008e4e3c0648ce904fe00a401586dd0db21b5467d829b26ee003c124800301fa460a67dc39706de0d6c16987cd027a33ec81752d786a208dc064804d25ad5076067836f072e54a411486df0c9a196436c827f28364e3c010804d283a17d2a94c39706de0af430b81df271e032413f802b030e54a48174d279a0a415c7758f770e8a3dea682cd231a0a1d146934a9f9c9a2a7c6785541831a365ca9cd5391c1554f6a9e827eaa7f4e3c0648023293a54f631a8210a60b15d4982553ba7d6011c01180c8a26b44d4045535d8afa0dd49ae5539a0ae33aaa9bc6f1250a1cca9dcc3a502ce4ee2a9ac8f309b154ce1ba813325ad54c63979388a9af0e74a6b4abd957a00baa97c7292711548639485792a4154b6a9393f305a5450e2cb8393228554ae4b3923eaa531f341ad5143a4a225d48a1552785a6185c16b5525852e4e22859c2972165548ea5381b4a0e304dc9c482d9053641c2a90c1372a29547e16a861525c554761b5923eaa3708a40338212a4a7494c1ad55198af61a7417b5517874e0722a8ac51724b1544e2cf81b49f8341fc7e05511a4ba03caa87c18d18aa0a0c61e550d831a30f2a85c59f02ce06d2a84c6370eed541e31c8776aa0720dc4bf5057a0ae41faa28c54f0a8212e2361c39124a23a320c6c373031a51442bf86c329f71a7c17b46c38d8607640c6837329f61f8481c55018b4249b2a7dd4d12a055146a2881c8a98749c41d65443809a4dd2361c6c328a206340e4857f298654029adc64b0dcd4d1e2c9935a8d8751440c687c9268e33a40e4857f0d86510a9a3d50128a24d1a361c7e106e653ec361950586a20af413054fb86e6098c16881a0a88715fc3e4837305ee54141a894fb28860b62a7dc3730576))))) (q (q (q (ReplayFast.packedGroup 6 0x2432954c5af2552136aaeacb6b1c331624a2a4b6b96d60a141438e18aba715fc17b546d870e407a6b0ccfb26e1357e036946c9a9f357c6a794971ac156761a8829724b54a5600f829902620942882c3752209476e06581e5252a3baa5d8c48923b52eb614d959c971b2eb45d89497171942ce0c190b2aba31a7c6c155cf827a0b62ae6c7b105ad572e9e182d2ab931ddc28055c786c2064277dc55d0ab63bea73dc55d0ab639eaae2d56f182d570e2af855b15c9570630a86aaab7f33ec9c2557786ea4f1c96a9576ab7b25649469342a8db51b499493d4976b15742ad8bb485730ddc3e481810afe0d6c15c82f6a2d70924123916aab77299447f922eab73193410955b788de3262adac60f0c220b52ad9c55b292d56c6191831f103d3c2e3a287511e1556be6468505191d2ea6664850519a12dee95287da96d72dac5bd8281175134562b0855d0ab63452a82c3732a0956b62ae855b157156ae2ae9496ab530ed440f55a786ee526417b4f9f8b123e7a7d7c5e51f5d56963d982daab470dd496a93c705ad56862be843aa7631e449d841a58b1620ec0d251db8532476a21bc615086d567e39882d49a2f157c2b0855d1a2d567638f867eab37157c2ae8bb8ab3304e4044559789720b4425b5263a4c62c4a740c3731d01347e2af85610ab6347aacac8631fb933d61b0835f06c633d2ac6d2c9034d51f62c5947d034d44462858be499875634284850b19850b061609110a5b71f2c14b92daab2716142d75591982a30941868c16ab1f06ac08f5065865a4192ac6cccf0a0a331aac5c5a50391362e2af855d1ad11c963928d8aaaf30dd40c0913fa5aa0d6a6d1c8d30b61363607d80fd227d362e6d195791b191c966c58724ab1317ac2f08732ab0f30242858c02ab0b0d44ab855839c260d8c93955818b160e14abfc5b1259206a2abec38105d509e613c81a8aaf70e3c71c4a1f943e285ca2f8a2caaf30a0c5a44f418abe15742ad8f40aaef0684017853d023d55d6646850b192555ce61f8509187551fe2c5838528fd24fe49f8ca2aae30b5c37893f1aa4e4fc2ab7c285182155b646985b28e4b1c945a14d8b850e0a146c5556b96260c345815567850a4d2e1438c2aa2bb161426c5139a30e44e407b915ca2df008c8b7472585022d0238bc7170e493da60c19567036909061b6886324ae374412080a92a7d3af630b87349d6f3adc7b48ebc9d6f1c2c75b45cf8072173a43bc07f10ee4d2a075c06301d6022aab4c61503e9559e17e835aa9bb076ca6e55618af212e217ec2fd2ac148de00e9236aacb007400d80ecaac707cc01285e505451bde93686f70aad558608d955f8df20a8aaa6c59301b65532aaec577096d4a6e1bc929a9fb315e41bc80c11fb13a361c88e8caab7167c9e451598736456275bc7091d6d5566028825eaaaf0d8c3ee55558916155aaa9c75b0ec25162aa8c48d023e0d4c2ab53558c6e4d52aa7c6a12175553635b8462aa97140429248af8a4211f2149c2930702416c45782eaaa930dec1ad554783ba098aa7bc65929ed551605183ecaa8700a401280eea84f1d7ca1355418aea12fa7b4c70d1ed154fe33c8262aa731bd439a46fb8df6123415142b385260aca0cbc387032d54ae3d387b1083154a6a7487f4aa471f34150835a9ffb49444ba8ffcaa1f164c65d550d86ba507292fc72101a945ce92f80f3024245caa85d07725063fb2a81c59f284d53a61b694e8a9eb1c1425a54e992f22604868cf7521a1532611a86d088c710442358462a92b076c0628262a8df03bc0da5463808e032aa13c517279150761c393a1861e0eb29bbc8ab12ea50fa978c745071a0c2c1498fd112f6225c17552dd8de21dda96bc39f29914a0631685f4a46f006c07751d3873a542a8d6c6f1292a1dda8b9c6ff2a293dd61b68f74a2c318440f9515fa4a20d328acd25112ea450c1a88ffca2a349d493e943ea29f19e421f50f788ee10fa71ece3d24e9428e317911ca0ef0d942b38125031d416e1c083ac9ef70db42b6886324ae3dea7fec39325b93f061c590a29f7b1c2c82b4fa792ce22d27bdcdd125021f727bcc6ad24b53dd6431925724be0abc0794f5f8c1e1cd27aec01f004a0222392c7250be93d6e1328261009e4fd2776c3c5096d3bae027804d05a53b9e7758ee71dd93bae7758f790e8e3dd2775c7450ea23dc2774d1f90f0647da366c6cd21ed0636712905b0199046608c818c9db725d4a2a4e4fa6760942726c2d700a20b52725c1932a593896011801b019937ce0158021019137a61c68fbd10c1370e2cb8393034d360e1bb872f0aee0bda1a6c3930699046640a81189b0304e49614d6f8aea110c2a684be9aaf094402582d29a6b15140da4d25846e02f44b5411982320632691c3870b260eb492391e682330ed408c4cf18bde17a43bd46bb8a2a121496141eb83d60b62115c6390ef5046608c818d831a30f41438c90832f521c3fa411999ae0464115881b032e0a5c9c4950f072e06dc406950d03ee0dac35d4197aa1e04640c08375072e08ac0cb8d05103606dc0c6880d19e240bca86950f0e6207dc1b582970d75341613a8d268d7738246fd86bb2a55065ea87881b045604640c6819719e30a5c2f985e70e661bce0fb8432832f0464a87822b052e06340fb84330232543c1cb822b1036543414b8203031a065c9ae86f2832f) (q (ReplayFast.packedGroup 6 0x46840b88f9703ee0244b328fbe82eb07ec0ff86351f7e02440ba8f968e2718843e787cd09860f7c02f8f970e2617d40ff887c8e2700ac8d0430389da0c0a1eec219042e00d47db862100c224041ef8fc709861c4a1e6c219042e00d47db8fa90bfa188410a8fa50776185430b81e303c23eec7e1963d0f2224a49568fe91f360f341ef84c307ba3e744808fc70e271e9cb3443dda55a3fa47cd894d060604547e381410dd6124c38983cb128619ec00284b4879b188403092eb27163e72095c219042e00d47db85fd0c420cac3378929124e3e54956934d079a3efc1ee9635025618547dd43dd8c6a1f3c3e5844d0da209f47cb412b8c421f3c3e489252c6a00047dd812b26850f3610c8217006a3edc2fe832b124e4d3449492ad0c4219bc7ca87cf0f92112c22c963500023eecb2c93428257097446d4035879a086401a821500b642d401c807f107e20f44218e6b10a64d34983966d2cd6441c312809107ba4074225812b21c959ae02d966707ba189cb35566d80b600d410c90b5007201fc41e934d107e4ab473590f5059e0c04884879d221504ae0959059120259ae3d3910a825701b484981ab0b8207040e38189074e0c4c3d882df22124b3c095903a9cd7016c41e934d1cd6442c313890107ba41640389667220e0244225901d21ca1b8c8818603126e06ac9b58feeaccf1f3c3e586350da209f480e844d0dba4392735c7cf0f9a1f2c31c96690eee130c0fb8d330c4a1b4488343cd843200d43e787cd0f961e041e6861b0c4e189488591070eee07dc36843cd8f02086410a80352126016c1e68617221242d43c380391cd50f363c08219042a00d4849805b216a00e41e691090f0e39ae8859669098627021e6c03904321f3c3e687c91d7a1ccc0ec849300fe20fc95681d7079a440c46dc41b0d55226649793ad044d00d6310805b042a39ac01a9089213a22640ef81d912b2233601c8929125e4ab49d6934300fa106c07f80fb1fb64e1480440358d7e00d244cc6170f9a1f2475e873b0f02124c3bfd63704d34a34b2d40359cd64304310805b006a09a46994035919a232c423892f00fe4464a0780351fbe42e481882d111b509a62618e6b2182016cb33904d060643143c58301216222647ef8645125e4eb403f803520620b4413443038f9a1f2c31c83030efd599e26187cd0f96133448090b1218a1e84b334e6b8c4208543e687cb0d7e42248ec8927125e4d349d68d33098644640408fdf01f64034036936b013606ac077904d03ee07ec4808e6a8d7f016c35f56698f9a1f2cb33c6390ee9598602888fa8f5b1f343e587ad2cc159963e787cb0da1598e3e687cb2a11594e3e687c92ca5598631b84e90ee9597e3c7933cacbb43043c790b0acb717f40ac565988361854b2bc25d0d551ee63e687c9058e1ee475e565580de03bab29c2c71d79594604d91a0ac9f0ed49c1538b89264e2ab26c5c521c14a063e787cd07824a02b25c7950f2243f2b24c7b10e65591e49793ad277d00ce01985f929b139ae3bf90c49ccf39ac73387431cdd427e3c48795213d59163d38774ac871e2c3c4908eac83180424f8423079558fe8878bab217158f6a0791d9222558ee2fe85fb21810d162118603068a11ca046c06704360232b1cc0670096085c04654bf84922124a5f828eac6f17f49c840e38576038ab1ac4230c060f74000934eac673ee4997905aac370e1c2af961aac63142c2ad8fb8ac5f0dc47bd562d81b211b4ac04609861a416a0ebc0390c06250a020c0410c12075a1fdc3fd07f558ae10b93ea90ef092443b46bf8072188435f4937885600fc49b5487a90e51526d1c5891b465152b14d27d28a9589e2b784b6ac4b153429f84b6ac471664a1a55d78b12575ab10c573034149662b7851324b11fee1b981d90ff5587e2b685ab254a03ca8a7c90f10c6495c6e882e50152453ab0ec58906c60e1c2d8890d121e24644ba9257107251543ed83ad0e7e1bfc18387c0ac370d8c7dc8f9f121e246492b88392c33532c3c383acac2f2574a6556158a161c242b487c509021614a30890d121e239c92b84a90fb61f5c19a841f1101575639195d4ac27158457b5611874e562ab07c3d308c158362d9932f2839582e32784028d231a44a0d42f78d461cac17b5609872650fa9d0c35d2741581e2c285090b5d58161b2818eac070e447cf450780b6141ab00c03720d942de11c90b6a7cb0e449f2466b86ea19aaaffc0370005055e01a815692a71e144a944dd8e8e1372afec375278e4b5416d55fb871a3982af4c3612bd1548e0c295229c633034a4b8bf88c1f183c71855f9872228627eac3831fa951062c494410b5d0f6627583d8abef0e1c1c183811cdd57d668394971a5957ce1b587daabe3157c2b08a12abdf0da40c855ed867e0c12af5d42928bd57a6a6181909aff16242c585851afd55ee06b957aabcf16242c58b3eabcb4a0ca2f55e390c63744054837304ca0d447e6524d9f9a37441a8924ca813035ca04512b81f603e407e912aa24f0414081912687b301cc1ec55e18046006c064558dab1a16c28a4c63b0be944ce0d480fd0b6144b6896913301fe4522aefc55d0ab637926c6cd8d2bb6041489955dd81f609bc5a155db9b1a4662896c0f901f644b2aecc54d0a7e12eaaeac37705ed2dae5b595d50b12368e6d1897eabaf3e642d85441a882) (ReplayFast.packedGroup 6 0x189c4ac892708ce0eec00587c30f961e2c0918de314a6384423b847b0a3614846f78df71c1a381c7008563079210442c384d107aa16b4486888102fa05fc41041238c4e2564493934d120223343f588fb08ce0eec37185bf0d7e048a47dc00b0fa5048e4ac89290bfa002c3e683470f861f243e583531efe3eec49b81231f2a3f0c027861705de1ec40f98f9b27e2124c4a248cd80161b7482f889d0d7e3efa465c6e5216a089c8588f850c4e119c1dd800b0f861f243e586e30dba16fc85c90bd0bf219a4a078929124e4d34480904d113a3ea469984d5024643043d88a4b109a3842091c6690dd612d40e681cf14a6291c52787ed024522f602590b10bfa189c2a0854f104e12dc87e87830c7e24a449392ad269a3fa4480903711f6415244ec04b07fa4eaa153c051054d1f4e02583fd235d048e3e987d5024616aa1f3c54f0a8212dc2a483d309ee444c85c90f907ce003a3b1c00b0f9a1f2417794510e65137e862800f085640021f3c49f0f0a132c7b243138016154c2a0843d089e10ea0f6c00b012502e60058357068e07b40f9861504c9004e4a5894f1236212c00980b8844f1e043c587832112594c86041e38dc642e2095c07527a5049e005808e8103184494040359c3a53141f3400b80161d8c10c80350102433c11390c902561b7425290d481cb4f34819400b810200d409580ff1fc60864867821521161d8c10b87cd0f920394005904b024e1914494892f255a4eb4b2d88990926413c39d93cd21ae129c81941278f9a1f243c087911d7a435a005c081006a04ac07f8fe3009e03ec80987630432433c2fe803903ea4e3c9c282a50312064c20d9033269e22f446092b1108e049c00593be81cb020401a812b01fe3f8c02780fb20261d8c10c90cf0bfa085484580390c2e077486b93850f22106c26f864481031d8c113812b042a08641a9854f078218ec03a86850c2a185c0ee81e303c20204072831301fe03ec7f788cb20390c4e1e080ff01f6233444e8313211923361a9854f1ff6409c465d38f0136064c98d489d8f221914494892f255a4eb47f48899205222747e9489980b24efa072c0e501fe03ec7f78949203903962a9854101fe03ec072843b1fce4e1480b40e589220fc40728fdb129240221f8cffb1292409a072c0390f22191449492ad26860b3c20d8feb270a4062040c68503c2078c0ee861700ea18ec3b182270256085410c80e51132020410c82150256089c34286150c2e1d8c31d807503c60784072889903ba17dc01c87c92212440c82c805900fa20fc956934f059e106c87a83ef10a5020603a8081062742748248059119a19145d5878f21360fc48474081862602049d6892f0c8a2eac3ca911f07e243f244cd0e5211a0c4c87740e581ca439484690ef10861e4481a8645251a3fa2072c49101ca00e488490f51f924f42072c03911324274847878f01ca4f4244cc081275a24bcb2586448ec704ac01a82150432429484490b500ea1a1430b81dd03c643043c88645125e4eb404083c106a6153c07f80fb1fbe40349c7809b032600bc8d0811e844f00d411386170d0a429411386170d0a00d43b190d30432433c09581050f9e1f2444c841b084a1aac12e8fe2913317f401c8fc9269d1d8e10c8035044e185c3428467042e1f3c2a987cd0a8219e421d8407214a108c551851197121b9a113c12b0432085c11385110ec61a142fb88cb129a2264320494da16a4164082803908460164a6340798c8224a449792ad275a1c4c818904d020a01e2465c0750c764f8c46548dba126422484e93932059232e233863b00ea5052429cca519321a0c61948438a82153c08a93e325f91d8e2888679044e04ac01a82150432422c3b190ce8e2700e497c45118a22089c09582150e26185484b8763913258f2389c511044e04ac01a82150f9e1f24342908b21ae42948ec80390cde24a47f192ad2686106cb2b90d28d0b1f3c3e683c12291144601a82190f9e1f348679103078218ec3424227825600d410a82190f9e1f3430d82270a22433c88183c10d0b18542fa45118432085401a812b0c36089c3e787cd0c3a04141ee86150bea0f0436a90d487bb425c1899112844f089c1d8d089216a430408283138f220ec2113c5c70072108c9a781759182211c113412b806a085410c82170f9e154c3e685411f6e3e947d683c10c7601d42fa8fa90bee185430b81dd03c607841dc8fbb1f861e44322892912664ab409581751f7e0fc47d8843b25f2108c00283cb06261a1417887110c3e3abc3d38fc686271f2465987110cfa386a178c9330ec61a120bac6ad05e21b9a095cfa51f861e44322892d25d24c1c49492ad1f520ee403a863b1f66590424f93d11f620f2c002803f083610a47ca86dd1f7e18743e586ad0cd212d4375812b04260b7c18983a716d61442095c357069e4e1413f4035842e00d47d48217006a08647db862102ea3ecc10a8fa50f2a23c47cd805102563ec43228927269a46ec7ce80710dc63eec7d98fb70c421e543228927269a46ec7ce88f11f3604547d883d3081217f43e487cb0dba3efc04889371f2e3e5404d802f155e2ac4556881b10322a5455583cd8abe58720bac219042e00d47db86211f5204ac7d88175119624bca0786e31f7505d63e687cf079a085c01a82191f6e0f747ce871302ea17d4016802b00e2))) (q (ReplayFast.packedGroup 6 0x78c0ca84f883c729146ed85f50c56100a0bec4cd032a40a203fc65f220100ce00580330a060f44310807f05de0f6c3c0817d0a0e4cf447889271f364d3402586210b8d05f603f86170f9a1f24019850300160bbca28873b058e0f4431083d30f9e15242a79031211205f427c904d00c213348dd8a45119217d49cd863926ce0b9c862417d80fe185c019800b05de1b9481885a90a060f4c2048fa900b614a441e934d11f60c04862407f87a2188401985030dca0f4c00587cd0a821f243e5854f096e58ec0f1965d2182190c493892d269a4c1c8dd904d02fa128c818807f08123ea426a83011a660a9416290c50986422447d83110bc2247a0bec5030a9e150425b800b02fa37620f1c0330a06153c2a084b707a2188437283d30016141c22484c91bb2102402581e30b1a4ed43c7892711e24d342e3d1bb257e40a22c6c621128a410a264c49f09423f0c0f1904288930f4401985070c42112424f909d1f861e5403f933d20c2249c9a691ba88930f44b1d80330a06153c2a084b70dca0f4c0058dd9081201fc3e58e010f9237fc310850307a61f0c2a4854f09f237e426584cd0992131482490611f021e548ec8dfd25d624a498b92ad079615a4208885f12f2515440d8dca87a300cc28186e507a6002c2a485410a9e42d41e884b72212127c6ec840900fe13e482c84cd1bf10f4637290b50066140c1e9800b05de0f6ca28903b09423764204804b07a10f6e30b876287a31e0485a903b09424afc82c84cd272a171c44342f389964a4422441e38016048a03fc04b00164afa019c00b00660bcc0f1807f07b642c48478f890bf618843e191d91252249c49792ad269a4eb47f483d1206e3ecc1efc06727f10f6e1ed83fd03c601fc2fd82f30066002c3e185bf07be1e043d38f91218a3f1cb1b8929124e24bc956934d275a0f421efc5fb0c42119c9c18477074e190449793ad07be1e4484488bd1f490f7e31086411256222c3e487cb1c1237ac7088e0f0abe162447c960305110f6e03f862103c600cc23383bb00161f243e585bf0bf628dc6f08de31bba157c2c485ab121a243c4ba925728aa1fcc3f78dc906621f743348641103624a47348dde80ff00cc37290f522161e9c01986e5221643d485a800b0f9a1f2c2c685e10eea130c276905900fe1f4c7db407f80c200e403f883d269a0f7c1ed86252cce441a2c6c0330dca442c00587cf0f9a18e44dd85f483c7078c37282f321ea44243e486170f9a00cc88587a10e661b8c8818ebd00160bbc85a84932076010c30189431176222c45b934d0f420d1c1a985bf27061b741d39107126e02447f7901d2a5a08f4144826b29c9078e2c685fd0bf2078a2c6c03300161f0c1958929124e24bc956934d275a23144658f8f21820f443e98fc287a3188401c8159113234cc801934f09021634208856307a1232e019800b0c2e0bbc46590c5206223ec1fe8fa900b614a247dc7cf0f9a28e4466c6390be9232e00582ef0c2e1f343e487b10e66124c4a1965b0086505c7cd48c5a1fe43f430b879d0ec522f602d93be85e70bcc2df88838f7e593a35fc7cd0f9618e417a877685e700cc37283d321ea43fc310888321fa42c487a82f327261afc81b48838f46594a35fc00b0a821f242a782ef058a12dc87e84d59bc237643888db085e742c487a800b0a82153c2048827096e43f40919393206d048e02582c51eba0502019c6e507a6048c179803321ea22f4204403385e6048c31386e500161ee41fe888300663edc7e185fd0f0618fc4948927255a4d347f489011f363e7446582a68067048c17988830c4e1b9400586bf054e0b142fb861509aa19044948927255a4d340ac89010926598409f905d0066064c7e944d580160a9c30a85f7058a00e488184d520b2240446292ad02b24d3c249842b027e064c7f746bf82460bcc44187b908f6189c37285410a9e12fc466910920763fa445b934d1a66130c35f48cd80b6189c2fe96470c81227608c8db891071ee437290b52c76189c113863f124e4d34480904d07fa3ea469984c308f615042a784d5097e1afe3df852689ab002c46642f382461b9400582f309aa42d411387bf1bbd13563dc86270016135444e86bf0bfa23ec249966112923f0c3208927269a189c4414949892617f43138783094e18fc493934d1f36220e69984c3110523ee26a800b0f7215042a788cb054e12fc64e48cb8016232a35fc6e509aa002c3dc85410a9e442435f8c9d097e233615388cb8bc2114a35fc493094e598481d44d58a921cfc2a783d30a024f7a179c73f07a6002c2a4854f09ee0bcc82a84d71bb50bce091800b0a920f4c39f854f09ee1f2c6f18ddb0ea20bcc6de41238c4e1cfc37283d30776002c2a4854f1196048c87a84f72c8617f431f8927269a240482a84d521ea590c31f89290f9628dc6f18ddb0e9212d437186dd21f219a487d44d5801605f62d4840882471b7409186e50016232c0bf889d1f6e05f40bfd0930e7e0f4c2a4834f06a6153c82c8501060a135c1738dc082fb1b8c88191070c0624dc7f79651220e0d5c1a7901d04fe5772091c8cb0bfa189c23383bb00161f0c3e589591252249c956934d1202048c7c19049113a3e9401c8d332006596c9a184d509a2158c2088881121a16b40be87490dc61b742df90972136291c33484b482fb378c23d8e0c8247) (q (ReplayFast.packedGroup 6 0x1f3c3e68a390bea18a4030d0bd0896375a004d0a90f9e1f3432585f50db242f42258a40800300cc189800b0f9e1f3400480610c22088c03086110012180c0008043024200cc00580ab0202124ca288943116e23049a6884720da3ec4025840127561eac829890121e104063e687c90e661cec3c087b50f3e1edc15290e121e2423425082f2815704843e787cd0a82153c25f90ef0992129c521852880c300240008043024200cc189800b0a82153c0308617097e040431080ab272643ba055d2f9251a02aa080d0e52212108c2538de480c300243018001008600cc3e687c90202188432089451252124c25084a7255a4be403041018012180c000804300660c4c1e9800b0f9e1f3487284231baa28f49a784071176012c49a81f1047a4f9c5c491068013000401987cd0f92002487486150dbe43943108945092612842538061a1c2592487740098002048401983d300161f3c3e6800928a2018430b83db0f02040409184a11bb2290c0f141238f9e1f3487a86490cbe28e42fa41018016154c2a485410a9e1884478875521f2113c04b406180020484004945100660f4c00580610c7a100c6ec84a1094e43f2030c00102420024a28803306260f4c00581230b1a129c6ec8a43080a100c0be83d08013000401983130016002403081010246163430384a71bb2290c0be910307a209b20bec00b0f9e1f3422786150a523fba091c00b28050406310866f00020024030862127261632030c7cd0f92185cb244009800204840198313001615042a784bf00c2040400481231baa14846f5412380160404004817d08d2048a0bec17d1bbe147c6ee417d8a42147470441239bea14846eb41018a2a144c6ea8ddd08d2375a004c78100161f2c00481010246376c28e8e0308d237c2091c7cb0e86378c28e8e0d08d237da080cdef0e86379a004c61700161f3c3e48101089e1aac11e96692216400436981030012448a080c7cb220646040074061892618844a2400180660c4c00585410f96153c08082ef024612dc0be8001084a375451e8def0a4214546f58de70e8607b497b806083db1f3c3e686110a510186b34910a800305f4005810105de153c2a08123096e124c01983130f9a1f2c1e384b1000219e42118dd51bde0f2c2908515255a37ac6f389290e8602ac88585c90dcd000600582ef078e12c424987cf0f96018415382c50bc218548bb9103047a0cac494892712564ab49a6888b12860f2c0008459124a443c23594050da1018600582ef0b1a0f1c258849300a209a40f685210a3a16a422792bf00c116a684b91030f2218846f592eb1c1211a498b426984d2425c7dd91030f221dfa134c00b089e3e541348fee8b1b002c889844f1ff512c62fe860722110f1e249800b05de12c42c683c704da113c30391128b1b002c9cb426d80160f1c2278fbb00b600e40ac810504d912c6308800b0f9e1f34111c4230b1905f6005810105de048c249805100660c4c1a990ef0c0e12c487286110446458436f938921d216a42158fe702fa3ec402d803902b22304423807d01f6358480b45a98f9e1f342c6cdd5147a14a632585f4896300cc091849302fa3ec4134c2690155048e005810105de00cc18983d30f92048c877817d1f62016c01c84b11fce14a487284071bb237843849637125e4eb444f452980160bbc87787cf0f9a1f2430886df21d210ac2648ded147a37942fa87090c9e37aa258c00b05de00cc877860706260f4c3e787cd0f92113c87484b10c221324202852914a21122294c7cf0f9a1eec32585f514861c2452644c98f9237646f0849f0e1243843dd8dde89630f4c1dd87c921ca101c3108dd9146e37846ea86410e0619ec92444a38cbe100a1e4c03f29b105f6005806726e5048e005810105de05f4211842502460f2436f83d18c22002c3e787cd22260f44224c62f0be90f4651c8a430802127c87c43c9801618443e787cd078e113c7dd8039020a1b048878629131a17d21e3cf951fe600e436981050d823fda091c4250846002c177812307a237641e383c903da11247ed8ffb1fde3e543c8805b2c6e24bc258939e8893002c177844f212e440c88993b11f7501867f780611fa50f4621181230016014401983d3080e11247ae813c80c3018422c83d1122e3fda224c42500160bbc028808900aa018c0c983d19fb63fec7f78fcb0f22113498b4301a7d63fca091c00b05de00cc1e987c9054e0b1430a911309aa048c203417d801600cc1898c1a820300cc18983d3001640d41e88dd502fa04046f28301206e101424f882720850c0600587c91bda1ee482187090f7e37aa0bec033206a0f44189800b0a82153c24984bf28a20c040be903a87a3002c2118425207e113c7e743018f6a1f2c6ea8deb1bde14546f391810e8641120bec62102fa19bc7e7417d8bfa002c227903f08464744a07410180660c4c81a830102fa40dc3e687c92c9200cc81a83d300161f3c3e683470f920d4c82182d709aa07cc010804b009e17d47cd84071f9e040431490408603002c1a385410f920d4c2a786150c2e549c81f9043097e108c6f28ded0e2236ca0bed02d00660f4c00583470f920d4c281945102fa185c30895272086100c26a417d8a060f4c3e787cd0a92153c0be84f7208a132c3c68a451bb638140f1d60b0be905f60be850307a61f3c3e685490a9e) (ReplayFast.packedGroup 6 0x424261816107de44240d1905921ea01640ad86ef059d015636e8122806b24d434340158246005401a86dd217900d600a8123006a000402a81270dba3efa01ac015024600d400080558dba435201ac123054e048c02a83ef00160d3c1a9863b092200d202ac3c1002a048c00587cf0f9a039430d861f0bea185c0f692ad03c6191449793ad00aa43fc44c819520a9078e0f1908f0f2223120f6c00b107e24a43228a65032a078c44c905483c71e3c3ca909c81cb04ac2fc8bbb025617e4320892f275a015436e90fa80ab04ac2fc83c900720b3c44c8271277e078c02a83f120c1005609180e5002a049e025806907e6049a00ac12301ca0f0430e812b0d5a17e40058357069e07b47d48641124e24b4497801525d24eb4125863b1c3a01d434282df25ca4b0430b83ef09864304858965d27d240c488c93c500a23f7c82681151c750a9e00585490a9e18ec70e807523ba0bd497292c107de13ea136c3ef08f909a6162917683db07b431e8bab1256222c49492ad0246039430e812b0bf2002c2a087c90f96153c1e581d7128a10a41368f9b05de09a49e583ef096d09a66ff8dd91c021a0c1f7847b051237ec1d3961d103d07b65d58929255a048c072800b03da4f2c1f78fb323c2127c7cd82ef1f8507b65d589271272048c072861d0256002c0f6826d27dd07b63e587c90016048c0958bab1256222c49492ad00724d0c07281ed01f610a420f89270c3a19a400093cb0f9211ec153859308c209a441a8e0b122616c2153c9390d7a09b6135824a84d3164c23088d7106a495c4898fed0b6222720f6cb5916b61a0c5a786b70515039609585f90002429449b8fe3175624a449792ad275a07b47d681d709262264827826921ae3fa4072426980161f343e4861705de1ccc81991e10f62432a0f6c001214a002c03383fb219607b48f082ef206507b685290d71fd24fe4819412b800204ac37190d28257020409581e982aa440a095c6dd025505f69e8928d2cbd04ae0cf817d001604ac887844f086e088c7fb8fbf08ee03fc5a5412b80162eac494892f255a4eb40f4812b007200fc7dd888d1fe504ae0f4800b03da07c430b911327a243e41f7812a83db012c0278fbb22323fca0f4c00b28d2088c0188498833f055485c417d82fa0554b1f417d82fa0554887417d8c3a24a495685fd0782002c3e783570aa61f341ac83470a9215043e4817d0c6e4d54a2c861703ce0994889888d1f76223c0ac90f909260fbc26a417d8782002c1ab87cd068e15241a7854f049618ec70e80750d0a51640f493cb2582099471d83ef02c213ea091c0012192048c87481558c2a1a12091c0012192020433c86e702aa1f343e7800121920f0431985f503d2079c04090e5033e07b487781232152002c3228929125e4ab49d68fe9206a05f430f90f100ea0654829889927f23ec20bed0ef21524ab47f4903521ca17f41dc85410f92153c134817d21c212dc9e8849f000a0f2c6ff8db70cf653d2134ce1d069e0d4c18280751085067e00090c9010243940f690ef0246055411e90a90bfa3e1c00587c31c3a01d48ee82df05ea414c87886eb0c3e067c8768917202e017431f8927125e12749d687570986133c49190e107ee3ec401c83e8833f187c37585fd077219a480589051252249c3f687eb12664ab425a849d27ce1a1c0e68005039e1d5c20f84290faa067c4a141ed8002078c86441558002432404090e50626002c0f68fe7044643a40aa90ef03c7185c3424155a15217f41e492ad125210ac1dc86ff0246402c876863304d205540f142698f9237b2111c7cf0f9257020f6c00121920204872800b009e07c430b90ef0bc2113c87490a90bfa0ee418987c903c6309c0aac7cd0f9607b40aa90f083db213c375861f124e07b46c88a310cf6246a0f6c67d0d0628ec48d41e3a1de42a42a087c90a9e438425b849f1bca36543418dfe82fb1f343e5815589d25912091c7830f221e3c878908d0f5a4382080c6350da102ae031800b26e5018649993e680bf0e442af8f9e8067109455a40099e2a2ad4294400180660c4c0058001215202ac81882ef001242d4310963b00c23f7c3208927269a017c9e1900c80bf017c226892480c302a4004800b000202ac81880510066018411e824d28d242e2030c357068e04040308d8f0daa0992080c3d307be101a055c033000242a400580ab2172113c7ef81030daa42f42258b4e80c3018485440ab824200cc000831300161f3c3e687c90cf200240558a391bc237543418d8f0dce2e2400585410f92153c30b81e7097e135486040ab8002002485a8621006604841e9800b080e02ac2f086170202431486090b50bf2190449693070242211481e88db05be1e4415783108203000430b90c10bc2002485a85f90c4200cc8548641124e4d34090800b068e0d4c11389010202413448b8453201a549c46d844d055e36d2055c00900660f4c203804b0806000485a85f90c421904493934d00161f3c3e6834706a607cc05590c5044e24048268101171218d452684532b9904062fc862121521904493893912520eec85e844b0cd21ae40aa8a3f109902ae3e787cd119a0f4c01980090806000485a85f90c421904493867906260eec00587cd0f9229444c18a3d0cf6246c37387a70b92293428a87010e664302004c0010066002c30880092152)))) (q (q (ReplayFast.packedGroup 6 0x92c2b6853b015a16c4487925705ca19e44318dd10152110c4ec804101ea2ae405889a0815b010412582f313b20f1413883132a162b7c0f48eec807701044ec83c1007609c4251403b849601044ec856d015a00ec0ba853b0172453c2d840b987820f142c285870b122b3c05c8ada815b092c4ec856d07820f1429080f50806243c3d285b10b0616142c384f7159d00ee1e0824b241e429c854804105e615b40c481790fa21f141db858124da160c2d8890d121e218c92b8a251ba203cc172803b0c02277c056867b0842220408786ed044e126c42a84831596261445c83d70fcd089e26884c5242a1e9c90840f58a42089a05cc51b01e9010612582f306da15b41e189f3065601046e8886510c621a4468890f12e616c417285370b0e19e421789df275e2b5491f8aca808302a4195824b05e627cc3e885e7078617cc02080b905e22ad499c8733058a2b2a178c24b05e627cc19580a9008215b42c385b1121e495c17882e4817315b45608ad5087e161c33c85b1254a0b92020c0b1134e092c17989f30ada0b3c12582f313e602b405b80b5016202a4195836d0ada05e43e2890d121e218c92b8a2501e60b9491f88b502421bfc3808679084226744c789930ff60f0490790a7215217c42f685e7076e17cc2c38881008202e40014041821e072c020887510420f5442c432b8656092c17989f30ada3744431890f059f0b3c2d8432b84960bcc4f986e313b20db42b680a90656269c23b899b133a161c2d8890d121e25d44319257144a03cc91f81210dfe268425e85030a2a268c1d488f9131d0ea692b856d116a264c0c492771322538c4d6880d03910cae05889d908ee277a180c50b13d10bce2e290a9214e0c02162c7092425092e4ec824b05e509c629189f2849709c41d4824b0656243c1d485c305890cae28c89f28497092c179c32b08ce495c172886305e63742195c90f06560ea4281856d13e60b3c2d742c58752140c2b689f3058a16ba195c4670656277a1d4c4670782100c33189ba86b30e1c1d6432b8ae205d2189c9a502322a22180c5b90b7a49b2179c0a905e319e421f89de859f161c4f242c58b0e161456742c393f214244f642a793d2142c4fc427186da218c92b94cf1ba109a64ef824b88d22792113c86324ae4334512422388da2a9a0f6d28305c9067e1e2856f033e07a625c81e38dfe04849f6419f878a589a0bac3c3293610f433c815b815251220abc49f09424fb20aac4772201053e023840c8257181443b4011800657fc00841278c3e17f43c4814e8213016c01b83a8817317d44128021274d00f6212803c815701144a14081a376412203cc3e109ed015eb21909f21fd01561b6927305c9005618c930c8017170c4414009889a112c812400590360722000c0010016387416f80750c7602040028077002a119c1a78353001204149e592c1081a13ac274851520b20c140ab903b00a20b148fe80b880130024002801500aa05d43894055802a00043428617010200141d88015000a041400480010d0a17dc005824b04d638748ee82f5218a089c30f935f00f208f4134400980121f343e780010782015488786330bea185c8898005217200e40409103002a002c125891704d64084082805700fa20fc42093ad255a222c49782cf051a213c87c83a7001e0b0c1ee405580120004040805480130554000c00500ee005423383130002002c8528009080e02ac869844f1fc610946ea40ab80024294004801508ce001403b84070626002c047c4231ba900260028001214a00e400a86df21a6180c211934f117624d4004823d27ce1b6486a40098c22002c3e787cd16a600842244005802a119c18980010f9e1f340028611010242947d686df21a6108c36c90d5001202ac0914005800a000400a90cf011e119c08486e68247114480941098002002c00a90a5219e023c869842308ce0c4c48b901301fa2d32047c001214a005423383130016113c1118fe3047a00fc212892111764ab442589292746404c48b8bab21a9001600a800b000a048c0478fbb1f52113c0cf84471f29023e034812b02b6067c0478ff300164faa047c12b02b6023c0cf90f90f9a1f3c1e0910f0c6617d430b9113093e049c00a846706261094084419f8782005400587cf0f9a113c30a85f50c3618cc3378ff682b70f043e787cd217242f430a86330be904ae0cf861d002a17f4047812b0c7e24a4956892100d2002c0aa830082570f0400a846706261f343c083db02561e3c3c49113224a088c31b945882570f043e7855306b215242a090f921fa18543c1935521fd049e00585410a9e514417784b6811f01a4025800b011d048e0f48005801600140258069011104260058de481cb59043c792ad12524f6a047c3f7011d001607283c1002a119c189800b0f9e1f347db8fbf1f5217e431983b9084617d430b8fc30212048c9ed8929124e4ab424e92f92c820f2c0028fb305e2175c3198e1d00ea0b7c96084c309d21d5c7e341239f6e187c7e38dd51bd61e9c20641098f061e3c3c88fc71f661eb47d240e58cf2015635688f7002b0004091801500aa039486781271f6d03960408fad07fe58e202ac0150246000402a86e5219d0156040801500aa441c85a81230256180c1e0800b06ae0d3c49b8fef009e092c31d8e1d00ea1a1413f8e3b25820b7c972861726d6) (q (ReplayFast.packedGroup 6 0x404c25390d506ae0d3c13f824904de295a2e0c00900660f1425383c30a9215048118625201a106c2ddc001200e1b942d6901c8067129c0048357069e11dc13f8aa7132e036c53840098a0615043e487cb017227cc25383c1078600cc21d8679001243b486485bb202e117456d8ad914be16242af836b092a16aa2ddc033024715041e1843d004e00ac09140098a820f0c019843d004e00ac2dd8009024718446f94009894e002409145bb8f9215041e18033087619e428187cb017227cc56d8ad914be16242dbc55f06d614de41887dc8067129c1e087c9017227cc2f885e7004200ac35580cd0496434c88790b921d23fcc22580328497008401580cd00021f242518537000642a41258fe68a6f11a4236899a89472b6455a868314bd0f5e1ab8536817302e42dd88170172170425381bb037a02e4013802b0b6e03b41eb926d0946048c00490ed08ba405a091c4a70782435409190c889bb000412f44c5947a29443418a32894f129c256c9f30b8602e2253c5d70b4a33a431586070b121b742e380dd0d5a1b6436a881510360ed424c901f0b620cc41c98391071a2434487897524ae1fbc39f863f094e06dc26e84ad145a28a450e88b51186286a253c499004200ac06584a7252e48ac28184c5005a1f745058683140918fe2c4863f14fa06dc0168a068cdf140c03f89d8895b126425645d793a618ac30385c70d5a175c4ef463fa8d657e43fa44ad895a16c2319caa708d22a8a315c5c704d118a60a081a08c2306dc076460781ba280a2fdc58715b517e61e083c5139a27b42cf81670a0117b6356946c8baf1574a3645c9871a407a262c49915862bd45098a690b1213122e3c3c30b8e1b7436a95a08b8f0f5436e82f28b5b17f402293fa8b53140c285807f094d131626285aa8b1b28cc51e88f914a115de3a184de8a6f0004130452986d209340c8451f8b6616c4285858b1451137624c81b7093612b42d884d18b12162c51744ad921a243c4ba9257143e51ac1788af4893700041ab834704c1111e1e1857d018e10f2215c5791dd90cf606c8ad881bf16b4468891281bb201c40084ad0302126c3e580dd0afa1164223859d01be157c5788a2d15b22bac4d583850a12405206fc49b095a03740c0857d088e1f2c22c859d07620cf406f8a292c5a269a06fc49b08560e14b1689a30a1251fca3e80df029a26444ca81f7131910ae24d8a17050e262a06ec0dd13bd0cf624d84ad15b22b545108acf070a0cf4b0340dd893203744f2433d86c6243c48c92571072384ca6588b50c120eb456586ff150e2a3c183952485170e8c21540dd893612b40c087cb09a2111c93687f90a3e1f2c0c0926d0b3a111c2348587093616c4486925111da03745168aeb0a1a137453e8a9303ee294206ec58708d216c4487925708220f143e283631c26532c3ee88b528be1bfc380867b01ba288c50d822f826e12fa06ec5870b62246441c8609121a4944469817b070a58b4ac081a70a1a220406e81130516222414a822f0679147e234858715e228a4ac085b101a6037c4878a7b24ae517ca268a6689a312b42bc84690b0e126c2d8890f24ae27e44fe8e1313d1132699783ac898b565448744b188d216c2256c80107a9129e508802d15e1128e506802d15b1128648692511f8112769b6890e893720344e944998abe15745614491a59216b223dc9a708da2b5222cc1810afa49b2229c9e508da2622227c4b30341113600093a6888f1f2ca8042f38af60bca21bd07711d612b21d8c3c30d420ec2215c6cb04fd10a634f903888434974a6943fb870e0fea20fc3c52ac110061be81a087bb0dbc1ee43ff878a1cbc2bb84be87f70d749bb941c87e31f240c0857f24d90fa67c68ff887bf49c40c743dd852e0c5416b43db88d223e21ebc18107ab26c401689fc87a32b940168a0e87930e1c7cf43c7828e1cfc27e43b7931626742868990876315f406384428753243c92b8fec865711bc2d84313a64a16aa05cc0b913b10bce1e1947685e32b1ca2f8a6a859f000483e9103221e46f47f942c5955e00b45044271a4fa384a127c59909f1092e127842b14b9089eab6897083db1c841e2955c83d3162c1c5958c82eb07b45124157abca3f7207ac0270042022a020c90f0b6500ee0e681cf105900b601d89f30b86092c2de802d2c9a05d407a402d808200b40ab89e8833f03641a641758b8a437207ac5b924d902e61e08027004211ec2028403015b198c044404193b2010428e819e808327cc01dc24b0ada0b3c01d89df13b2243c43192571ba20b94054867921ed00ee016803b121e218c92b8dd108560b9201dc24b0ada0b3a016c04104960bcc4ec836d0ada00b40138021005605d4056803b01ea243c1138ad1157a26942088b5f0162473201dc0ad007605d4020824b05e627641b6856d15be2ae405c85b1121e218c5af89a0815b00ec0ba804104960bcc4ec856d078a02b40f480f312e220dc4698a2502424b0c56f8227817216c20f4c03b015a1bfc4f485751dd902b64ec803b008214844f4403b8076276423b849302ea010412582f313b215b40c481790fa21f142c080ad017216c4486890f10c6495c5128dd101e607a41724175849615b40bc87c5078614ec2c180ad0b622434487886324ae28946e880f305ca02a433c844302ea07a624d88810842277a0bac3c30b06) (ReplayFast.packedGroup 6 0x50a1d8cc17067b30941878c128667307c9448c2285e756bc64842c38012185445f407b801213fc03d42a786660eb214ac35d061258ca134d3e5249e1432111c35d2c1907b6183915881bb1ec406a40b9852a1f9203fc3610c1100ae3a19454801312b41e289b10056140c004842b054e20444fe95c300560a9c06e8a0313b20cf428183b10cbe119cb0e40098056140c004807f054e04dc20f407f8dfe0cf406e87230e5227f450195c30b12532c4b888d308a616c2004c6ff0bce17cc05c800907e201fc39d400981721bfc01585a5001201fc4f4850507a227b205cc02b0bce17cc161873504460fc42c1859f0b3a0cf401585030782280c4e489b506ba534c1db88aa80ff0cf4015850301ba07b450189fd13b216242af94cb12e2234c2d8846700fd00ae00489d3078a26c430389890172586c134802b2c623ee42d98ae52b5a119c179402b8b122434928897528aa479401589b5033e2792134c0b92c3627f44c480b90f020f0c11183d50b66119c236826887ab0e1c486891912ea20e48f283ad050a0d745378a8103ee28d2134ca8706ba5834179826887a3167c0e340b98012274c303898901720a1c4df40b993f20a1440883d1017227144dd81f7070e243c48c9257107227f44e6855f06c6532c3ee83ad0dfe19e41848e1513910f461e289b081733ee42d980b909310f1e2b08fb9265e0c021e2c5a500124b2a1e1c13707fd0ede928897524820f1ca2a433f867e4b121d8c66f054d0cf600489d286030d841ac42238012274c4fc830f139102e62338446805b0e54016402b894e1cfc8868a030e8617e2013c50b292d002640a83d5102a088c05c89f301ba00241d881b709a20c04486925112ea00242538027005603b49bf83b7067a2b6c53f850d145d0cf619e8a211d1a29da19ec19f27ca2862180c2690b61088e00480b913e612641d895f082ab1624195412386264792004c0b913e600244df89b1131252344f2402d862a4f52004c815103602e44f980dd0012570c0168467036e0f0c4879257078a11dc50f812315aa269c5338ac111522bc2091c2232b860c040aa812307a20cf44d541238246263a1e8c36b28be48fc55c43c594b62abc556951d15510f0e2d8851f0b16288a010c7092be500261e18815030200242bc926d004200ac06681b7220a02e44f9802d01ba179c2f983c508fa168c28a84b710361cd21e1c1b7005a119c05c89f3004e008406e881508ee022c4dd84590a0616cc487925707a2263c1e189aa87a30f444df4459902a15e42f385f3078a12dc25c85cb08b204dc39a4459864a51721e8c5b3121e495c1e18af5145a0bc456c43c38af20f0c1e2855f06d657cc3ee86ff0cf2439c25f42c58abe57ca125c3b50451048e06c8a5e81eb4c94a3040ad81ae4012016c9bf005a02b405c89f3078603d421e843f267215642be857b0cf2037411183d10b52048c2d740f5903600b41628503015a20541e1802100560324ad08679017227cc07a8af108f6157c1b584950b6503d601682c5017227cc06e80ad102a0f0c010802b0192568433c800908b2092c2c1850301ea179c01385f30056167c076851509461ccc5748af515b628bc384846d01b2467a162c3c1004e0b1420144a381ea128c2db8ad8894711b42d9890d121e494492b819f145a157c1b587dc85e30e4c80a424b836e168a091c90f24ae048c4fe42238b1217ea091c7dd05ca0dac50240f5931e16dc4d5402d817227cc06e80ad102a0f0c52d8ab1155e16242af836b132e00b450495a10cf21f744b888d30abe088c2d840ad817227cc056863301ea048c056824a82471b7c091424b9546296c010802b019a48a44cb40f5815a205430840ad817227cc06e80f5078220540568405080e140c331824a815b008401380ad0245092e2c6858914a9055671c85af0726243c57a925705e1048e25385f10bce1b9c40a86aa81eb02e413489f2801302e44f980f5001209a42f887c90bce1aac12590e88013129c05c89f301ea00241a78541078610ec21e81550f962ac43e48aa7155e157c33c8a5b06d61f744b3897527ca29c41ab812304fd05561e0802702aa0b16202866327d503d607a80b913e6009c01582c514b6265c0768aa7291a06dc50442c581ea1b9400485490f921f2c2f885e70782009c2f983c50056055435585ab01da16ec40d84a3058a241c27b84c5005a06dc50a8a0b1152137c533874314c513163e487cb15ea2b0c578857715d503d61ab834f094e09fc372846700121f243e586e30b82171c07a815509460b1431284c5050629f2312ca6b14ba295c20885d787221adc06d9346898b1a0c1418a72858b266c4d58683131d03d652d8a710506265a019c00120ea419c24f9082801303d401980090f92009c015847701da06dc16240f5801217c43e485e70d5616ac2eb86e5076a13141fe80f4898b00043e48229098918465518a5b0d062aba2ebc6e50b77129c16745ab804200ac0664033817227cc3e48033093217c42f386ab094e0024233850300020d5c1a787cb074e1704372827f0b8e128c2c385ab121a2354308862508ba401c80685bb0492175ca5f461180021f2c25390bd2102441c3108249297e16b42ebca6b2a9a295a2e3c4a706ae0d3c13f910f204211741378a768b830f042e340338782170401990128b8f434c1e0800120d6))) (q (ReplayFast.packedGroup 6 0x416a02cc5410f92153c02c408d8f3a016625c8736806f423c15690fc806700cc00580010f9e0d5c2a987cd068e15043e48059012a023401b86e50f761b7c13080971b6210ec0478003211a0ab4877408f811e1f246ef8de11b1e1c2c1249112811f0004833808f20f9025e00494f6806f1f243e6800b012a023400087cf06ae0d1c04b803701ca1834130854f0a8212dc00087c90256042426a90828257153c2a084b70f92135484e41099b1e092487c90b904b2444a072c0090f9a1f3c32485f4806f002401b40978016025c32c87c90f9a025404680970c1a4f2c0008357068e09843e685490f96153c48380e52116432c83590a504b2435a072c00107ce11647d090752106419c02d8946812f00243e787cd0891025600487cf0f9a0d1c1a995b5089102363d78f5e80fb000403e906321060abc815407da6b20ab4158902c80b300cc10f8092806f194432e4033801600041a383530066019c01b805905a62544000907906ae0d1c7f7825f048e30b202cc0330087019c22d403780660004033907921260aac22d903a8067000483c9093068e0d4c114803305aa44241568db080674f2c00090791f6e00dc1149093219e016c85a860b0b9e025481d8fef0066442c76b817e806700240009079006e1f3c3e686390bea184c095910280174f2c03e800b00660c1c0008357068e1f243e583b500861b8c18e832304c2329c643838702e60eb445589751f8a31d2005c21d0066016423385490f921f2c2a7800b09ee3cbc79683b50b8a010c77b83cd1e5501f600587cb043a00cc6f187c91bc2119c1da85c5008637741e68dc880b31ea435f4043876a17149c1403d800200f4215907c807b09241238ff280670874000803320f2439485a860b007a08f40218fb7020a04249e590ce80870d5c1a3800103dd00f610e8033216a0ee400090790c16011487280430f9e1f342a087c90a9e002c87a86d5220e00f4355841b0dc23fc445b88bb1182237c41781d5054a01f488484b7093e016203ec7b30e69016600482a5000241e40e587cf0f9a1f243e5873b1e4e3ca42fa91090e161c1430d8f251236206c3578ef5050e11c201ec21d21ea000483c860b008a3e2c3e185410f921f2c2a786130d3252c488493d1093e23047fa8dd91e2e3c9c794882f047e0914a2f81d512ce0aa4a3a87e51e4a0e3418e8ece8067010c00087cf0f9200cc00190a9008a182c36a90ed0c3a00f45d585ad1252106c95692fb0d5602ac0ea8613092643bca3a817d07aa01f4870403d8002000c8548045047a23f497d8929175500ce02180e500b21b54019808d02b100ce01e861d0a82153c04b800b006612dc10d8dd8812f00043e687c90f66184c399873509260b244a2902a807b18742fe87cf06ae0d3c3e4803d0b5a509420d8929124e4bec424823d0d56184c04b933704fe0f2c81380fd04de2dca1e5c04525f6075495680ab03960ee43e487cb07aa1c1c7998f210d5e246a04bc5fd008a4bec0ea92ad0156154c2a485410f92153c7fd83d502fa1c3403e809682b30004840803d1fed016602180e500b2056436a8fbe82b300047d080450bfa1f3c3e4861d175616b4494841b255a4bec055884903aa08f435586131f860f540be870d1f6601f63df8f3080b3010c07285fd0002154c2a485410a9e00e408283cb0daa42045d586c1125224bc4b292ad275a18ec342815900fa184c019805907b2411a1e5c1051f261b5425293cb21a90396000906701ca091c7ef83cb011a3ea21e5c0010796419a072c00120ce03947d483cb820a3e4c22340e586ae0d1c00080e503df097c046c047011903960728fa90436363a072c00120ce00dc47e86d525f642f4494861d2849010e10e800106ae154c1a385410f921f2c130843b0086419c85a90b90396181412480e50c321ecc71a8e371c5a29646c78e330cf6086c7d486bf006e431447e861f0e8207ba072c0090f9e1f3428840438a82154c21d821d00020ffc0218619083e0f2c07284530005039600483cb00021f3c3e6842308a61b9c84185f501ca18c483a90850f7e1e0c78c43cb80020d5c1a382610795107e00487cf0f9a107a021c21d07fe15042a9843b00020d5c1a382610f6611ec021861f092a108c71682490d7e421224ac6bf21e111ee0008357068e098410e83cba0f2439412484231c59010e301800108a6000c21180010f9219049fd892900864ab481583cb0592124c39b44538c06011412493bc87ff00043e4907d2206011430583ff0f66114c4ac8929255a4bec05581d509260a9439b44538c3e1afc00743ff8012440c00087cf0f9a186488983ff083f186c2fa43ff800241f430580450f9225640be892921f24ab497d83d50f7e02ac0ea870d1e61087600083570aa60d1c2a087bd0c5e08740b786bf0dbe4e9436c86e504c210ec20f911d05be114c23d910f20fa444c007905d0c46002c87c84cf07fd11ee00084590006420c842842300163c643c2907488b309246c744538002431483390b9218209240058e330f0a42c2223d3cb214910ae1268fd6883f087436c834f02de15240da8357069e09fc3e583f087ff01144a943f19a62378c6d282691bad0f5602292ad25f602ac38881d487a338dc3a28e20828703e40a143c580924d221e1c46d24890f06004826504c2026c96f43b786a20d0c1694143848e) (q (ReplayFast.packedGroup 6 0x8c4026940109a900f61b783530f921f3400082d5007a0f5c30984d106de0d4c00082d3072e0d5c01e825f1dd604c426f403d903a0dbc1a9800105a60b541ab85530f9a15041cb803d03260044067827f03961b7421d403d86de0d4c00082d302420b543e687c9103600f4099804902721cccada8613045214da01ec39706de206c1a9800105a6048400582d50f9a15243e487cb05e204b4098811503821ccc0da85f72b6a184c01e827d0dce0b3c27f908703ee0ff41f995370a0e4dec28844ff8f92147a178c39706de206c1a9800105aa0d5c3e687c905e21ccc88281c109fe15de11f827e85e30e5c1b7881b06a6000416982d506ae154c2a095b50e62184c09e803d088606dc2bb8067005e029c13e82f08aef00041ab87cb04522d046cc8d9d1b2236546cb8d2f0b1211bca308ffd121914de01e851f9b32366c6ca945319c90bc6005835300020b4c16a87cd0a921f243e5854f038204dc39985f72b6a184c37382cf007a0bc40fb90872a6e05ac1fe84fb0a0e1446661811916c9141e7f590b1126e43ea178c7cb168236646ce8d951b26365c697850b05e113fe3e787cd0155137e000835707ae097c26ac6d50415134640d8732898b008c00d80ca895b085c81e44a78ad602c4af444a58d5242ea251c2390d21127e0cf92c9078512662c2841e892b12340af84fa890300a4012800888f71db43b3808c88e3162ca04445986fa15fc09a948288a716242ad88311fd90b0e118927b0586097a1efc36107be0c02224c86324ae45ca223cedb10c111164319257144a49943ed44378e160c3cb0b425b8ace049421b425584aa096c1ad442b882a03ba20fc55b0b5d006651280191ba10ffe061843c87e312042c284da87cf1bc43ce877a813f19b404f83ec80130024ad143d9801257f21eac0091d010f4600495a68797002496a4355801255da1a3c009227d0c0e0049578859300249e342b180121c5a156c0090fe10aae004955285530024675425980121b32122c00920e108fe0049302843f002491e421d80120d52105c0091c7507be0048fb48397002446e417f801251620bec009205d05ce004875c82b30024a53412b80121a2a084c0092949040600494b281d70024a4c40e580124b1a070c00926d102ae0048b888123002499a408d801217d2017c009005d020697285e907d9004e009871480af157c2c48f9f0b5e0cc45bd40378abe525a019c55f0b1214da008c04d01c1002e04080330c7a002c00080370452004402b87cb03560fc2040c0330c7a002c00080370452004402b93f70c6a1f2c6f18da52796154c2a485410a9e375c35b90d521023efc81180fb1f25015e019863d0016000401b8229002215241a787cb06a6015c03681b507e100de0338011001600cc01b85530a920d3c2a0854f010225442e1845b2546022c0e0801d28dd0206046830300ce4f2c04081ab01d502060408001012243548409123213617fc4a8878b27223fdc49492fb0fc5024600080ab1252024497d906b0fc625447f140ab80021914a1290850f16418a048c0011252249c97d934d0122401c3f189511f9502363e787cb02010046004800b006600dc008863d0002023411485030f9e1f341a387c90f960d4c6ef8de11bc6170c6ee855f0b12525c2d78dbd121e081492b85f5116a36c4acf852c811b00dc00893cb011a019c2e189510a5a00241ab83470002097c03387cf0aa61f342a087cb0a9e116c04981fb03ee17d43bb843d097e184c01e8e3307a2137c716408d80ce0d5c2a987cd0a920d3c2a087cb0a9e16fc36e827f0126254422d852b03f607dc9518777038206ac280401180121f3c3e68011011a2e22008c0330016153c2a085490aa600dc9e587a70f62170c1ab834f04fe01b4072808101561e040088001068e0d5c371881b04c22d2c6e482871b1d0046b1d80011bae190c6ee8b4b125211b497d908d1f62004487740ab806e1ec43d3800b00664f2c31e800106ae154c2a4834f0a82153c0fc8229015609fc2e180e588b6254495181c1097e06acaa540ab80121f343e781fb0bea023636a80330c7a000401b87b10c31020630f861d2245015e99483050415010e08a93ba806f00cc005804321624f2c00090750bfe1f343e490cb00ae40449c882a5006e24a495692fb01562124249873b0c26092487c40438066002c9e580430bfe015c0409089214a18849c88929124e24bc97d934d275a4cfc8dd9601206241341e28fa88103015c046908b0c4217fc283939111e23e944948927205a04249a6808080af1f342a487cb0a9e1e044838056811b17fc3e685490f96153c3ca8259011a039428390d7025601142ff87cd0f924ab497d80ab1092075424982a50e76184c12490d281cb17fc3e685490f92153c7d68fc320224e441528929255a4bec0558ff11092124c39d87370c261e747dd84f71f8e1a0c2658f2c811b09642ff87cd0a921f2c2a7808d21ae0394095c9290db643643ce890681cb096486b80450f9a1f2495692fb01563fc442481d50926106c11e82a50e76184c42990d2811b019c2d382590f2a17fc3e685410f92153c8089391054a24a495680ab0926116c821808d0e76184c0724109822a012422240438002154c2a485410a9e419c4b286210002418c3ca850711e23e84021902a81cb40fc822861f08a5025641c808f8612) (ReplayFast.packedGroup 6 0x1e1c2308ad28edf1bfc3ee8679212916564e881bb09b226ca0d4c3bb077a165496c81a88b6b16d404644d9902613623b1c3bb077a11ac2304717826e4962323c36329a5136638b880b13f61364323838506c6280440c89f7130e1d8c9288871115625fca69878d28a9191e32389d1101e2802323c3930b2e27443e2817b077e0ef40de89af130e278c2b68647222d1d761b187c502f60efc1de88811156259ca69879329951c5e2ca89e289b313644f589fb103227dc40e89d10aca1c5c4f3456587720efc384856526ae384a38bc5990e2e12143ae85908ec7445c4f1475d93f627441b189f71fc222ac30489cb137207dc4e18285130d136640c89f7077627ec26c85310b23202c50045318a6223ccb0444d982f616443e283bf07760ef442f887f115a23bc4b884d90e86280440789d106c60e14b0c471782f6140c29185190a3a27ac4fb89e70b221c5c4fd87258aca1c9238bc591077e0eec38b84d9254225ec401960914011c5e3a187168eab1c242b284a88e4b0ee41df83bd0f8a1c2490c88908e2f200c50047058b3e50d2376c36f26c919660c99559028109660ee8659045102761ce829706ea06042bc8137220a06dc37682590e0a1c945d89433018202ec017806d041206d42a490b3013a1cc438f808c84b319ac0dc81b70dda0dd414b8137220a1bbc2bc839d030206749c190b311860274398871f011a1c5c12c881e8e831bfcaf94733847e06d2390c63118911c5e3b7881e84a7441409b83750866094c169409d813a0e7414b82db009e094c15686e1097e2ec42f18545005e08ec07481b48e2b068c389c189253d0966886825926291c1e2368cbe8e0b441438282ad01821bb40db87248e0b1bb48828375052e04dc37781b7037219ac0c0809d25b6207a376d105026e0a5c1ba83172a660b4c00090b3013a1bb41568bb08ddf360c397928e8ddb0a5c18b953303fa00ba370c29728960b6c18b93f28db74a6c1f646cd84620d0414e826124f6013c01745d78af2039425f45338c6214cc2eb46c18c421afe95385aa8d73076479f46918ad20552345c3bd077e217a298c5310a5e1d0c26c418ba986062a343c57527da03cc090897129be41ba33bc65f295119be186830b18bd197663683091925194675b8ebb1ece1c447bb464384fa026c98e463f8e121c3474d43ab8abe4ecc8f24045808a0eaa319c38706c6586c2af83ad0f1a1e4c9168e188c630e44236862b8d6e407a312c6a1252d18862ae815484170a74105461f876a00da305c237014d0eae43d860b0755186e33c942c8c230de40e4460f8abe0f0a306c55f285e3fb2303d22d2c111816242851309f517fe0ee903885ff15e4072951485f30bfc17c835a841f00bc11b80e1276e083a2fec29d28e117ee2af870b12ba22d22fcc37d2ba50b1e16393f48beb007c00d81708be70e1c2c495288be30c3c26442ef8d520bbc06a429386ba0a4a268c57509a10fc628283f084ab000412a43ff8afa0ffa015c58900551746033962a892b00042e844818b3e1252178c3a305e1013600f84808087013402142f78af60bda10ec34b0439027e21a809e8bcf1a5487541ef952207ba2efc1810ced0a4e18482928b9f0dd4725418da2de06322e5c3492b390d5e306860e85830004160421d86ae08722e3c29f08310bbe17782628b8b50ac99296088b83157c61345bf8462553a264c4c90b5d16ee3e495488b6f15acaf445ad8b125222214c37b085116ae1b28b5e89ab0d7426a45a98e1e1c142ef45a782ce556a283c6ff0a0d159e2b383de8b470b540f182d28b1b0c242acc36321c61f6a2aac8ad0c1110861b1830f084222d22a8d2a52c0d152e33c95568a87157ca654537aa220eb228fc50b083d14462af85ae8a0f048492c44ff8702560a26fc3752c411356923941c880315fc20044d188ee10ea260c8ad0601125e8df906923a910b62ce942687e7157cb0342f18d961ff215ec62d2615072e8959127226203fc8a341878f0e1e349194037810600da01ec54b0aa213dc2e18ce8806f00f41cb940104620dbc6938037030e492c0f3804f02fa082a0c3c037072e00f4118836f1a4e061ca00825d05b2184c36a820b25661a3c37186df02fe07bc31d84c0806f00f4461839704620dbc0c3940124ee49bc12f867903ca072ca9e80d3047e0bc415e85030b86206c40688150d4200dc08c8b3917922e54a788bc6806f00dc2c583f31c7216bc19883930716243ca038ef087e715640d08d16806f00dc1f98d851b1235a4ad58d5a87e71f142af84d107e6219c6b38d871ae216bc20884690066243c19a836d119e495c4aa8ce3085a1f5c88284971aed13462af87c51aba354c6a88589006611b41e18411066a0db4487895519c2233c92b9105085a1f5c24b8d5487e7525c69b403796762cfc597803716790f5eb17890e85e307942e842bd86de08c412f926f03964dcc15e42cf966a11a459942bd807a0e5c1b7823104be0794a00926f1186072ca9e823f24c20af493b911d1c3a18e440686e30816034c3e08de31b7a34c4a788dde839749dc36a806d26fd061e118803d06de0e5c0c3936301060d6a0c3c3970462072c925836f007a0aec1ad818303261df411881cb24960dbc1cb803d05760d6c2a181870aaa10ea0c3c3970462072c925836f007a0aec1ad81870326476a0e5c397007a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xefc1de8790886f443424285a112ee10dc27d43db8ee20bc219dc7850fb50036006875281bf167c0ac81b4801b26bc00680df067627ec4088334877702f4061802e86770cec06f881113f50cee06f89fb13ee003406f83bb045e0cec28189c707b626cc0db89d1070e13541f8c9b30b121fcc8f2873f13961d64aad43db93ae16243e383bf077a05ec08489dd0aba220448684b113c50eee4fb83b98a1227aa19cc57902ca0cde072949e866b279c28589f68353202450040df81be00340d48a01136606dc4e8898713c60d8c2af87c5077e0ef42c383c3121a243c48c888124ae20e419c94cb075a1e4c40389f68353162c3e2855f02f60ef41df8881121a261c30789e282a7162c2af83852265037e00681530b12157c3e28503077e0ef42d8890d121e25d4440925706720cd40bd87db0fe626cc3c281b713ee27441e68661137100364d780df0ea600342af83bf077a1f1c2c489550672510435685af121a23542ca8987136606dc4e88285050e270c4de83a10b7e4b144f189dd01a61d8a00bc579090a0fc2006c00d002e27aa0a8c815038d005e00b8815135e005c06f8753036e28ac1c981a8802f27ec06f8753135e05444e8801702a7278c2368986802f054c11785b3123220e44e3950d002d054e2d98121121e239c4f383b9077e156c2554151935e037c3a984d9102227440a88153045e0cdc2ae8abf150a543445589751c32479439f8a8b038e167c0b393c90a2a2a8219bc0df0ea6162419b83db13ed054e1c384010afe1f242c487c7030213641dc83bf07760ef42548955288242ac85086ad0a5a054c1f783f5013e1b9a0a8c9d1080216243e384d9018602f40e381590d8e054426d949707920cdc39f830707b61e844e544db8ab6136a363c9d1102208bc4fb898713c6271c2368222835306a44d444db933e136c94d828714c108be24285790e5e08ba320c59d090a0e940ac910d036a556c21bc5010a2a508a06fc00d135e1e0c06f833b867627ea1f8c51509750f6e18789c681bf037c4f5439f8b0e0f6a06fca010ea60fc44c38753073e10dc4d9855f01be22d44b888d3036e183c54c40df8c8206dc3e2855f077e0ef45418a9b090a04dc8828a990152161c1e1895501be243c19a8a9724ae1b1caa046418eaa23a44b6923f066a1c942c381b7153110de54e81b7144d0e7e4fb8753086e1904183830d13961dc41cf875927aa271a3acc167136519062b287b50b0e190445688b124ae234c2a185b30dfe11bc5598ac915da2a92320c3630b3a182414286410ee22a32320c2f114e910de2af85db0ba617343858437061e22d42ac875912da2384419892d0c821e6a3c1c80714011d4e26c89f08d0f161c5664595877e0ef40bd858b12a9158e246815f025a473a1f8c58b07e114c61b1860889b713642548add0ac62aea254c55b0aba2ada0d4cad708da06a21f8c17b077a0efc3e2855f10be243c288415186fa0ee41df951910221bfc570855b282216ba006c4d913e226bc006855f13f6005c26c89f1001a157c4fd83f1098605443c0868706750fc64d984d913e200342af89fb077614c419dc801140105460db89d0801b13644f883bb077e003439f8150801b13644f883bb077e00340a8d15d25422444ac9400d89b227c42c284c3001a27ec0a88a010ffe27dc3a389cb0ffe27dc40289d109b227c419b879f060e0c3c4f389c7052e54c20a8c595002f20444fb400d801a272c26c89f10b0a0efc1dd84a909b6053417389b3036e1ed44e8400d86761f1426c89f10b0a0efc1de82df07e21ee43e284d913e2176c00b800d077e174c1de81a302a206dc42e85af12aa27444ab890f066a1ed43a992570f0e1f6a254c4d90f5627c21f8c4d90f5a27c219dc7c509b227c42c283b9077e0eec2ca875113ee272c19d89e70f06271c1ba83190f42051c1f888ef11ce12ac25481210dfe512a3d0c29709b227c4182839d0f6e26ca19dc4d913e216544fb87c50b0a0efc1dd866b138e0d9c3dd89d1070e16bc3da80332882243433c88ed1372136c0a3830709b227c42c287b713660e741dd87a103ee270c182833b04de0a049e5834106a20a740fe89bd0782403a3d0c4d913e216143d047b7877e0ef43db47bb89b227c43e28585077e0ef40db87b993661ede0bd895486770ee429090aa866f0efc1de85af0676243419b833511011ed62af8363067515462af855111690cee1df83bd09920ce419d895481bf0ee41de855d08de037a3d6c3bb077e161495447aba54224442d747a1877e0ef44aa40df81be10ba3cfc55b092613641dc83bf077a1ffc20f8527121a42bc85588808b2b1e7c19c85948f3f1f1c1df83bb077a163c3a1895e8eab0ee41df87548f2b11441a64791944a15b4949478f80fe272a283d25710c6289428380f289b313644eb46058b3218123c4c4cf1fa106a651581a915ad1ba631b86e88f070ee41df8fed0e224d5a0d4c0d903511dfe2f183ec8d0f1a1c4fb44d9902613644fd470d82ce1dc4aad4687870e16544f5425b8e1a096a2cac3bf0776163c3a19535287d136640c84d88b230a5ca6b44d9930e13642c8415b8d0e1bfc84a96250cf2056c99c44d989b226cc0dc89af0ada16542c989e28efb0c34ac145958b2a05e41c383630f8a0efc1dd83bd1102217c43088ab12ce25e446b8dd1075a1f6ca2a80f90206) (q (ReplayFast.packedGroup 6 0x1b1c65c8c6929d220640fb8ccf247231f23aec763180a0a14629880b19a6165c61081f718fa0ee43ae47639016334c1c381b917ce52dc253886110d225d44b980f31972164ca2a87870ebb206466747558d7a24f43aa475b8f9a4c42071c18106f2031c94d835b01c6099a3acc1d924951d5e3ab88e10e491a2634485a9926a1d52003c0070b51006600380188eab001c4514753800e22e225ac00709691c9600388a48e1b08cc15646cf991e207405646c78742060c350837304622a4493b8d27093603140be94010aed1b0e1b9909903b204e49ba46b3869a446c0834687880618dc89040ad815a333233bc5210ced173635080c721ed0f5e35090f6815b0f5c0568b0f0b9a33446478363050a314c65c860f123220e4343868b850e30ea343c379053217746348cd3070e0eb41848c2103ee31f2313c29d047d177611883a103061f2c2d0880705e21b3c1ad86f905f61dea22fc6b30fde189c22f429984620de41d081831522349ca77817d04fe15dc09694010532153cac745dba6ba0dd418c944b0406013416485d9847e34922e9c0c7297117360e483d787ae33322d1d54d11b24f9229cc58719710f5e29c8cd1015a2c3c2d18cb9291a183c1eb8c3a8b6f11b42378f368a7320346688b0f18a614e466945a3836e2f9a29cc55f0a7116562368532815b02b40e3456b8ede1f6a2b2c00706d60e4c2af85b1203e2434487925112ea495c0cf8fd12be61f7437586230c0219f448e45299ef6243a162d319076e1bfc0c9953f0fad02b6056880d19a502b60e08b0f015a0b147b981191d7235ec2948e8704620e5c2df8f430ad23ff44b388b510363dc2294c5291af50b1605681c1161e0b1411883970b7e15946028ffd121a1a443078f368acb16fc1cb82311afa3d1c7fe890d0c4114e63188cb8815b02b4666452984d23d52162cb0f19a2301462986c3058902b658780ad072e33446028c3b06d60b147fe8a4906a231f41da9142858b24343078cb8815b314c587881b072202b46678cd1180a157c74680d71c7221b47ff878524ae0b12056ce472ae602b469d44db82fe1b3226cc6b708d250320b8c37303b20a5c2d1411b823605c21f8c55f07e112a62af80330c365102252d23f254a147a0b8c07102e10c861908036886f11a435b946c884f22ac4868967075a14443c9854287e3517c1dfd2a5096105de1c987c702f649444ba81770fc90ee61b191e7248e182219ac2310736230c693849b038708140bf41a9846212920a9c12f2585004e2b583930b6e37a4ae3400d90da25e47e88dc30e7e051c016400782a606a41dc81530a06136400383350e1a1d4c0d48013001a15844f18587038616c448c88390f1e27420e1c75313c6161c234833513ba275c08481c313f50cd63a9815307e20cd21dec63709b506a61f889f682a70fc40a984d9001a1d4c2b08179077e0ef4569858712aa1f144008aee82a710dc00687530ac205e41df83bd0352054c4aa41a9886e004c00687530ac2161c0d48ad715320db42b28ac9084e2a34304830d070222b4458901b0ab257a4431925711a619e437f80a9144a16cc09094cf1ade2aca21bc80109b1109e26c80070ee2059c21b8ac883871f1400687530ac205e41df83bd12aa140c0e143f1900e13620d4c1a90ea50abe430890d12ce3744a6785b0838700341b687c50ea615840bc83bf077a22042548861121a259c0908dd10b6203cc3ee80a908ce1bfc33c9444835316143434007800e26ca009c01313f61f1400687530ac205e44f185870d16243c258801313f600341b687530ac205e41de83bf0f8a278c2c3887f12e21f7433c81c3035214e44348dd1015212a4090850301e61bfcaec868b121e16c4233930f0c1e26620e1c753001a15841df83bd002627ec3e2817912aa1d4c2c389e280270abc1f84007801a1d4c2b081c3000e054c2ca40078ea6162c006856102f20efc1de8013084e1f141b6853910fe1a2c4348971121e03cc3ee890b000e06a454d4427802614a40e1875315c6142c4038aee82a71f144fd401380261f142134013801a05e41de83bf0ea615842c5887f12e2054c00986ff01e6109e0e189fa82a71d4c2c581c3024212a44fd40138a0612f2003c00d02f20ef41df87530ac2162c43f897101e61a2c48785b10a7221a40c88427031e20e443985dd0bb6001c2e985cd0bb20e140a983ad0eba004a294c1c30ea6162c157800d0ac205e41df83bd15e61f141b684a90a7221fc3458595024221a44b8890f0a06064407987dd0b6202a4a6786ff121619e42338ac5288a2b9a26cc2af140106a6157875303520cd20e1c1a3055e00340c484d903860fc64028a0087730ee43a942af87e2206c15743f1801a1d4c2b083bf077a1f1c0bc858912aa140c36388692946243c19a89f72c0e27ac24283f10662063c09092c313c612c44ee43f1801a1d4c2b083bf077a1f1c0bc858912aa27dca51890f2c0e27ac19a85b10a0621b44bc87f507e21e544f142af93a21d4c2c4800d0ac20efc1de94a3121e16c43e3817912aa21fc4b886c710d222b44bc85dd0bb6001c2e985cd0bb20d841c38e19075a490cae3878d020627dc40889fb01e61f74a67890b00270abc29480128d8f00343a9856102f20efc1de87c70b1214e226dd2c1264601bc4bb44d58ec21d6c04644ab862a00da254c00d02f2) (ReplayFast.packedGroup 6 0x18843fe483f8eae12142d281c70b3e0de441f88478a2e4cb427d88458d4a1a4c26a483f8eae16940e3859f002e06d41d0837f23a61624407871b107e1fe42d8890d12ea1fcc421873f0c62556c73a8e610a06525a41fc48510961fbca8484fa8fdf162428185af121a24644ba8839107e18c462b93a11889005e2d281c703621d5c24285890b3e1fbc00b87ff0e0a140442585030e7e1a2c2d79603121e39dc92b88b50a2e39d23ffc579090a0de40c0806f01de028c2ab87cd0002002c9be83e102fd005e7ec8579090a167c1bc8181046203a4073823f01ca548c08f8353053a211c2f185e9002e145c17f879d09f5005e0c08579090a0d4c2ab80e50eee54e4280801701011fbe2d281c703621d5c7ec8579090a167c1bc81810f92155c05183ed0bd21a4ca1994ab0bf24cb413680ef00de212c390426d890a167c074823f08520a7424a92dd0dce556c13685008eaf1d5c3f6c55b0aba32aa3e9c16502be03843f647c3818205623bfc48b2a5613ea3abc84d0f861e042d281c709861d5c1d082310fa6059c0b2887d0fda1dfca9e47ed82be0de40ac81410176068429f80a68fa7130c3e18781109a1d5c2d281c70742213c48689750b3e06d43f7801f01821eee11883790302196493d825f0342095429e87bb0eca557a3ddc50110b213ea3bfc2310efd1d5e427890f24ae24344ba85890fa61ffc1c38e190f761fb43fa862305be0d8c3ee8543050a180433486eb14da1d5a3f7c5a5038e06c42c4823f108a08c442e873f0eca1d847bc87ee90bb12342cf84810a02216628d93ca908b16940e3823f091a16242cf81f7108a21749e5851b10b213ea42ec50110b31cfc3f9838d18e52116246859f109638649e5873f1089213e31083c31951212e280884b09f1213640887c2908f167c0738847047d211628d8480907b03040248400905f050401780bb08011fee47a81408f8716943e1881e8fa71f4c3458595107a3bfa3e1c7c30b4a071c30b87208f8716940e388450f8620ba3ddc7bb0ff510662458418905f1ffc3fd47c38b4a071c422884d076216244178387075a0d743e1484d8b4a07740e3484b8a061cfc1e441dd901e477c2bf87c90b3e06040ee88498052211e24691b683bb203c2bf859f0d3e07741a582330e7200bc03680de8e7303040ed826283bb0de40c0826104ca077405d87390bde0fb49a048458b4a185c40f482f9162234c1e1882e904f11b4413477f86f2537230bc2310742167c0c087c90afe203c30b85bb257a0a84014848d0e721dfc2ab48439e02479476248419ec2479476f483f907e3acc0478edc907f0e1c9d091e51d29023e1ae808e852b352c14a8d588f7302ec3dc461786f20604118839b0eb61a7c21485f90c2e1ce241ecfed1e0520ee66e850b199520c665e850b196d20be31085af1e72142c79a47d59e82337c65a8c71199611bc3ea47d39e8239dc72c8e730fa639c2413c46f1951208662b85951979205e7a08cc91906009c66d41558abe16243fe8155121a0a144ba8c4723ce315a407c69f0bf120261428c5a900b243c92b87fb050a31641b187db0fba1bfc33c8e152add1fee1428c448f773d0440187fb19661eec63b47ff9e821ffc401c28518a11ffe3fd87fd995218c462647fb82aa243c14292571fda3162390c72119151fe6236846f1df11fc62ad855d1ac91fb675a8e5f086e3ac23f5ce8f0b2a3d823f3c46d08de3ce23f1ce5d0b2a3aca3ebce830b2a3d3a3eac3a90b611f4e7f692a502a91f0e6dd8d9f0b2a36d23ddc3090e2215623cfcb2d165e0eac59d47858d9624c23b7d1e50e8a0c2c90f47638b0e11a430640f588d203d49f246f58e161c44663468b9d3a39642d18e9e8ccf1b3c40a8034804b009400d81408b6f479463e4431830208c432c81170b75075e8b480f9233100d63678813199a2c3c647868b161e1b3c01a81d7039110be06a84290c2e0dec34e927b009e08c40c186c707424fd42dd81fb0dea05f42f3808c83af20042df8cd3197216546294035806a323c3458b0e806b07240e38c8f0f760e1c2c48b0f0d9e20442db87d3121a25d43fa86ad1c32244c428890f119e1a7c2fc818106f608f43f487c90fa21dbc214823124f60e8414c804f27ea185c2bb80a904fe07ec1ad81f70542034c3b18739011a041c2ae84930cce0fac2078431085e075c301803511751dbe3e9890d12ea386448c88390fd21e14a8682850f3e1f0c3b747858f0a3a223e9c62119591f0e3d68e5a8f771b3c4008cd28f73030401741538912054a3dbc6a50d2602323d6c31703b20a5c3d690b28f6b060c18b81d9052e4b6c3d6c3b703fa4f04119812d005d02561ae80948f573c347858ec68f4315b4a5b84a710d21e1c4b994ca8f3f37341428da88ef71dec724422b85f61be411545a98c0216a2348d2ff254e1a423cac36503210cae2389251121a162c2ae832a8f2319e4a3345a98b524f9a0f9c2310dba1b8c92d82610bc207ca24ec49d07851e3e2af85b1254a517a3c2c5951ead1e0e431924c8ef739143a28e228edf3a2c74487451ccd1d8e7a48f450e8a3b523aec58b107611c2367ccd1161e02b4367875d195a0d8c4058cd3070e0a146298763180a1dbc43088ab075a308434586a10b7e07dc5f38c7d1ba20c24054927718d11dbe928819f19711d8e34583870eba32b40dc8be71842))) (q (ReplayFast.packedGroup 6 0x2194439835504be076443a8431107921d63718264909f16247cc884e90e7029ca40841709a921961a593fe90b316940e380170ac605940d681dd10b209b442ec5a5103d21662d281c703ba06ac00b856306f221642d281c710ba146c0ee81ab02ca116c41f485d8b4a071c0ee80170ac605940d6826d10ba207a0aac84b1e821c840aa881690bf0e1c3e1485d8b4a0de400b81c703ba158c0d681ab056e21660d0853f09ca07942dd484b90124a7a3e1c3912bf5193e7a583e10c9e1c9c046823529dd193e0f2837905b60d44a7745bb84be0d44ad283b689cb05940ac80e1014d0ade7a5856302ca07740b38379030204cc16480e1014e154c20b82b706b60aec272826705564ff43e0864f25e509b60c084010266203c07082bf0b75077605d87c2822f169400b9521045e207a040c55f0aba32ca00bc1890b4a071c0d1801704da020494f929b018e20241d087fd022e0772227cc85061231c2136c0812536031c00b85a5038e167c7ec826d025e113c21785030a2e1454399884d0b66243c92b8809109521362368f2290973a9c78894731e25196e7f68cca8c5314f424686288c9f193c32d808c907b024c0e5482f88da11bc79e41dd84620de40c0884a81031694040881f03ba020400b85170fa907762d2808103ba207a3f7c59f10121cce1d0873283bb005c04081dd0fab1f543cbc58719811cae1bc81a10282014402493010ff6072a0eec5a503ba071a270c3790302057c0b281ad0356056417e80e10176539a0eec579090a167c1bc81dd0762556c382879d0976064c93d87ff273a06d21d8cfd906f2057c0b2815901c202ec13241dd890a52b47ec859f06f2060437186df05564f242408165035a06ac0ac80e10176097c0e5943b04aa088495e87c081030ec42818017010220442d281c703ba1e5c2d98919107206042cf87c90afe203c8ef8849065e185c39583790fc21fbc0d080bb07da155c2708f5b06a20d2c1828dd31b763844afb93a08fdf0de40c9814100a21fec133834b03691e5e2368df6810316940e383b10e56140c2bf87c90b3e0de40c084851fb2145c28a8557101e11f4259871b034202ec04f85df07da17a4adb8797005e020408f829d2b911e5e2d9891110661bfc00b85a5038e167c3f785010e7e1b9c31e879719b91fbe03791d30fde18f437347ef8b66244466e8c97190a31c441983090f351cae2bf87c906f206040b3815f02ca06b49ec87ef105e00741f685ef054650ca1d8c57f002e16940e3837907620684408880f04160774614420b817603040ac857f0f92167c1bc8181090a556c382872b0e3621142ef8637011a1ddc1d08231041650ca218c3e308061e9427e43b18afe005c2d281c706f206040c9883d0862203c95b8845004a077441d87fb065e4fe41d848458f92167c242955b0e0a1c6c2ab86370eee02448e984172ca910c641e85a5038e0de44228859109a0e8421848598afe1f242cf81810052123424085570f3a0fb434985f8909b16940e3859f107a0de442287fb036a0d2c32c4845aab62114996483d8326005c2d281c702ce057c0b281ab109a20bc41e881103ba0ca441d83b1876244e2426c5a5038e06b40b2815f02ce1fbe0c08fd901c21fbc2dd484b89ba0d6a423c23103624a6c063857d0b3e0de40c087fd091a045ca9184810d5213e41ad86370002023435382668ffb08c494d83790cb110663509466802f1ff400b929b083216940e388430b7e1fee01295430ff5210e2cf81b50696553a3fec4190b4a005c94d81c702be05043abc0510ba5194e32982128833169400b80dd2536031c2be81c70b3e06042428fd9025e10bc22785030a2e1454259800b0aae105407284190e7e13a43ab837f070e0e440da823f1cea39dc72c870b00ad1d5e2c4868b0fe6157c4bf88d30b6611b479044198302167c2be86a90a020f9403781b506920d2c20c808d0d4e42ea227c1810b4a071c2cf857d090a1aa40638fd9253604bc21780dd2ab61c1431b844f103d1aa6a5585e6889f12141588a9e885f05940d58159085703844b540dda536031c0e386a901aa09b4012844f01ba10bc215875721ee14b2215d1ad23a610ac94c47578b3e1d5a06ec0d50d52167c06e879d0eaf519c27d444fa536071c13680d50d52031c0af897d04c509b606a87c9253615f42cf8181090a3f642598557082a104c0ac80e501220f943824017802e15742af8cb30b4a071c3fe80170aba157c6598757090a16940e3859f06f2211c2d281c70b3e09b48e981810eae15e424287c90aae005c2ae8379101e210c96e85e90c6e0fb438280bb089d210e421955a84db06043ab85790b4a071c2cf84850f92155c00b855d1fb20de40d880a307da17a43499433295617e4996826d01de01bc38288438a2a326200bc7571fb215e42d281c706f2060400b816702be05940d681ab02b2038405d80a70aa60d6c95e85a5090a12dc28a9349107f11f40e547fd82be059c0c087571fb2059407081ad06f206ac0ac80bb014e154c1ad87efa57a203a345c4850b3e1c1428085030e7e3e7a00bc5a5038e167c00b81b507420dfc3ab84850b121a2c28b84fb0e7e1ff43f9468b907e1d5c2d281c70b3e005c0da83a106fe474c2c487ef0ff21a2c2d8890d121e25d492b88430c6239d445a8e768fdf12143f784fb0e7e38643fec97f11a6) (q (ReplayFast.packedGroup 6 0x532c4b389750fea1ab4373869b0e7617ac3bf81dd035a0954980951b15f50bf615b8017160a0e1c2c48b1510ba0374acd873f0fe625e44bf925711a6555c2d8867908ce1e94373849b0ec2146c1a582fd035a10aa1a5c6e70936167c1bc81b5069609942ef84ef080512be15b885d0a3612bc15b8017160a0e1c2c48b1510ba0374acd873f0ec21fcc4bc897f24ae234caab85b10cf2119c3d286e70936167c1bc81b108560d44aaf8265091a177a215c37903020d6ca1982310da10ade00b885d0856474c26a82b6885721742dd8765085516ee00b885d085613563d487a505321ae457d441997462e9c7f68b7e856f146c20c81ad0a3610640ee84810b3e0de415b81a10a7a14fc27b864f09c91066240859f06f206d427e948108320d2c1f187b90342029c16444af8902167c1bc8181036206ac27e841909f601bc2a7848b0f720a8c0d0835b04621fea215c5630a360de40d881ab09fa106403787b90f62068220cc53d27ad0fbe5e58711170d0cde2cf806f0af21ffc0738336858f0b1c0f393e516150f9659b8b311676384c59e437f83ba071a133c26716190b1e2c48ba3174a2e7c5d080f516e10aee337865c81bb169406e81c684df1a9c34a808c84db10ac01740dd818e037494d8843022a1d5c21742678a162c4a0f3cb6d2a1a2dda088c55f0ab62f1206ec5a5022203742d281c704da099c03785a52536079c08885cd0b7e4b943fd87612a0509b613385a50222071c03785a52536079c2cf82bb001609b413792e50c6e556a15dc59f00de4a6c1bc82bb04de3f640978aed2ab61ccc9c686f10d4e3af49be426f84de4a6a15dc1b12536031c2be8379030214541f787fb087a08c43fe855325d9099e2d28267038d0aae2df80f084cf169494d81e70222031c1bc859f04ce014415d885d055618a43d385008577167c382862909f1099e2d2929b03ce0444063837910ba0aac3fd859f0462099c20c86a70d2a135428042ab8a2e1c12137c8470ff509b60c0852d095e083620a80e483cf06ac0e34111a53616940e39091025a06c40aa820d0221055694d812d04d904462d281c70b3e06ac0d885d303ce217200bc5a5038e005c2b1811121224a6c0aa820d81aa25f42e941558b4a207c2d281c70b3e044406380170ac64d74217929b0afa0de47a58155036a0d2c432896b059208341f288250d2a104c221420d8222005c06381550b4a071c2cf856326ba10bc0da834b06f21ccc8e9825f03b2083420c850082ab005c08885a5038e158c0d8815504db4d7494d80c706f2060403780e110e61a8413341558b4a071c00b856302224d740d8859f018e10bc0aa81e7a536031c1bc818103ce0aec12a943309aa519c28041558ba6044208bd29b018e4d8a088c1170b4a071c155869323a60444236846f0fce20bc4188808822316940e38117055605542cf8859002e158c13680c10e661a4c42e880f0e5a1c740da837f23a602ec017872102220764163826f07c60f9423e86650eee48ac4108c2884df13f439f826f106220ec2ca8e7b0b7509be2d9890d0fde09bca754111901e1c740e3859f036a0d2c08883e50e4504460e3859f036a0d2c27e811124951c862d281c7022e0aac0aa8859002e158c13680c10d262174407871d23a602ec01781930e420f8c23e918f22f24bbc8cc4721aa0e13f20aac2ab0b4a071c00b856304da02ec060802f0b3e21643998193022e068c1bc81890d26474c0da834906960554407871d0f6e076439048099da656cc79a47218a061c82402d4971b7d09be13788088e43201439082851013577c42d94971b411c8677d8720900b201494f47ef8fde20161428dae8fdf3c1406d8e788f6f0b4c19682010e471edc9254693802e16940e3856304da02ec060843180da00ba155c5a5038e005c2b1826d01760304017859f10b2064c1bc82ab00da10c2155c117002e2164136819b032616940e385630176030401782ab1e82167c39981a303121a4c03784fd118e1cfc2dd87ee8d270de400b885904da064c2d281c70ac603042cf81b506921a4c0ec85a5038e167c39991d329991a96a4083ea8d270b6c3d982d285573d2c39195d50d4a1a4c3db825d09aa0f9416c87bf09f909b6155826d080221720aac1a323a605523cec06d01c109b62d281c7002e158c155879d036209b442e47b182660de40c0806f07c20384693887302fe099a136c06d04d91e76155885d0b4a071c2cf8859036a0d2c00b8563022e0de4407897d04bd0aae08b85a5038e005c40882ab0a36140cadb85b31e820a9414c879d0f47202464b479d900a1c82218c1b506921ec43df82d685570de421881a10a7a16940e38017022e2164408859f09f213ec15587a28b77217c42742ab80de1d842dd87a50f3a0aaca5d835126e621d4a0a47a38b3e0de40d0853d09f61cfc7a08563031206d41a4837f0f46213c41e47a386f207949e087a305b51e763ce87a905ad10c621885030a36005c42c81170b4a071c408859f0ac604cc39981a30312212c7a082a50e4256dc2d98f41100910c62d281c70b3e216400b8f4b086206c443d806f09fa13e43b0854f03021ea443b835128620f5243bc379030221da43dc5a5038e005c2b18133086206c41bc818101c221de12f88738002538241ec1a30fdf1fbc94f4431802e04cc42c85a5038e167c0da834b06f2) (ReplayFast.packedGroup 6 0x794207852d09da13ac88686dd0db2098c0258406881f1cdc0b381ad0652059420784f523e2461c90087f7170a47fc22e8bbc83cb0794a5d9064881f079c2ce910d09ee1b7436c92d320f6098a1eac42d0a2e1d7c2ce848509ee01cc0c087cb0af2155c7ec837f01ca028c16f81c686ff0de41bf81a08793162cabf42c5858a13f2071c0e3066f201c00b42c5a21a508c4bb40e3802e200407142918ce25512071c5a501c6071a0d6c1ad0521082e2ce81810f9612142bc85571fb20b7c05181ab0c821c143b6806f066e4b92071c379002e167407183a5041606043e584850af2155c7ec82c505be028c32083ed0ee2178ca19938d28ca12fa16fc1e7074a0de44bb80df03ba08cc13242c786f212140c087ff2a86028c0d585012abe50cc1f642c5802e079c071820b03021f2c2ce84850af2155c7ec80c70b7e1aa420a90f70c8244d43b8847b06520964ae24291857631ca105c181002e1f2c2ce84850af2155c1bc85a5263e44140e380bb074a1b6c04f8155a866541425f41178b16219c2858d6c81c716940e3815501c655d4162801703ce0e940aa80e32aea045c7a085030b3a1f2c1bc81811062161c23683c3121a2354163820b046249ec36582f105160d6c06081dd25ae034c11f946503361234aa884f9081e583a105c831050a11b439b820b23f2315c28582911d09082e2ce86dd04150b1e0f383290ee212041d8415581c655d42d281c7053245542858802822f16fc94d80e30a06005c2d281c7022e1fec16389770eae138208bc1c7074a1a8494d80c70f964d74096842f12ee055427e87670eda045a0d6c2bb05bd03de0b48161005d038e2d281c701ee06b416280e285bf32041878c5c858b005c15d83070b3a0de40f382c519024b5c1e491d2858b0c3c6328c67052a31ba148c70b0e12319a071c1ad0e6e005c2ce87e9058a079c07182df25ae1dc48e986dd0db21b2c16395430fce0ec48fd91f9120a47da071c01701ee0b142ce80e305e24552071c017035a0ca407b82c5074a1f2c1bc81810e7e038c3f385b3121a22541428c5704620d6c148957d1db23b8c76e8e990ec63bba162c1ad002e16741bc81e7058a4b5c8e986cb2a860ec41e4d3b906a2190c13243b1865e0ec40fe87b88763085413142c581ee06b439b801706520b1488686dd0db20b1c4138ee923f50b1e88686dd0b3a0bc42be80c725361cac3fd815f12ed0b161d287cb06f2060439f80e31e82209c2d9890d121e244448c889524ae20cc41c8799238208c41ad8291058a55f431f8ee4858b22d41b187090c123a5a071c76d0ece0e943e580c7253616fc07187fb046625dc06f84ed009244e208bc181022e258c1ea429586c6161c25241ad802e06b4117c59d06f24b5c8e987b5122d06b600b82992381038e13780e281ef005c0d6859d06f203dc18382bb18e64b5c8e993b906a2190c0f3826481ef06b4649822f0e6e005c1d280f70176031c06087f901be16cc48888330f321cfc321910c81ef005c0f3837924f603dc94d87f90b66244441987990e7e443436e91f904c6085419740f78ff625dc8e987d3065201248b1918b01ee44ea117c22f1d463c3c3888f06845f3c2475287091d4106b60d68f41002e1fe42d9890f24ae08bc18381e7192a305c0ec82c5249508be0d687f90b662444419890d11aa005c14c822f192a322c6448c8d1892161c06d870908c652d43cc422f8532167477e8e751e02161c06d84630d5a082e96b91c083cf1a3c34d847b0daa44320d6c0c70d4252ec60b40dda8b6140200bc017162e06b416385a51022203c06e81c70a0620441bc857f03021a7c10583b124f6211206ec1ad058e08bc7ec842b01ba005c40783c90b12079c2ae8bb717022ecc599950d06ba088c18788ab032e11448af41e7870e3ee4a208295123220e425784ef0d6e079c0fb93f508510f2606e80170792157458443c9858e06b41178fd9090a10ac06e80171f720f2448c869f10722c2426a84af09de10dc8e9816703ce039c074823f01ca1b3408f42a3854617ac10842c7835a204400b8267058d12be5c1950d17790a561e48fb905be1d1414a8b8706ba0efa163c5a5038e005c06e8bb51f72246441c890d12ea06b42578617058d13be5cb950d16f913561c382bb0e8a0eb41ae8b86895f10ac00b80dd035a1f242b18bb506f20604257949709aa474c46190b3246e1e7226ac589171e2e4c5c880f505322dba257cbb7177a0a6421b8b768857005c58243bf870e2434a0f891886970c2458042b7856e2cf20d6c1ad002e2c1a19cc3190b210ade5bc8269177d0ac65c78b9316fa2e441df8fec835b005c58b85a5038e217415b8fd9090a146c00b80dd2b36167ca56834b0e7e556c24084f703ba0ce40d581ad07c2139420b865f07620ac433c86d5258a1f04183842b070e406c5dc8bbf086e2de2215cb9f17421f0c5b884690c550d2e2c4959b069638644bf88d305fa16c21a5c589173e2e2c5d0838d1f3212c215bc0170b4a2c5c15b81c685fb4cc458442b78b3e217428d8379056e0bf43b291d3073a52b40b38481118e01bc3dc86290f7648da17ec2b7002e2c1458a885d0a360374acd84af05fa197c1e6846706960e1c2c488ab115a25d492b87f50c36555a1a5c85d079a119c24083870b12167c1b1801701ba566c1bc8181075a0c1c3e086ff257a)))) (q (q (ReplayFast.packedGroup 6 0x1694296880d0cc601dc03e8169080e02143af82c50ed61dcc0bf826529921b9a162c305042e53b20b4c3e307ee05863af81ca80fb474c0e0837109d605a40b084070ebe021c070926f0cb2385c29a4077834a16442d2852d0cc6005c40a880d0a0619741b8807d0c9e06dc0cd82c50152064c0a28407010a1ee4a2780771e82209c2a7857b0d290b162d2852d0a06072c1fb8085010e0b141aa823324dd0b167a086290a02160c2d78827121e153c36d925709220b7c60683370e8a51cc6ad419b9e821cfc35c86db08de32c465a94972c06398a03ec1a50b2216942968663002e20544068ce90a060ebc32e837109ce138c27584ed080e021404382c5279a066c2c0835300020b4c39b829100fa11b42378eac83374f3405480771e820dc40db819b0f724b44a2794330e6e209c42486950a9e423487890ef0f0e143a162c1a50b22169429680170cc613ac2038087102a3d0440685030cba1c8431f823324de1dfc148cf410b662434487897510c6495c148860d28e610641639077081d0a4616287d70fc60a443f54721810a051c7a08371036e4b3ca7c944f104e153c0f4849109e2303419b949708a6356a359cbf501b2313a306cd1518e2525c7498e950b46395a278c8670e42183466d41a5802e16940d286a1292a1d5c1edc6a1087d06960d285a507b613a60fe875e87b7069400b8815101a19742c885a507b601dc02384f10c9e064c3188663010a13a2318c067011513c600b859107b6011c03b85a5279a0194045866309d207042cf840307c213c4a8d80010b0113a60548f4106e206dc3dc944f0e6e209c34a86b322e2143c2a743db81520f6c0a2840487b73d04adb95db1076312c2c488170eba16c4ac3890f036e218c6e883da834b005c04181cb075e19741b88631010a021c0d284e906a203840b083050ed61dcc10b817f04c513a6132875b09d1069600b88151e8220342c885a5034a193c0db8827022e075c48692510df5069600b81cb0c62021c0428663010620547a0880d075e19742c883710b4a06940e087610c7e057c1f082332a3609949378255257a1dc40eb877f88da11bc3f3882f292e3b4a3b8c83b106211b42ca917118ad069641381d7034a20c2318c017102a3d0440685912b6e075c41d8c4b0c6220c23b2c0c50ead1d8e7b4853d09ed1d861d783710c7e070411980a70b3e49bc2a98f6927f906960a381b72b0e4b3c06c84011e8206923afd1d303821ee40c985fd82c217f23abc0bf018e18fa320c1cb018e19022e3c76b0b8d1cee6818d108e57153c248833705be3034a39863110811c8e07083c08e4339742488d4a83d316cc487925703d212446a48d77116a35e2359d587106220ec06c86b28b031604065936f27c11bee41d9587033e20c236dc54f0eba580c606426da52e09b413046cd8052007caa180de8d5308c41b8943d252d1a9e000824a8d2b041c42889130b620f0c2c48cc08aef4a1c118822904fa07ec0ed85770bce548c046469398e2172462e466f982230a43188c1c8cbb0ed400b41e99a8207a4732464f83820ebca894643830a4bb2320c1cb018a02fc31fc1c1075e037a30dc1d9263249ba30bc1c10356556a30ac145270213f22fdc59f036a167c27985dfa79613da2ddc0632831164640d80168af7035c06d8c008923162c24884708a9f31446228c5b08a6316220bc235005e105c29a453f84ca185412f426f8eb609ba29ec54f0df60d6a29ac02f0f72029a299c55f0aba39fa28fc16101c20be2287c0db01ae35c227ac36706ca342a277d2a725fd13a6371948502fd13962368ef2892b125437343bf86c60efa270c16902c2014226ac37303b20c5ca5d944308c5131657f826915f112be0ec80872b9d118e1b990ac885f1b5496984c504c910b63988a9e885714d428f4117822e16ca20ccf6b1ede4794772440fa92e341a1f7c57b07a10f6e687850b1a210f562c3841108d21182113d2350a16089a1d8caed03c61aea1d2c4850a2e52b21bfc59d07b50cde6a38d4d0a6634f216fcd711b0e14cc6a141178786045c2d842c79d823dbc83b8d2c858b3afc7b690771a550a46229950b1a5509b6027937081c72e14071422f88de1d72105c36306c234b20f3ccb518e216ac5f741e59e36344c2d58eaa82ab031421f40e387de2f0a00bc0172b15014613680bf005d012e2878b0c802f16940e385a5002e012c0c087cb0b3a12142bc855706f20e940f3805121224c7c88280bb02aa0fb2028c017009616941ea81e50ee21cfc2ce83a503ce20040c087cb090a15e42ab8fd901c60b7c10581ad0652140c28a9135045e1aa423d8259168a01445ab422f9fb20de40c082c7052211f411880e90dce125413041e58b3a06043e584850af2155c7ec864101460b7a025c5a5038e005c0258299045e4702025c0e3066e099c00b880100961cdc5898b8503ca0b1439f877109d206b419491f30f321fdc4ad89612416495c46984190a8616cc2258bbe858b079c4bb83a50b3a0de4178910d2a8647041d8830500da245c1a883c083cb200439b837f0ee20794162437f835a0ca490041e592ee16741bc82f109fa13ec240923707c61ee431441ddaad62c12028c5fb16b1012e07180170b4a0cdc13381c706f2057c0ee816503ce012c132826300a20382025c1e702ce07740af880106fe14f429f887d09ca) (q (ReplayFast.packedGroup 6 0x7a65e98c27246a307a0f3d18501f2456a0d2cc250616305208bd3f926e60b6207dc80d002d03962f2928481bb11b46eb4023802e205440680230b8219ba035cc2718522f4c3488c1a80a3461407d9136804b450407d919a8047008c07885a519d2008c0128063002e0ebc32e8371035601442dd80872a8603bc070872301361d6c0bf87730589014601181ab0b3e1694674802500c6005c1d783710b76021caa180ef01c21c8c04d825f24de14f412a955f028a1402012c02301e2169400b8023004a33a41b881b70356014428a86630c2e01b41259543246e038400082fb0c290146011801706e20144350806a80a3008c00b85a519d20ebc1b880dd2a8648dc02840dd802e06dc2d285910cba008c01288151a2e06ac2cf8259101a01dcadb9371028a50d4a5085030e7e0b7c2d9861b121a243c4ba886303ce2084b0191e5188d0096011801701ba0092035d49500d50376350949506e201aeaa1806d0e4501662458776805304fc2474025804a008c00b83af0cba0dc42d28ce904b2198c036824b0002016401481ff03d21d6c1ad817f053a0f0202cc017004a198c32e904b004601b440a880d0b22240c30a81450a06101c23380f1036e0a42012c023002e1694674802506e248dc1d7954300a301b407081ff07821d6c0bf403d83d20992014c06b0356028417c4025802e205440685910046197403b80f1036e4dc4aa1813d004a07641db926e804b56dc14887d5189616544184023802e1694012803d00b2008c28a8085010e014401481530c7d008e00b80590d42525440a880d004a15d401e83af0b2216943b2808b2976008c032806901be0394281843f0886119c2a385b301ba2434487873f24a2495c08b40e580d2019406584fd0b0650dc39f84670349016601e8025002e0dc42d2805923a6080404281c10ebe15e40d080e50466085c12f4201a3a607047ec81fd0115016601e8025002e19742c885a500b21454100864f1fb218c216fd2dd271a193435c4201804a169400b85910cba00f402c85150a062054406837100ca0f149a489511fb2076c12f95b7076e16cc486890f12ea235443192570402090416f87eb108247942ca8e6c85bf3d342d58ec08403345c20783db19f9079631b92dc80b3080404280590a76167c30a808505bd0166406848500b2193c27d94350af2079202cc4850402198c259808719d20ebc1b88337038218fc0af82330e7a016425e44b38d7210660a284f680b3016497a4337810a15e40db82dfa59e527a100c3af0c6212147ec85fb0381079631b92dd096d058602484b8819701940349434807b005c1d7865d0b4a032c01e91d30d420964a4a84e103ca1dcc0f490bb038100f606580170b4a1d9406585a5002e164432e802502c21b742f386e5209611dc23386a1093601dc12c8815101a0ebc1b8826506a208cc06f803d0a0616cc0e0890d121e4a6c072925124ae12cc10088250cfe1cfc08bc2df022e162c20c42df88e20b7c19b94731ae616546c4403d828a005c1d7859106e200f4a1a84fd0b061cfc0d2c1a5022f045c2af8c58834b12443ae80d70abe3ffc7994161802e169432080cb804a005c1d7865d06e216940658259034a1454331824b0002076c0ff81fd00f6147c0b086e30dba07a43ad82fb0d4a02320b0c5a502c10696274883e8197009400b83af0cba16441b880cb0a2a0694406881504b2198c125904b000205142058467007a50d427e87050b061cfc2718533022f16c44868975022d138e248875d01ae157c2ae8fff1e99124660682c78b2a300201ec145090a13cc038803d09ee084c163853b0bd64b3c39a84ba8197169423e80ca8833351469e94731a85045e5fa8fd118b5032e00b81cb102a203401284850b221694065864f0af206dc0c984b90a0656dc2d98081121a494408b875d189e0b8c62341179c620b7a065c0170396197403b936f04b22054406800b004a0ebc2c88371022e032c119835b0832412c36f87588833345cadb80a9008654e425e85030b66243448788d510c610645eb8dd118b110662078dd10f2a31ba207cbe317c255345f74117890a15e40c980bb097212fc9ec809f07da118ca9c943280ef006c0ed95b90495009600b85a500ee045c20c91d3081e070494d84770eca1a84a5d802508b5106608b807708ee103c08b80170b2216943b2852d0d425254a5d814501161d84012929a834b006c0ed81a4881f045c03b8477022e005c4068591002e16943b2852d225a312c418859510750f6e67f88b519f1045e03b80170cba169408b83db08fa02143af86e3042e098a1edd1d3038233a41d783710dc6096424d873903fe07f428f875f10ea07a61a88235060a1dac046419b8916171a08bc0770b2216941ed811707fa14b208bc0170cba01dc37283db028a1b8c24d88151e8220342d28ce908ce0ebc2c8837108fa021404381170c9e13f40db819b106220ec24f9586822f045ca5d93cd08c5045e0a38f410e6e0b1c08b890d24a21bec0cd86db03d256ec27842c78b3e0b1a1edc017102a3d0403b86e5101a119c32e85910b4a412c0a294d50a0616cc486890f052225d492b81b70e550b1e0af80e10ec50696329824a80ef005c2d281a500ed0796182829d03fa01420d2c76507b505a60b4886303c905a692b88631ba21cea03bc1a5002e0ebc32e859106e2) (ReplayFast.packedGroup 6 0x1942cf80e701d206dc0204065ab362c5458b879f07260bf41e4404f81062054406839704620dc49bf86c50daa0a4494b8261009e0b0401b404f8462098402786ad00ca0974036d5632a790196acd8b170b120bf42d885c9121e2e647bd8b1c80af14549e44049963609a4590403d802e008c406803d15fe01f458b403d80ae005c40d803d06e216941cc83b500da00f40248515002e0dc40118815101a015c2cf81b701e20ed40889613090a038405080772881012600b839910360dc42d2813d002e0dc4011803d102a203402b81b701e20ed408896130142510402481ab246e1a2c03792f3011607cc03b40498046005c2cf803d036e584c0788371102a203402b83b5022202847cf873f28820e6440d85a5036a01dc0b2859f03b203ec27582130c9a412c02480648223584c5e78b291782161c2d7890f24ae0be2078c017007a0e6402b881b06e216941da80f100db01b40b38d5f23a503c601180171036203458b80a1007a015c2818b070b3e06dcb0984850b4a0ed407081110356185c345873f07c2575c96e8aed05f9038633184b280af015c078803d0046005c40a880d162e061c0a2851501c22be41c985d51ffe0f2439f846705fa1a849d7815509c252020c3c55f056d038602b8017101a206c40a802315fe2c5458b80750f3d015e01e801706e20e6402b816723a6051428a87052ab61b3491b83e107c61dac07780e102fe39f20a2c023160d01b68e98167027a1454382955b00da1b3491b83e10ed605fc391413da3a6059c2cf818300161b3491b93cb00da528407082fa8223005c01185a502220bf4350876521ed044600b8023036e584c80f807796861adc5a7405780ae008c00b803d101a167c0db8b170142584c24280771f3e1cfc08885150831044600b81b7004601dcb09880d10362e3207dc4850c2e17ea03bc0170732008c01e880d0b3e06dc58b80a12c2612142818b0700ee1b3409d86bb05fa575c39f841880ef021c03b40a1871a0b0a03ecaf900eb09a4585406186da129202bc02315f500f60118afb027a005c40a881b06e216941da81c1007a53f40ec81c12096019c05080572b12546c14b875f05a649bc11982c880af0764825804900ce002405d861a807b169409e8023002e206c1338815022203ecaf385af122220cc4868975074e08f458b873716262e1402b830b007a18f437286df0cc61e6c2968187244a485c147860308460184444403d8046005c40a81111036099c09e80fb2bce16bc4868975162e0c2c3568b13170a015c39f91e50e6e16940e08ce9075e0ed41b881610a5a0bb4078814503fa1d7c01e82c507fa01f201ec1fd03fe0ebc1da837104b2092c00081db00ea101c371851f0079051608882b1173101d60a280750c7613ac1008305053e0232185d44128d60e44595416194ca48ba09ec01701f6008c1cc86cd102a206c1b885a5076a06dc18586df0cc614b40b094bb08c63e34775813c861706dc1da881510360dc42d2830b0a5a0cdc0ec904b095e0124ac4813d2656546a19bc26702222c5c39b8b13009604fc5c291b1236a1e2c02bd60300ae2de2185c1b7076a0e640c1881510360dc40b081d92096019c024808b027a038425784631a4e56240bf404980920edc959416184ce1cdc589804b027e2e148d940cb8196058404442f9a8721e0a161c39116dd0196045806529410806a19829d082d07a60f48c2480b3016427e40a181424e1c12f41f3863e412a03dcc79197a479466040258406080403d835a8047005c01182310b4a00943509297093642ec0f9826d818a0e5c118837119d21d940e0862706b507ce0128017004616943509297018a08c485d837104c20e5c1da8765038200dc13e85d11fca4ccc2bb81f2843337d44028df6804b005c011808304620dc41cb80250eb616941da803702d20694ab2827d03ee221435441a586e24dfc16182030ebd05a60db91d3038605a2012c0170046020c07d8397046216441b883b5006e00940d2937f110a034cab2931310fa01b494b825f0d52095410c81fb042e4af4aaf88150dc609b4203882705f20f4c18583370102127a19bccdd22e214543ea430b9b160f0c486897511aa0f546b38d6b2472354217cc2f919820e4c1e4855f0aba3cea17ccd711a8e35d46b983ab1aa509b641392e509fa140c2d9890d24a2326c136834d05c63b42136cd8b1a9d06960128023002e069436a87d9252d06962d280170b22008c07d86ad004a209c0e083b5006e0e5c1188371102a1b5436e86c5252e09842e8805101021a4c0d2825d846207e42ff87b92a4602aa012c01706e2008c0418231072e0ed401b853d01f616442cf81b7004a4dfc07480e7008306ac02081690d361a3c36f826d26e2518c12e801f04960a8a136c0e9072e08c41b8930104da08fc354952305bf07ec046426d803e076c151416984620dc41364041872e08c41b8835b0f9a126c34d95070d0a1402012c017036e0dc40118231004a1b541364025802e06dc2cf83710046020c1188397076a00dc29e84c30b4a06d431a815f05220d4c95e88150daa1b7436c929704c2013c25685810926010428a88272bb600948b88645261224b2020c01700460dc411886d5252e02a440a8d170b3e020c1cb8591085e56dc3b1850302d20102148c39704620dc41ad86d50935080614f820509b5))) (q (ReplayFast.packedGroup 6 0x2fa44ba84e118fe1d14a87945489c300948f544db9922534458844d983ee30ba26acc4904d2322a25bcc9709670a1458b44b197ba32340928c5e895f31e4645830d197901de03b8c488953310c0ab8bee816712a405980b117a912a657b80b715f9042e085801889331c2c187821288bf06e45f9443783722be2213ccd10833337ca3c8c82882f157caab41c38f8e0e44b0188a70e921d340e142a185920682012c39d06f2060c118802481770dcc0c1839d06320a5ca258e4d05aa50cca1882a102e602ea207c11b12ed0cee14b82b0866f005c33342b7852e04dc8829531062e0ada158d25710c6499a119c67909a9070e414872481771c348284025804a1d6c0e1402584620e741bc927b04c2126c05d802483fb2434487897524ae3f145ae945f1731076e132826306a208cc0ed82ad0609069678587431d9105a67e28d3f29c6356201cc5850b0e3d6200bc039002e3224011810796120a1c61a40f186c60e1c2c4961b0c66109c456897524ae0cec70c404f83fa182200bc03902d2203401c8cb5002e06dc2c48023007230d4584948b17c1005e4068039196a00e40118815002e09ac2c489db17fe32cc61a8565161100e6027803880cb322c58288a9192900e6011803901e22004403880d086e161c5858065191503c601c80f1020e117c2c382b10f1e246441c84ab06be0a1c1ac8b1516060c344088b12820f03c401c80230aba16946178c430702368c3a28c3f181e19844088c41079a140c28d847d034903c601c80230aba041c6398c9708320e3407895d710220282083c40f0046041c0db83370b0e105a083cc31186e06dc24c4039802e00e4254810689570a1c58b44a9850e11860fb8afa88bf0a1c58541078046016e0fb8c0e8073103c8e980d3002e0dfc01184c309522c1464b8c8b083230c431080b308222434487891312ea2354467885108c2117c06881070072016c4e044a9881e005c1bf8023036e0cdc2c38499082f205420b44998b0e0ac4487886315fa2f5497f88151881123e4088cbc866f157466085ad066d120e0c191d308c709cc14844198b0e1624782440f881e10645fd802315f20a1c5f94419901a103c606858900462be45f98419102a302a224c78f184d103e00b840f0b1620341bf87851002008c02784378aba16c40788919107210dc3c7835f19b618246414437988230fc2988c2e885f30fc7ee8bea881f103c68644239022337a207c81b102a008c2c5840f162e337c621841988de1e3a207c023002e162c2ae840f009e1e3c58a849f197d103e1c9855d15fa310461f846f0c42575c486890f0e8a495c61788b5081e456220bc55d0b621e3c487959517d9103e18a8c2c88030e6c9b243fda7f2355a1edc00100490f563e4818106fa0e6c14b835b046e06742bf820504060f44075803d05921a5c37043c5825617e217dc31927b90b0e23d82f0855f0db42ae82ae81b73ff47d34017802e036c626411182ce00b206dc023002e2c241418c34816b0dac2524017809e005a020cc3f0a1630e200bc2fb002e008c0204017802e206c00b80b5036e008c06d85870562243492889750a1a4f944068491167d036e2ae8c0101b60e3c2ea83c881b715743ae82831a7102d601182fb002e130c08882c301b602d45b38bcb02ae2c9205acb15016a2bda161cc3717c6055c65f4111901a0f041618110878330dc1418b0a875f517c61b43999816517c5f9437b92ea01ea185c30b07d907ae398813903d50cde5f18fdd186d0c96621948d19810c2e33a835a85f7205400b42f99946142c64e42cb86f21eb2162c3730f690b0e1c884d88583157421b42b786ee1bba158c55d09610a861658872853f141424c425386a2094a148c3950dd90a3e1ae84f484db008c333425d80c64faa12cc325063e1cda113c36d0891084e1b0853684030deca7d41fda48e47920f9c55f06c61322027c46f05f9005e027801702d332a42368b08809f005c234846f02d2008c02741a586c612a20c3d45f186105a600b8c8908d2322a0a2cbef1fba310a09ececb28be387a07dd2570a9503c66448c950f1e30c200bc01701e2313200bc01701f603c4020cc2b189e010462c40f1802e03c4094c281050a2bf207dc80101e2005c07d8c4d196a32a4140859516c103ee07d801701e2048eab38afe81f7005c40080fb01e1044658b8283188503ee07d855d086e043e1408c4281f70a0461b40f1991203c464a8c8b0b0e1e3c00b8c30816b1f140bc84110b0e157411384b1121a243c440886324ae374451288b501e602d408781290e02215c24140f1991215746458c491002325c1c8862a80fb01f458240e18b12048a050cc730e8a324a03ec283186101de62b830d188d01961438c36809f2dd41408b628083161c3c7403d85921002012c2310049008e00b803d0b4a01042df86250d42126c1368017007a187c2d28017004600f4020804f06e208c435082610936189406285bf102a203440d8397162e019403b827d110901de2428183047e0d6c15086431d7a5502032d61304ce2c4c0259497170a2e649f68b1c809f1d943124041802e00f42d280830082013c03b84ab00c901de041839706e208c43ad816880cb55940fb820326d61aa2027c39706e208c43ad81a48083005c01e861f002e008c01e804f01a6020c40a880d10360e5c11883710a7a) (q (ReplayFast.packedGroup 6 0x4a468042c598ca165463840f581ea0cf2094c55f01e103d614282c501760e9c0948023006a1614b0888012ba20bbc5848b0b16262c5c07a8b0c894f162458b446b8e863e7a177c69f018e4a6ca5d82ee88bf011c9c74447996e165466544459f723302162c0bb050a584409480230d9e16141c18b13162a157c011926301e207cc58b8afb061a0b1458144379c7e524468d434b9ca2524469443399a5a3954a488bce83c70d7c62040bb8176204458a8c59100e337c2ca8cbe8177078c3e885a5100e0d2c6228aff18b60ce40568437121e495c2a186ff0176559a21bc5890abe18847dc85b1053e3134281846718a202740ad8bd686970a145808437121e495c2a186ff069510de2d287d1067202b414f8b0d0e520d2e05d812883c7201c0f18c47160632142ca8c7883c7201c0f18aff18b60d2c48689751f8a1046136956686972bfc2af83c3189d065e2c4838106c6157c80d905b0ab2065c30088ab116219a44ba88d31c320f0c375874f0ea9078e25981290abe09b47e289791302495c41c828503c62bea19ec28516010cd6121882c85c719e4a0942bb8d460fba159c7e12a3d0a9e18482b284f30c3c13c41cf90d63f020e6c1cd039e1f92138c57b0d6508f638583670c0d041e3a88c8081f70db41b58bd481b70e1c138943e813309c4a234007800e207404c40a1989e311c1718afe80ef30fc3a18c3a80cb2fac3a18be680b7336c3a18cd0800f026402d8077000e32240418819160a202c64b8813192a324c0328bfb03722f7464580b125fe164ca24886110d219e44ba89730936479c93a8c731186317a032c813192a202c64b8c93160a15a403280a11ffe0364645406584620e6c06d833518bd001e0038819101632d44098cb3196232a42c983b918ee07dc60d40079032020c153834b000e01946128afb01f6019404182a70696001c1c38afb020e2f4c05884a728920cf433c849b2229041e0128bf080cb020c153834b000e0e1c118806503ee03ec6048c8103722fac05884a728920aec33c875881f70e1c07d81b9020e0ee41868593094e2f8a083c38718f22f6c2c994b70f42111a07dc10717f1001e2cb8007088a08c41cd8ffd115610dc3234007870e0d8c2b48231047a07dc07d8b1313ea32f4640846b01b21044a1493472996555c3578679000e1d6463640fb83ee165c1b1823108420ee42708c5d18f252bc3ac80fb10d90d2e15385691016337458b8cc1069630340dc8bef296e218c456807f07d332140fb8c2886973374a57842110da494463892571156532caab86470dfe19e418383e918510a9e4058813162a337c66d8387054e302c0dc8bed094e0c341a54445984a0ee460a4437867a0cd61b98334820f15a41c38af907720c342ac858f2b06129c37f870b006a041c5e842a799be336c153834b99060bae0fb8c26854f165c1c28745061a51544bd8981112e20e415382ea80ef01dc6268b09050a322203bc09900ee2c146248c8b1016168c64b424189aa325a119c36d088901de04c805b103201da0f1c3630fba1f6c82d86790dfe38541a5407780ee117c608410797ee1c5c601407783c60e1c40981070482316462b8bf515fe06e45eb80b10932129ca248c45046601da120c437050a01961b1838716262be40dc8af709322c041b981d9048225e4456943f0c120c0401a8b03060e474c14b95cb00c9041e1c38597020e316462b8aff0ad210841dc8c45188e0dcc0ec8297062e0b5437f94cb12ce494488b8c4e820f041c2b48363050a3f5458988b51c261f743ed8b01161a19e437f917d0d85117e1428afa886f204c08341e383c6202c62d41e3901612ca083c285162901960ec926f0c36078c1db405b8132136c02d81071911016e02d8c311026019202dc8191016204c21b8c4315fa30fc620838708be2f54253830d00b5117e607845f0b2e0ee426c44379026202c25584e3086e0a1c57b81571629138e1438b12886f0d7c1438afb086e138627188ab0c121382271c9751fa21d14270c1f7160507b60f6896680b7016c61744db89b6048c62444db825201f2149c28315ed05de1408c3e813332bc04c829302ee205466b8b1109c2203466c84db197604646358569116a259c4b88975106e48e497f8c7f004a2fa2270c099052605dc40a8cd7195e15a4588811918d608c41cb8c07101a336406d84da82ef0264657817719ae138426d8b11023231ac2b488b512e220dc97f94fe89c332bc62a8099180e2c444068cd91d1a21bc41a954d19750a4e2718099195e05dc61e8cd716220a4c26dc81b19a90a4e38587df12de23448798cba82ef205404cccaf1922136c27084e718fe13b4408880719ae336465d859309c6026460383a106c615a411883810612023c2c68711032e22ac37f8cc50d5a25d413f8fc51622039c0748ccd094e0bfc5f4409986c615a411e89ef2852555ca65867b09c6001e1b1826b011e22ac928817705260d3404c874f1046001a276c4e718fe136c6488caf187a138c4088cd728be497404744e986be57aa273c4e103ee308a270c4db195e138462a44e398d6046458844e1900e336458885a31975136e6488caf19aa2c4408c8c6b09b6138466b856908421c2c45a8287180e16344b88c3d18fe20dc01285ab17d1138626d8c9119aa32bc588811918d60c3c0e3880119b20e1ca8684a71156) (ReplayFast.packedGroup 6 0x119c2c296070b5e336c07a8bea855f1614a1585b10abe336a12bc29f0b0a130c66185af0abe332211dcfc108e22c0a0b6d091101a0c5414b83950aea0dbc0c09105026e4e2415780bd265600041488257047613442f4852b279e00b4038816d023a12e229ac8110a6914e66399479192d14d66498535191a200405d8c97191214de2ae846a8a6b156c2358801192d136e63b94791969129663d94791995124661d815719a10126024866685a3394416894971c4d009e6768cf3004e33ba030ce5519ee018472942cb978a009c5cc406180c2390a085cb2716462c6405a8b248093124416280650142203400b881502160b2c2528b070d760ec409b804916510b2e40a82cb0abe107a165c58b28124944486886d24ae005c40a80230b4a55ec1e1850309b6121435d940b1e421d04717410b814220340858075162d042e40a880d0216206c2c5940924a22434165957a8a671aec15f8aec8a63506c046449189220b12056c0170a06561c0568bfc892302840328490821b2fcc6058c03021a3032248c80d09222be226dc137038113561b6858b1c7251f42d792a700b912965df8269179d0c461888f50883f32fc1348cde8217157c2ad810b062309a47b742d19c82142c72842438abe15845f641f38abe156c664414d88ee2bb438f948500fd042e2af855b1ea102e620f8cb6816f0e141b1858b02f6157c3e28505053e07cca3e890d121e05340a492570622150c20b889b0e06090c05c4013816e004a02ec05d0216063a050cc4505a2206c05043dd893e313a168c065014231244088c590abe2fd4627962d15fd028603282c517ea028419b8c5715fe313423785c5101a316a050c5a50382205462c8aff18ae2fd42d280a11856008c84882ab2536136c2e9852718a209c416887092345028640a8c590b160dac2528c51026e13542af858b0b5e2434487925124ae57cc37f83dd0141147e2af855b1d09135626a84da858b019468640ad8aea12145769485085a1c7c03fc1010b690196032880d00fd0196032807f188a02b46268aff18b606dc5eb8691102a3162056c81518b2169440a82c5015a161440d855f18ae316c26d81b717ae147c3508fa3292e243c62383152bc50b160db8023058904361b5810c8a3f2bfc5eb948f18550b1657f8bd718565234627407f80ca01fc624406580ca01fc162880d18bd146ea468c6480bf14243a1805e858b01941628b008a23243c14f450f87960942286c5851986347c2d7890f11ce14347e68cdb24d23322286cbeb24d22f9227ac5850abe16c4487925710c613d497f80f319621c2465544f597d62f84b0a8be483c30784acf407d9ba20b94054879080cb0194406807c89e7243c92b81e885970f0c418407d80ca01fc3e585a50392305c03e82cb2381008664a8c8d1862008464944f18a12324a277c1a50f5513b63a38b9a88d71424235413d921a243c4ba92571f8a04f476143af875e32a2086c58909490196086807f00c90c4e0d58bb080cb0c4c40a8064895f156c070431380ca2c1464b8811192612bc2c48b05002e322401a855d08de142418994e2895f325c4088589017655d46468c8b0ab64f94236831280cb019464b8b050b2a322a032c81b253a019401181b705270a4c5ea4065836e2fac5f68065095e017a273c7430ea22e5a247cc39247e30fa157c55324a505e67e28c72821b01fc0868179055e205458242af82f2165440a8c9682f30abc2478179162d123e2b08595078632d42778cde855f15841578b1707221adc9f2897912fe218c92b88d3162a0db43ed836d0b0e15844859441203e2c341b4c50308ce056a157c561050616541e1890f1886325c66f86a12bc60c7c614410d80fe043400b856119522c2c6608cb908de0e440bc95d70e86123a0bcc589002e1b3c0bc8b0516122c54157897529c6206c589417982f214241b48691086f32c41e0c81b191105e61c880170ac25104b0186b10d6a1d240bc8c951036016a0bcc5890ac216bc4878863291e4bfc0bc410d8ac201fc6608589021a1a7440a88111b062e847809575291e580c715874304d90436660841b021a10dc13683c0888f206c65e44378a0614145858cbf088e326c23b815a821b0e442b094412c061ac435a810d04da2c2c2c485610b5e243c92b88630312523c21b836d0fb61bac0bc410d8ac20e44a2086b50d62580c3a1874909ce2efc086817889cf1624a4781791e06206c7b041798b1215842d7890f24ae51043e3817906da00cc3ed803b0b510da62848c95045b206c66d41c38a0a332a086c3910f8e08b41b4856102f23e8ca2096030066243448789190d621d4434087e510c600ec0e1810d031d138e36785851752523c58a44e18c021a2205dc3770175136e2848c5289b3204462c44d58d76312a257c50917cd0dce7ee8c3a867b1e041d384ae86771e043bd87471c510bbe1d88cde82bb161429c412982ba2ec207ac50302b501fe07a807f188902ee397951880ff01fc07a8afe80ff03d405d807f1002315c9a5826d2c22203c39782ef189a39ec62d846f0e86368a03fc0f50176315c9a5826d0b0a142403f87cb2c2231641b18511123220e43048c110596311a03fc07f0252316c28483870e86586c7cf85330ab64244742407f8a120dcc7d1890d121e24644ba8839005601fc7488daf1cde076419d412999fe))))) (q (q (q (ReplayFast.packedGroup 6 0x15f41ba83a1030606bc156811b033a042c0eb8071059200bc0d0811d0aae027c373849502de0b4a0ebc6cb0d921b541f7881e821734949ae857d06ea01c41648271005d0166152805f0d8e009c26183a10b4a07241b7880d076a01640da853b0a8e075c085829703ee07a2085c4c30b0a16940e488150216330c68f85af0a4e1de41bd846d05cd042e6618d1f0b5e243c92b88630216150405484410cf20b9416f42e78986472491384d71142486a10cc2190986330c27941d7854a017c1d08059036a151c29d85a503920ed440a836f004e130c66186c708ce11dc37186e50dba5274904835103ae13ca0f4d051040a1dd49e785e525c5075e0fc81d703be032422141d78452116c1694059804e16142618cc30b4a072440a8d1f0b5e243c92b83b5054a017c406836f0a4e1b1c0f4805903ee046c2fa916f06f64cec06482d70dfe058c23681d682c7042c0798b1480b3009c2c284c31986347c2d7890f24ae16940e4836f0a4e016414b81631c9e0ff47758e4d225a1bfc08580f305bf138c5b441e9804e16142618cc30b4a072440a8d1f0b5e243c92b83b506de149c152805f0d8e0e8423384770dba5274904835103d207dc2fa933b01924d2416b912d0dfe042cb0f8bae85a34d7418142cb97a6306c7ee8c0e80d701ac57d42718342047493541a78e860cea067c0cf0b4a149c66191f522d2489c8e480b305ce31da088c0cf0b4a149c6618110831f15fc48485f882630a5c207411183ae45a40598b0881bb2d1c7e28b5a80b317d408d8e4e804f199c01380170b3e09c4152805f0306016407380e90262002c982841301ba0c7c0d58bb1047e0b74398871f05bd037600b8027054a017c02c80e701d204c460c407981ba2d2a01fc03f0221016600b80270aea09c440a82a500be008c1b781b70b3e20341d0818323a60ed403c800b260a105420980df0272069c95a85030dfe1cc438f817d011a48240fd862f06a2024ca96805908ce1b9c0e58679094e2c7c4b48b1480b316cc487925700b2584c58a95f31632129cb0f411197a63f345ac40598b66243c02c824300c3495c431834b2be633b4679949719ed0166487886329223f34620403f90c62f4ca488fcd1b35009e152805f002e09c4011880d0b4a13e402c80270356044401f852d097100fe152805f04e2008c0db8017045e205468f880d0b4a13e402c8027022211142c385af121e495c48688d512ea06ac07480e701a6106c2cf866301f2021c1e5823f271e1234a388121031e124424083d30e7e10fc01f867908da01845e582cb179d00fe910916908ca484430e803f2b79063e68f85af121e495c431890d12ea008c1fb843f0a0219e439f806106723e7c198838d031e341a030cd1f0fba0cc41b587f300c1050e4318d1f29223f3416840f9863e0dbc35384a4804f1694152805f04e2005c27c8059004606dc11788151a3e20341d091d3088a161c2d7890f10c6009c236810b0a8202a416280df171a198c24180872951009e13882a500be203400b836f036e008c8e984450b0e0e84a89816509f207ec2d28059045e205468f859f0306009c29692e521b6437c8cc921b08aa11744aa922308fe13dc6828776804f205468f85870b5e243c43181fb23a60e84a89831f004620341358663090646649108027021615040548143058a000c0ef80de804f46642c381d72bb603e401393cd0dfe12b416c44838742544c40a880d06de13ac3318d1f0b5e243c43181fb23a6008c1d08183080e021c06f8237058a527469380a90d8a1b5405584ad0c321bfc01385410215009e68f85af121e495c4318483069657cc0138060869757d41a544839a3e52446e882d185a2018202cc31f0b3e20341b783a108ee1b9436e852d001607e424193cb03f601640d5815f293a4824017835103be0b4c22d824a89f30a9402f82710046005c40a81b70a7a203427c8533022208622a0cdd12bde2da2222c22f102a347c1bd8444843308bc68f821908da2bea29ec271004606dc117881509e5044640a836f052e0c540888483040a1dacab885410aa6040400884408a6709c401181b7045e205423384f289f30a9402f827100460dbc0db88150742544c8e983b502ca54f41a88e4f1c9a562410841318a2a1aec0d3813080f312141d0859f030614542998aed085a067438f808d0c7201e2279c4f30b6512e69e58490826304c401744a581d2039c1d08183094a08a2117c267008220c4a46822e894b09cc0ef83468923167c27c84fd0916541a02cc05909f10dee1bd890c872b32b42488be6858b08dc4b54271854a017c2d28035002e05a40e4422fa2222faa0d3c4851b0105a61d0856326ba08fc69280de80bf0b1440d805e8143329ca3c8c7480bf0b1402480a100ca05a429e805e82db243448792512286218c0d390c313fe2fbc66f814b0292006202fc315052e0e5426185a5102a017c138890d04ae08bc0b68419848612e2117c585098602042d7960724c608bc658405f9812302c02f8c0c84e349448a19327162d08ee13885d48383302c7e68bd082d301940508049058a14f42d28169121a259c11d81c087e71294601423b8986161440a8257055e119c11d84190abe16bcb0392630fce140c2af90912ae60dac2b5423b98120fcc6054169a4a225d411d8169181914f640682c489a31c1c58a44b9855e) (q (ReplayFast.packedGroup 6 0xa6c13f817d297a387420387270a4a1f0208bc4770dba149413f912d06a2173a088c0271036562a085c25d087d041e10e925a81f30e840c180e701d209dc1a340d1852e0e840c183750bb6067415440b386ea039c07482c90a1d02ae1a883431c99022eada92e280f330bc7e28c4280d705e464b40618a0a327202cc0e701d200241ec832303e10116970821e807f0ebc65f403da6f2041c66e403783f60dd403c827f0d8a02ac3988244804f009c152805f0306169401b8375036e4e0c200827303ee0a641ea80f9103d00de01382a500be07dc02c4027807e009c26182a500be060c2d2803d00c200dc14c81b70af244149c1818d008a039c0d9806b05e233c44a083ed03f61bda035c81f0ef2360c5d681fb025501160fd8977008900de2d280370391011640f87791b062eb4095403780c200f4249803f004e130c152805f074216944068815076a1de401b8bad00d606ac0948bb1055e08fc486890f03be0b744ba88cf24ae044400186ff00f601145f080f319650116059804501a101ae1b781fb03aa01e413f86d50115018601e803f054a017c1d085a500b20a640db9105065a3894129953d29b63184adf40598b4a072401f880d102a01aa029c42f196100f601f802709860a9402f85a50a4e330c029938300c2016414c8375022e039c07481b303560b24094803d10020bc44a092af02160b6c0ef938506a9042e0c18351045500f607480e706ea0a649c184c30742060c40f8779007a4e14023810b094a09cc0fd8d2702560ae2085c4c30dca0af4085411789860e840fd81170b421b2c178897703f252741f385f5001208541ec411783f6130c66185a50a4e0e8440f87790afe045c08d8129244e472426b921b2796198c8904129904e0bf208dc6e30dba0f4411c827e822f0a648b7818d03f200f2085d227019f472426b921a80c3014c01384c3198600fc152805f065a01641ba806101ce03a40d982c9019e2004178958529b50186152805f00c203e62d082f1032a25da030c375054a017c14c832d0b4a4e0c01384c30742207c2bf806101f2042c71281a1040e045c14d82bf0789045e1d08183033a0acc1e8410baa7a0d4411b85cf06a903e61ba83a1030606bc08d916f033a0acc1f6818e819f577c60a8c29292e3092030c375003a006c099953d007a0d44a964059ab16014e01f802709860a9402f85a506de06dc4068815076a1de412b8037121a25d4085805901ce03a40d5807b00a6033c372847d01f2021c1e58061161207f458b406184ae243c4318d150986330c2c2814309ea0d2a02cc10b004e00fc40a8257121a25d448782a500be0ed401b81b71a2a20341b785850986045c030807b00b20a9402f83a1036a15140fd881506de009c26185a50a4e00fc37286dd08fa07e4a4e802f07964b0408f81210a1a102437f821705a9018692b8cc302364cec16b86ff02c6050c0304117876a00dc40681b70b4a077c03d805902231b9423e80870495042e013803f102a095c4878863054a017c1da8037036e0b2a02cc11100a711b417e403f80b200fc04e82a500be16940e481f700b200fc094809d052e0a9402f86c7004e130c1d081830b4a0dbc1da819d04060ff40858117047e118c09c8eeb0002014a085c81506de0a5c152805f0216002c1488237005e04e40b78eeb20e5045e2958477022e00bc20a949d0daa4eba08bc29703d6393438f82050119042e23b94932a76566483940dd92ea037201fc059054a017c01384c30b4a00fc08b81c926ba4414085823f2ca22ec208bc3a1101a0ed43bc8bad022e06ac5d8823f027207ac0ef817d076e07ec0808530822f0dbc0fd81d5020201e413f808b8d8a02ac398918280f30d440f0821c807f016401384c3054a017c1d085a5007e06dc882810b27060cb405e80e904a60b4201fc5a5039201642ba8493054a017c363802709860e841b7880d102a0ed43bc9295175a00fc07481ab047e04e40f5816f011641cc96180470a9a524c21d86df00f1022e26185a50a56045c36f808a822f130c2d2852b0a060a9402f817d0ef20ed440a85850dce19e4450840726e6045c37f81d703d23e8c2d7855f2c2611b468d41e9921e495c9a884d083af000c022920f242a135c8e2416f8b4a119c23b893f0a5616cc471890f0dfe3784a798ce6807f1de45d683b5054a017c2d2803f02de14ac03c81d586de1b649048351047218bcada808c80f301e49158dde82df15d44508067080e1b7c32b808b8c9616d2033c06726e654f49fc83b6807f20541b782a500be119c23b86dd127e48242d98351007e243a02cc2a500be016407480e70b4a0e84045935d036e4e0c1398302823b13945ce408b80b206ac152805f004e130c0c185a503920ed404584632cd24142045c2a500be01642d281c9102a20341b780270d8e0e840c18219011609f413981fb1a4e0404373941b012d022e152805f0742009c363805901d206ac2d281c906de203440a83b50432130c3bc85851986347c2d7890f074e149c0c1826b08ee1b8c37286dd279603e4139821703f6022c22d8d2728360b6424b8031011a1bfc2fb81d510f2222c1468289291e018202cc059054a017c01384c30b4a042e692935d06ea1b1c1d081b7021625dc40f95190e5a1c740be827f06a208741ea81fb040e0cb41648250821706dc9c18d2526ba) (ReplayFast.packedGroup 6 0x17c02d881b001a005c0028d7f0fda169404e850305e6009c009818106ea20445d4802d07360a5c18c81f7033a450c154890d12ce022c2d884170f82119c3438852805b005c0138117005a02b661d84e918f9004e002800d002e1fb402d809d004e0a9402f881b0b4a0bcc6bf801307360a5c18c88112286019c48680f88027005c0138117005a2f9c61d801318f90276152805f1036003400b80051afe16bc486890f12ea495c40880d1072651f47e881470e7e0bec0888107077e109a02dc00d002e00146bf87ed054a017c66185af121a494402d8c0d19a63f041f4405b801a0a9402f826b000a005c661805b013a04e40298d7f070e02b41ea80bb802e045c2ae85af1f3e243401e89750b6e333a056c017181230143f8846a813b003400b8cc3054a017c1358005102a016a029c00d002e00146bf811b0b5e243c43180b3013a205409c838500a611ac0a28cb480bb11dc653402d8a0a0fca013cc030a0a3012006c00d0b4a001440d81c6801b169400281c7101a009c05d802d0a06001402e8c0919b630fc66e855f06d602b449f8ccf08ee15aca3c9257001a3202056c0bb19b6157c0028c090aea1214056925704661f6c5f586ff026e12ea056c58b12f221b4487946b069a16c42288cbc80bb00b42848667000a00b428480ad054a017c1cb836f004e02ec2ba8503090a02f46538ca518660dac02e8c75052e07dc18a800d2b2e10cc1588bde80bb157c4ea8493054a017c02e8a4917be259c09b8768817b12142168575029902b60568c04804f00b4152805f19860be423b80270d96167499087670eda040485b86e70cae11ea013c02d004e07cc0029587025620ea02ec36d0e8a29249558fff10c20172013c2f908ee0a9402f83772a321a74013871d02fa128c9ad80ea805b169400281c7101a1694002802d038d02d61218cdf192e27fc5f7838509a900b605e80b5017600b4070c2a500be0a5c18a80e10de6090a070c315052e0a9402f836f0b1616bc486890f22b2495c66f8c432be63f3437f938917dd00b605d8037005a157c58a9015197d00b601b802d162e405466040bd8b4a02d405d8005181202f4606880d038d02f60028bf318160dac2af8589292e04b42d78bf906de243c14b831524ae07049d487da816b04cc05e80051a1a01de00282a500be09ac406805b83e604346bf817b0b5e02d448787c70726495ca208f9f28fa38e4311805b00ee0dac01987db007619f430086eb0ea612d449d86bd08ae255408984d310aa48fc66740bd826607cc00282a500be0384406837f028605ec2c580bd0b5e51f4487891924ae20e4010813d19b630fc64087c506c6191c20b82e1066904f62c5813d061a182432381e2828730245fd8c0b18060a5460040e1800a16940e38133000a04342c580b503e600b205accdd19be310c05a8cca805b162c2d7890d12ea49441c98dc3069a3f44a3581470e7e00b403d901508a22c0c0708b12827b320c63d80b5185d04360868c08827300145fd8c8f0a6a0e4c64b4133800a04c62d28150825b0014686412b84ce127c41840ad97fa11dc0564037872600da08bc01709b632b2088c539191d041e63b8c2f28be320a068c39917fd02f61c2838b18e502ce00b8cad06e62f9a04ecbff17a23f745f9404587461fdc3b38106806f0e2c64240278bc2178c15d40098e86371a002c027000a0a9402f83210b4a02f2002c027000a0c8c408803710360112002c005004e206c2d2809d004e206c01b8017006a16144088081100e169409481c901a216c4004813c808b005c01a85850252011201bc0271036001439480372b1604dc25e4037804e1efc152805f004e001439480b305ba04440598027054a017c40d80050742060c2d281c906ea54bc01b83511a4d02ce152805f000a009c2d2881b0166027604e81c8816715d439483a1039204dc9ae825301660ba408b411b8ac215745f041179a6a12fa01cc5890071002600291051c4a005c36785850102009c39482a500be0e84a9795bf19f60024098949d0bda0342088c313047d03e668a80170b5e0a7c5d48cab17ca055c61c40d181a2310a033c01707290016152805f0742060c033800504621d6434781ee800b001400b8027054a017c40d80350b0a019c0fb88070252204404085b1121a25d4035807901a23f1406ec2871605034665a878f19bd019e01382a500be206c2d28067017b0a640e440679036016657d804d981e0a1c60b4045981e112460d4005804e2044152805f00b21984002800b02224d749a2935d06460e840c19087045207ec0fc804d0e320b340224005854a017c02c8027064619842d28477000a02140438111009a1c9c38c817d0dce07ec080404d809a17640044005864619841d08183210e07ec11481f90002077c0028375094a34941e580090e32087a02cc11106ea0a9402f86c7004e016432a86490f7a1b643d785cb25c50166013811126ba019c3df87b3079e0a9402f81690cce161401380d11022201c2d285c1066616bc06e82a500be009c9ae857d06ea1b1c08b80bd02363634074805907b21a6400080f90dcd046e23b8c18822f0dd40d0912d025a08fa033c2a500be044401380d100ce4d7436380b302d2199c2c28811100e0e842d285c1066616bc08b80dd81ba2432033d35d0d8e02cc1d08066822f045c0e585cf06a2))) (q (ReplayFast.packedGroup 6 0xda02dc05f0266001409880751602016c09cc145160d016e0ca8b151612016c57e4133800a04c40b1847110e225fc099960918da04cc134813c82670014010813881af008409b405f9a1a206c02f84c3026206bc238832b01ae4944438890d12fe05a413496090266173478f4133804204ca0b4c0210b4a065415585cd02d2213449f852b233106be02f81638262058a0d2cb130a6e2c2203ac13100ea06940d7851f07b906be0988075034a165402f81af0382157c142957b1062206c77f41c180420c420d7c47110da495c2ca81af1fda31920d7c021083d06960108c5b00420e3c2389251121a06947b7860f1ea50696010855b0026330203ac12300ea2bfa0cec0210ac2156c6904195804232d462d832b162d063e0108c0c82db01d4091c021162d02d662d8021800a05b405a8021024606361438c2c816b02d4010818d00ca20340ca40b5831e157c0918021031a0194406801718c62c0401a82870b0a30b405a85dd06f22f620cac5a50b7e07220c7c801004231ba0c3c3790f7249ea0b6c0211601048e406802118bd041e2ae8c628043201c010409d859e11bc04e40dd90c61442010c8010041008e618948f17b90086010818706f20374152880d004609b40b18551192606342ee82850251037601080dd18b208c466d880d192a0d742d280230516034c0838c0b0c22177206ec021101a325466d8383274222c4469826d02da50aa010c80d0042324c5898287187d0086010855f0aa21c2c333818f01f216341c1812306fe0374617418f804251cc4b888d3101a2c143078c8a831b20346864021901a00820bbc17718ad061e406958a815702ac72841859882523465f417984620dc494b808304dd058e0b18b0082df2fb466d802d199105b60b1846d09a2154465e416988ce11dc49f85b282c72c542a88b1282bb090c57b8bed17d612745f14157820211dc2204151800a2c020a2c65f08ee19dc2908153080601a41dd814526710536a3d90771c85052e2768bcc82930d04af640e181c23c443a38ecc828b0834839414384822fea045cbef0116337209eccbd0aa232fa09cc13718e1016e1b3805a826f337c2a88cdc826702046318cb5196608f4658412d90363022095cc8d00ee3252094cc5318b2154462b411798a6312462d8027188d00fe486890f123225d441c8129007e325c5f7811719bd00fe14793e517c6322c01f8cbe8253246441c890f051e31245eb8c5b007e316208dcc531892316c1fd8c56822f0e0c086411390be39e41c48ecc82231ab42f9410d86ca243c868891881170d942b0808a820f162c1c2827881f34e8492e947281d71fa427740e189860692068c35d054d02f6094800681030204003405f854a017a024c2a5009102ee2cb856480db0d4403640b7830a212205ac46f29124bfa056c4670b6201f6487886324ae01f2055c0ab179501f603e8232800745ac00140aba91a3d82050c58b0eba1592033c58900cd022e2c2808a813b11b46b1408b8a1217c202dc05b28bd01de1d4829e80cf0e1c264404588de011202dc68312ce00cc029d25112ea1e246e140458d7e16c201fcf7506b100ee8e59227099a4872016d07710c6243c285842b04b5009e7e29247011d006610e83ea802b167417886cb218e1b9c32b8044802711b406c83c8801b3874108862f0815001600285a5038e0034152861f00bd003600680151002004c40380188027003400980151002020400b82a500be057400285af004e24344878919101a494492b883901a200b401b86470a864904a3f83070dfe051c069828b03ee080c5d893190156083a01bc187191100b64008021992a31041438b148033006400b815d2ae614246588cdb07e232f200cc017005a334200ac013001a008440880370cd6005465a84a919bd005600680130042204401b866b00ce014c2818005007e05ec18c8297054a017c1cd8081002e35fc24987c70726450c0b6886112ce16c402d80fb0fba214c32f80150e7e4aac7e88fff0296131c0a4897912fe21fc01d841d00322f8202dccb318823f745f64053800a00340098021102200dc335803f01020a9440d8493013a02d201fcbff18162fcc0ab8bd0806f0084408881b001a005c00280370a0600fc0298427022e0444050805b188632140e7945e80b7197c1e6947908d231e2029c0d1181a29e45fc403f802e30146568cd319a202b46474037801a00844088081002e00146bf809d0b5e303466984a1190900860068017000a35fc0109573026600dc2848cb119b61e3c2379262806f003419b4021801a005c0028d7f002616940108037010216bc487925701a203840e340378042004c15b80528043003400b80051afe16940a880810b5e2434487925124ae034408380371f8202ec66940138026201c010402d802e05746568c3b07e232e2013c01702ba16bc486890f24a2495c068803f020e3f0402d4021801a005c152805f002605743f68cc30b5e243c92b802d004e200401081f7184e0d8c20b848f0d06306a02dc017195a33441cf8c3a804f00b4002800d0026009c00b815d0fda330c2d789191072243c92b890d24a220040108107027a3f04667402d801a005c661881500ed009e00b815d0fda330c2d7890f24ae20040684013801a005c00282a500b61e0440d8013181a325c6698c43199602dc2114013854a) (q (ReplayFast.packedGroup 6 0xac64a802b007a06dc6058c8300724bc4116403d807e00f4020803703ee0432020c03d007200fc020805f103606dc02d846d180200fc02f881b007200f402081b700b611b465e803f007251cc4b3925101fa0d3202dc55f0b1216c4487925728e630fc4fa805a80bf00fc02f846d1915017e01e8c31139e00fc015805f0d9e01041b3855f0072162401b826b0b6202ec4878bfb24ae474ca3987db1fda03a40738c930dfe0bfc646405f808200ac01f855100be11bc236843700ca206c09e4065805601946498145190d017e02085510abe00f401c803f01ba206c61f89f5036e016e0508c08808300ac1758036807b00dc1cd802b0072162411885bf004a020405e85b1121a243c7fe925700ce302ca39812d17f500ae01c8589000a00fc01b802100b6017c0d4802b1022024445588b124a225d446994550e7e00f4333804108b2042403d819f08da16cc2818bfd2ab6120411f8d2502b1010600280911162234c020846d017101062c485b1013a156c1af8c7b009e331a015c037007e017c0d4805b007200144088091115601044ba846d020e32f408e802b0ccd041e01f80050072016c01b805f03522044048804108da22c446980b98b1220c405c4091850e30fca868c2c80830df402f9519008200dc17b871b02fa128c04888110d3a016c01c8589007e22ac458925112ea234ca2a85b30e7e140c083893f098604cc0cf85a717f9041e87b820902a60eea020c037007e017c0d4805b000a063402f8811006e00fc0d4805b00720a1c61f80410445017e02d8039000a005c333810700be2044087cc6d004e320202fc03900b600fc00b8667020e0df42bf881100bd04361438c0e80bf001401b828700be30fa083c387000a0fec083846a80b70df401c800500b62054a8c881118be1bfc649810d18e61dbc27895750cce0424643410d806e20540fb8c1680b7205401f8039002e199c02d80dd982e07dc01b409d987e30bc02084af1871016e010806b01ba322201cc03f006e008401c809d0b7e03e201cc02100b6303438a8021196a157401f8017007211bc2d889191072016c606800518e200dc0478c85004a03e61438c42813b0084389805b8b4a068c0e3803f013a206c010800519be016c4b888d30c1e330204ec1a30261019e1c3803704620de40c0839b013a407c35681f700ce22141018205003a4c0429f844c81bb4c94310406784620e6c3ad820507b605fc1304065800a04ac62f403f807e206c01f8b0500ca2c540338b0f002e04e42af8151006e2c34388858d08c22c0a033cb0500422c5c0a880271606118401b4065902200fe01f8021162e2c4c0a88b150b1251cc2af80f112ce25c458281b724a225d44698af9069a51ac2d88451161500fe0a8881500ca00fc587801702122c1a032c123160a2c34589826706ba0c3c2ad8066807f00fc091405f8d3e080411881f71eb500fe07c8b04806f017c01b8065007e314c00b80dd036e2f5c40a8c592a1631441d88c4a81bb017c01f8c490822037201fc05f006e0194261803f102a206c094403f806e130c02f8065004204345eb8c4f15fe046c2b083c3102200fa086c0370986017c03280210b4a043462d8c4f15fe312408d811708da0d741ce881118b2157c3078da328da243cab3956f0e7e1ab492b83790cc20c743ee83cd0cf214840ed86e7018e11f2086c05f18a200dc032805f0042130c03b84d90235037602f8afe816b4bcc373405f80be00dc03280b501ba04342ca8be3102a206c65f813d197a09b43859057186d043606e80b500be00dc032810f0722584c5858af70d6e4f941b28137203e51044bc84670a06495c2b5810c821f037405a8037021e01920b1cbed20ee332209bc391002e2c3c40d81a4821f2bdc586950b021b205458a40dd80be037405a805f006e0194582810d1616043c57b4133997204760848c9a821f1adc2f940b5806e06dc02f80b501bb16541428c8a816b02d406e810f018e1a8487b8b06821f017c5828b0b05822c22086c10d04da0372086c05f006e019458a8b05102203e61fd8b1281bb2bf41408b04816b06dc01b408b84da0c9202fc021011602d402f8bef01ba03e440d8c9681f3008401b80652a16332c3e8813719a60ec465340dd816a008401b80650116017c5f7950b199615d42af838301f2043466e80dd19a600e47d183690b61037601b806506ce0a940108485044e145c45694ad089e0eb2045c05f004202d466f80dd023a325c1c1810f0042325c01b806524be022c6698109194d0476010881519bd0376010805f17de337c01b8065199600b44088cdc816b017c01b804500c901d606e9076808b01d4010801717de32d458b8039008901d601085610aba346202fc037004212cc0c481a300424a7a029c02117dd00de01b8bf5006e014c1638037031d014e57c8037a59a04c401b8aff00a60e4c62c855f0026313a029c037016901261b387c70b1605ec486890f12ea014c0e692570fea1fcc01987db0e9a1d24334870f0ea900de09880750b1600dc0248667002e05b42389251121a017c0a2813304d232fc2af82850eba206c08e4133804221342d8855f19bd017e238886d24ae04c402d8269004232f46329473083d016e0108cdf18e251cc66e4037826201d402f813300b600dc0a28283186500de238886d24ae0cac65982851036) (ReplayFast.packedGroup 6 0xae016802a81c3069c3bd4025804a072203ec4251242327c03e40dd84520bd46d3404b8e6e04fc02580e323610256a85805c8093025402440d78652546a004c747001101ce0399492818b0e1ca4340bf890a12340a040bd81d6038478640bb8042011205cc475000d02ce0408283011502c61408080815b01dc0298045061e02ae010807481531b7c21f80068143206c0294005800a194204ec005068902560028daa81230014603408b800a30f2040c00518a901f6002847280f700146624079800a3d9a03bc005192101d60028c6a80d7001475d4067800a27ba032c005199901860028c7e80bf001466c405d800a2fa202dc00519ad014e0028cd480a30014650404f800a308a024c00516a901160028b108083001465d403fa2420f8c201403d836649e40e440398d36551a01bc7cd0f9e0232003c005000d00ce019816114ca48143c6923a80671bfc47f8a6524621e4c903402d800a0ad2015c0051b9d008e02880fd020a44ba010c0050231005e273814a80173b9c002c0050016008c01080170a3630b2010c041002e09b42c2800b004200ac01b85030a0a05446338691007a318a015c0170082205463740278936014a011c01702a1002e00b800b17b100860108c71002f01140118017004e00b40158033007200fc36780490aea0ec4113890f0c1e326a024c03f04da542c024403faa161624281803f007a012661c948d196d00fe2c48503007a130c2d280610cbe206c176811105e500f62ba8561015a056a01cc02b0046011400b8027005a00cca8585890ac2140c586815b0aea02b2019cb15006609b40c24033962a140c2618ba9194a19dc32f8477080601a40c292bb05d900ae0138017008a008c02f80490056002c5ef402b8a06197c0058be308da00aa016c027002e01140118503005a00cc01c86c11932197c1e080bd079900e602280270046140c00b802d00662c1c32f881b017a0f34582403399661b0458a402d80162bdc5f68be117be11bc32f802b879a206c5ee4027808a008c0108027007a01d4091808b0042070c02e80f4802f01140118503007e15840158017005a00e413686cf006615d424280ab076208cc583890f0c1e3c7a01cc5610a06002c2618cc319b615d403e8418805b00fc0158017005a142413686cf0072013c1d8870b160e415c619404f830a2c5201cc00b02de2c3461c86f520ad005e00b80390d9d00ae01f80211076329c015802705de1b3a01fc00b02b900e693185090d8232c2019c00b045d00ae010850919b9008e01c8045006600fc2c4804f0ac216bc486890f12ea218c92b802300b600dc45a80650d9e00ac2ba822701022c4a032c0211f8a01e4a488b0280b716242b085af121a25d458a8c83291e3f141368c40804716242b085af121e246441c890d12ea002c010805b00ca3dd41e3802300d609b2032cc9519060c241e3404f807e162401c804500be157c1b385af121e218c92b87db0dfe013c367802b090a019428b8a9e80cb162402f855f00cd013e0228033007e017c2af85890b5e24344ba800b009d00fe01c80450042010401e856100ea01ec01b803f0d9e005c24285170aea08cc48787970b5d00ce022804100ca206c0194037806e09b41b885291f4500ce1b28561006e01dc03d8589006616bc33c890f10c6495c3ca88b501522c4c94b8081a91e30fa03dc0d704da008458b8cdd1f7a310a03bc561006e0e6c03a85890b5e243c4318795162a02a405780b1188232cc102817880eb008466f40658082206c032855f007a1624033c5af121e495c45a800b17d50196022805f80162fb202dcb05011e2c0a01fc0210b0a2c5ca478c428073002c0228d1f006e00e42c485af121e24644318839007e0d943ca960520ee02a40b1804b00663dd483f8679060230e494b84b0807f002c0228039007e2f92029c183073608c41b8929706b6031405f829d040600ba01fc00b1a3e16242d7890f10c6114c0b14039808a00f401c803f10d225cc010865b19bd013e7e28bda8093002c57b4039804200e2022c8150083002cac5403f84da002c0ce8021029a2c5a01ec00b00a500e603a8cca8057002c13680b2804f002c022401381ce3492005c037007e0014005801318be009c2df818c804f00e40158005001631bc2af801318be00fc01b801718c6199c2378da30ea2304c0fb8c5c802700ac002800b18de157c01c803f036e2fdc1c9801318c9002e01c803f006e00f400580410abe009c2df804908da00dc1358c7913c20c240cb40498b1216c41438919012a30ba013c039001601042af80f106ba00f4002803f0b4a005c333802700ee043c63d8c7708de1884a36890f0d5a495c60a87dd0cc219e41e688af0dcd010601584d1001600e42c4803d0056320c04788ab12ea515439f803f004e0d7445888d324a21b3c00b804f19b616c42d981f30a0612140a28cbf033e302c2cf85de801700fc01e800b08da010401c8c8b088e0eac63c400b80820d9c2af802b0072162401f80370b62243c92b94730fb63fb437f804904da1b3c00b805f001606dc40d805a801715f40c08c93191a2fec57695150b3e002c0978135260a1ccc20a815880bf157c2c485b1121a1f1c01b826b02f60e4c00981cd017630da024c90d12ea01042af803d007200fc01b826b00423f1403581b717f20e4c00980488083)))) (q (q (ReplayFast.packedGroup 6 0x16fc5f7849918e2492c0ec8c288063008c25b402b804612ac64b402590323372011c81d00bd007e5ee80af1609006e1328235063a05cc023400f801e002601595c5004a0022007c82b009e2064ae28007009e305c612880b050e30a4607838703721b1c5e984991825002e08489788013002400580b90176003c024802b046207140e381c9036203a41bc801b003e03040c3825f0546095200dc02b03920de40078049038e039c07481b1046200bc00d819309ba190a00dc02b03924a6c003400f809200ac1188009017607140e381c9074201341bc953d04fe15241ad801b00621b5c1304009809e202c011800f00124fac40c80c28013003c7ae8023273200d4005806300d2002419685230f5202f407e803b019e133c26591c6817b02f406484cf09ae4652064cdad22f5002600780631032008c01a880b2b220022011c00b0a32003ca42903c801f002c01180071032204c196959101fe003c60b8c15184e309427f8c1e80131de4004918d01fa47ea061d591065a00d43bc8009020902f68cb91a5099a45fa007c51d0cee1014037800d81360034077400b800e002c02481c7001e0722026c3a105d206d2006c01101d9002e0268819017a024c23c80c3064e03fc06386a10046002c037800c8187024c23c802301864ccca1185c30249030e05e809308f2206419680ff018e1a841ab86650c5a002e0df800b2b8902f6ac88819009d008e0278819065a564401140b5867e4c02055d1ab2a6e462204ec39122a100260048dc50ea2384204ac477000d022607a88aa80f30d840c5407181120052036c81500b501561c0805480d70c34691404babee044a023c39d03b5010e2b6823280630d2403640298616155a013c19b0ed64d04a40841501ed0056206805080271a84013400f808a06dc2df802a801b4b4c05a4005825a07240288477025a003c2d082f1128203443e880bb271a0ca400680ad0d9e004c00a801b07fe17d42a685d700090056096800f0b420bc44a080d10fa202ec9c68329001a02b400a897700e204b400780d10fa202b400685a101760ca41788941271a0044009801512ee15f4017811503420d0c145401580261b3c07481ab047e001424485d6800b149c00291f3240213348e14011825e00442cd85a1001d004601480150d42014423b83a1002200c40dc95e1028a524c22f81b48063014423b801500520044018812f001d00c617886df0d0d0046014812f002a10d421c86a10d321a74346805108ee060c0188101006e1bdc2ab84870a4e0bc41d081b92bc2051496081b50022117c901811b0cc61b4c196959124b60edc03c804a8063170c40f863905e100a60978015086a10e434c869d0d1a014423b81830b3e0b0c00b94850a32207a00bc69900d6040200ac00b1142014423b83a1002e198c37380150026030c13e80de802b002c0288015002e11dc331803107c20f8c0e485710a32053c21d8415005e03240ac84810d8e03c40148776806306ec09a40179c3a002a00ac3e108ee0052007c133103d00362d083bd05e1002e0058043001a014423b83a1008e202c2cd81bb03721de401a832d2b2254ec0a281b5271e00c403c8017001e47ec04e91ee80f31de409b80bd050e03846cc40478016013a006c5bf0462536c0958231008e014423b83a10b3606d4074825d0b860032023c3a110fa0ba2021c00b00a2010c23b84050a32013a021c59f0742011c95f825d0369002e02884770cc6431c373800b04fa167c028866308ee0e840da816502be0eec0218519080501ae01b95548087011406880210156010c03586bb012a01e2005c05108ee198c373813f00161b2433184770b864482005c0510cc6431c3738779008a04e400591fb01fa09f48c6413f8282014423b86630dce1b2436290c7027e0ca436383ef2b62166c0dc83a1028a09f40da4145a2de17d4064413f8ef206ec0db8815063e0964005813f000a03ac8dc414180a211dc33190c70806147406887d12b5104f609e91530492459a09ec247049a475a09cc12d015904168b2810323f503fe07f9137020644a207fc10501fe456a09bd1fb020a44f209ac1b7025504ce3e880d081b72d6c5a88b591692036c5ab413183ce03f40819144825f06ec096c1b7101a04ae055805282531b7c21f412588160142091c1f7009d04760c18557014606d208dc40700a1045e022800700ee045c04081a902330a1c045411780ee0a1402241118b7e001a087c375054104262ba856d06da218c92b823303220b942a682e2820f059c8e987050dd2556a028c107190e2074028410780a2202c6538b07020e0a1c61941078212041c6524109821201440878c75122a15b41b1838700a20e9c18683b904260f7cac18d230b1e1bfc090803524b23c72087cc1900a22454086810f11660c02087c38700a20e9c45588ad12ea495ca1f80f3006a141c754410d862e05c2084cbdf160e001c2df82851895041e409805081eb165c1c9925112ea370c3f99609028e1cfc302803481d7017403a812500f50226044809300d2100a055c061008a02ac075805e81e3167c28a805715da079438240eb80ba1d141c680410b261fcc4bc925724ea034206acc6d198e1c4466d40d1808a016c0108007102a01dc0308075050e0a14045808101aa10a437f81d101a2224c04740a58b260312016c0a506b5) (q (ReplayFast.packedGroup 6 0x3254618951d191900a601c8287188230fc7098c3880330a1c00c859717e5002601c80090312324c03b94f118e5006601c8287185e31041dc8c3e8017198c001c05b00b206fc001803b0042002c00386a102aa01c2005c00b004222840018093001f00ec201400b80160084001809300763874201400b8016016402f802100ca54ec02780630006024c01c803b23a6059c2018007007610f408580692902023c0cd400b800600ec0214003812600e4029803b0c96195c01b800307ea0fe4005806f057a4a2c03a86d90dbe006406083a1001e496c1a88343009e00a4008804c801f014c001800b057a024c32b864b0dbe006403a83f50076059c27d876b00fe001a005c09300060fd402980c107f200ec1d0809d00e6474c70e400380b206fc01d8005012600e436c86df006a0cbc02981830cae192c01b832d1186008404180a90016003c57e80950006112c04691750492455a046c24d048e47a2005c03b04ba002a01ac021000e024c32b864b0dbe1b6402980a904e6506c04690a30356060c1d0875b02921dac01a803b0de24254031803900c2003c06d40a98042030c01d80530742027437e80a8818700ec005409380b2014c01d8093004206fc1d080c300165084979806f0139030e01d8093008503060df805980b2001a034c09300d20f849f5810121ed00662a6801880b3014c2df80588093012408740538182014cae28afa80cb019424280ca8183001403080c1098a2d6a060c05b00c255bc0a140bf810e02140174083844a002a00bc083002d02f6228800480fb040c03e40bb80c2008a03fc64b00fd02e607d8cf519290266000925480ff011c32b807e8087008400a401b80761b9a005c40500a1001601c8cbd00b6322c002803b0042016c03180610086199c02e8007197e330400d8be30016515a021c6671616322c6008cc128f20a1463c8c4f03ee3072002c06100b602e404c8043037e2c2c0038c01198200146328287212230da021c09900c60174021800717c60ec465f40438076008402e804f0132121405c806100c6041c19e8043000e2f8c65f81090981010e7b1820b1a3a3b840218554813302e4031805b0132017400dccb716162f8c65f801b0e12542c63c905718ca003c0868c3681332c2c0318cbf017201846008cb719820e1404c82851c26560c63c81ed189d02e602d8c8a8033122c00c40b380924a8a040d2c504fe52741a180cd010102c60428124815b46a48cf914d00fa464a050cb312c520f9204ec05f0369025e33686aa812b098c09e8afc803302340be8018811f184c9574031890a023a000c031000100b60168000800b00140004091ac460002009c0130001023e93f80008117478c000408989be0002040d621000101ee95c800080ef239400040758b320002036c5130001019e28c800080cb15bc000406390260002030c80b0001017e2cd800080bb06e4000405b903a0002029c1bb0001013e2de8000809315cc00040478ae20002022d35319b501062dc8000807320640004025800216649678024805700042cc85730302093c01c8556804b02fc27d40218b860002004c1bd000301140108075004a024401581b700ba0104000800900be03440308e3d00a6206c015c07702320094048800101a2002402f807700c2001c20d80670092008402e8075008200ac0474025808e1fa4012880100a6016c010807506ce010406c804f00c601da027c80d008f26dc02f804f00c201041348046809f206c02994f101b2010201cc06f25cd00c6051809b257100b6246824e80370e043be400581125432000c009009e07dc003801b009e0c6c05d81b7005a00142ba839d090a059c8e986cd246e04ec35d85bb00620d4c3e687cf00020c1404b80dc8063474c0b3859f073a0474218401b80ee006c08b95168037207c01683a5000a048c03b801b0162022a00dc00703921a840328379018e00e400d402d817600b402e806d006201ea016c1b7005901b6036802d817601d403b80bb005a020403d805b00be204408b80ad00ba03ac2b3408180f6071c022950b000e01741438049011500b64068009038d00a60168028809301140db80770b7e0122032c1b70372003c0224063861e534c21088ab0a5e42fa026c129002900b60168556803f007c6184031aa1601d2004c03b008a203403b803100120142024c285010100ee04a80508013002414290c7010100c603b80070d420462009c4750a3a054c201801500d2021c1dd802f2672028c1624005903a00ec009880d1036017c00280b3008900160308065000e0014018403b817600ec40680228077205402d80750142010401d93e5008f048c040403b8e1601044bc897f24ae21c4079805d036e02440cf8044802701b4022802100ca203402f8075008200ec0db805d002601841c691510141004e0db805d000e206c0098053013a020201dc045012203647d580a0806351e4048402b8b260e1c45588ad12ea218c92b94550fea1d2c31186af01e60b9483f84e0804b201c011c025162e00ac6068023192e003c14281f718b5009602f80251026337a012c02b181a00ec0118c97162e001c0128c710d8e03e2012c03117de008c64b8c850702017c24c802480772c5c01187a2806300ac60681b900bd00ae011802b1886325c1c2805f000e1a84409881919be33740188c5b0462) (ReplayFast.packedGroup 5 0x184011801900110056003800f002600e4008800d07ae0142008c00f009a005400e80110136000c0ff80070082016c0e98021009e01440138046802b004c07740118026028c077400f801e00dc008804f007d00460098011000d004e01080510016000c01d83e3016100460078011003601440058003002634942a98063007209ec13a82d10e6e09d413d86d50042014400580030076005487b8217017e066430c952302f9006e00780110042018c02d8051001600e4001803b003601340fc80150436009404f80311a4a004c02481ad0e6e04c407180ad23f202f49054031808219b42a9805d009e014c05b8066804b000c007803b00a2002c01080110036005410b821b010e100c0fc804d006e017402d81d3009e018c01c8017004a4d840cc803101020d241a782d3076606b439b803301aa46c49069201240a049c8f6402580820144001803b0016008400a8087009a00dc02e806300c200e430580b5017e01247d7848d0eee0094059405380c6044404b400f8076014402c804f001e00fe00b8006801f00fc0298051000600ec0058021002a021c02c800f0d5a006c008809f011255a4037403f80a60144001803b0016008400a808700b200fc00786ad0036004402e804f00b64d84003801700be10540249568801f0194001800f0442014c0288085010e004402e823b0076014402c801100ba0084031805b0016018401c806b26c200c4003814302ee0eec2fe80aa80d7018403586d10bc619c433981f5014e0122007c05100ca004400783e100df017c003406b80a2002c01d919d2322469c03e914a80cf0084030803902d60394a40405f808201440018085010e016c0e98021009e002c0308039002e105420986d10036040404f80270092035a007c0510042002c00740538022014c003402992f2495c031805b00522c12008c05100b606fc01d800b00be474c027806100b2001c0088017086a104c368801a80bf0144032805f07ae001a032c02100a2002c032405f8082001c028806100b606fc8e980670096000c0438005010a01a40108063007243dc03d86790a9a105406f8159005e0d2427d811f0e7e0484035829302ea017c022806c80bf05d402f806d80c6016c64a405f80d2018c03083ad00f2017c0578c4080d7018c02d806100722f5c0ba8e6d1cee3a3c0358e9080d3018c02d80b880cf0144001808700b606fc1d080df058a001a032c03b0029017e45588ad12ea218ca608bcf144a2ca200bc0410076005c0454047808e055a008c03900210166033948480a71734028404d83ee000a018c06d0061010e0368090806f07ec0014035a4ae00a601c80291926))) (q (ReplayFast.packedGroup 3 0x5d45ee401d80d2018405280228037018c01c801f003601140ba8bea8037007c00e801a803f018c02d80391a1205d4787401d80c6018401c801d1a523dac2b38f7c803b05d41438bd48037018c02d8039172e2f2c5d2805516490066034802100b60144005916d003202ec2c980c5003d006601d8051001600848b8805b0072006a004c051000601940438015001e004c008887d000a034c010802d09fa00bc39f8019001202ea00dc10303b90026002806300b600e4004401980c6016c030803900ba039c02580bb298200644bc803503b90066034806100b6012c2c994c1018a00a2004c5931ffe028402d81bf00c6) (q (ReplayFast.packedGroup 2 0x598c0154003808200042428011001e016c0e9805100c200e40df81ab0086015c1f0966325ba1ddc01e8aed0bde5512000c011001e004c010804f00c6016c02880610072000c002887d000e003400a806500120f8400b800121ee0264a4080bf0cf2040402e873f2a6e1be4a38812100360064183801d00da) (ReplayFast.packedGroup 1 0x2880010042002c01d88a108050006007801110fa0104001805d00021214008800f0042014401c804300ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41597 : (runProg 6 (evenMask 217) (s41597,get4 s41597 0) p41597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [12] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [12] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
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
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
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
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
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
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h24 h36 h64 h72 h76 h80 h83 h88 h98 h103 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s41597 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 (R u120 Z3292 120) 128),Z6096,(R u1 Z3 1)⟩,⟨(R u83 Z972 83),(R (R Z4119 u12 12) u76 76),Z7715,(R u83 Z972 83)⟩,⟨Z1864,(R (R (R Z4929 u12 12) u76 76) u103 103),Z1864,Z1864⟩,⟨(R u49 Z2527 49),(R Z5402 u20 20),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3525,Z6388,(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u24 Z1203 24),Z4424,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u45 Z2084 45),(R (R Z4999 u12 12) u76 76),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2752,Z5567,Z2752,Z2752⟩⟩,⟨⟨Z366,Z3735,Z6654,Z366⟩,⟨(R u83 Z1404 83),(R (R (R Z4738 u12 12) u72 72) u76 76),(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2241,Z5114,Z2241,Z2241⟩,⟨Z2947,(R Z5729 u103 103),Z2947,Z2947⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3886,Z7087,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1554 29),(R Z4829 u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2381,Z5304,Z2381,Z2381⟩,⟨Z3052,Z5890,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3317,Z6152,(R u65 Z23 65)⟩,⟨Z1029,(R Z4224 u103 103),Z7797,Z1029⟩,⟨Z1934,(R (R (R Z4946 u12 12) u20 20) u76 76),Z1934,Z1934⟩,⟨(R u49 Z2578 49),(R Z5444 u36 36),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3589,(R Z6533 u98 98),(R u65 Z232 65)⟩,⟨(R u93 Z1299 93),(R Z4555 u36 36),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2151,(R (R (R Z5016 u12 12) u36 36) u76 76),Z2151,Z2151⟩,⟨(R u120 Z2776 120),Z5601,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z459,Z3771,Z6694,Z459⟩,⟨Z1452,(R (R Z4760 u72 72) u103 103),Z1452,Z1452⟩,⟨Z2282,Z5177,Z2282,Z2282⟩,⟨Z2984,(R (R Z5766 u36 36) u103 103),Z2984,Z2984⟩⟩,⟨⟨Z722,(R Z4024 u72 72),Z7152,Z722⟩,⟨(R u93 Z1593 93),(R (R Z4851 u72 72) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2424 109),(R Z5328 u20 20),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3081,Z5976,Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3353,Z6220,(R u1 Z43 1)⟩,⟨(R u24 Z1098 24),(R (R Z4284 u20 20) u103 103),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1974,(R (R Z4964 u12 12) u76 76),Z1974,Z1974⟩,⟨(R (R (R Z2651 u20 20) u36 36) u56 56),Z5492,(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R (R Z2651 u20 20) u36 36) u56 56)⟩⟩,⟨⟨Z290,Z3641,(R Z6560 u98 98),Z290⟩,⟨Z1344,Z4612,Z1344,Z1344⟩,⟨(R Z2188 u98 98),(R (R (R Z5035 u12 12) u76 76) u103 103),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R Z2812 u56 56),Z5652,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R Z509 u76 76),Z3824,Z6857,(R Z509 u76 76)⟩,⟨(R u93 Z1485 93),(R (R Z4784 u20 20) u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),Z5228,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3000,Z5800,Z3000,Z3000⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4065 u12 12) u76 76),Z7318,(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4882 u72 72) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2479 80),(R Z5357 u20 20),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3102,Z6018,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3451,Z6284,(R u1 Z103 1)⟩,⟨(R Z1143 u88 88),Z4343,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1999,(R (R (R Z4981 u12 12) u36 36) u76 76),Z1999,Z1999⟩,⟨(R u120 Z2672 120),Z5521,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z323,Z3697,Z6604,Z323⟩,⟨Z1363,Z4663,Z1363,Z1363⟩,⟨Z2218,Z5061,Z2218,Z2218⟩,⟨(R u120 Z2878 120),(R Z5686 u103 103),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z554,Z3863,Z6987,Z554⟩,⟨(R u29 Z1503 29),(R Z4804 u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2333 45),(R Z5276 u36 36),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3033,(R Z5835 u103 103),Z3033,Z3033⟩⟩,⟨⟨Z924,(R (R (R Z4089 u12 12) u76 76) u103 103),Z7542,Z924⟩,⟨Z1799,(R (R Z4912 u12 12) u76 76),Z1799,Z1799⟩,⟨(R u113 Z2506 113),(R (R Z5380 u20 20) u36 36),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u128 Z3195 128),Z6066,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u128 Z3297 128),Z6128,(R u1 Z8 1)⟩,⟨(R u83 Z982 83),(R Z4152 u36 36),Z7725,(R u83 Z982 83)⟩,⟨(R Z1868 u98 98),(R (R Z4934 u12 12) u76 76),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u49 Z2531 49),(R Z5409 u20 20),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3546,(R Z6496 u98 98),(R (R Z188 u72 72) u76 76)⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),Z4452,(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨(R u109 Z2116 109),(R (R Z5003 u12 12) u76 76),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2757 u56 56),Z5574,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z406,Z3741,Z6664,Z406⟩,⟨Z1414,(R (R (R Z4742 u12 12) u72 72) u76 76),Z1414,Z1414⟩,⟨Z2248,Z5145,Z2248,Z2248⟩,⟨Z2958,Z5736,Z2958,Z2958⟩⟩,⟨⟨Z671,(R (R (R Z3976 u12 12) u72 72) u76 76),Z7122,Z671⟩,⟨(R u29 Z1564 29),(R Z4836 u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2385 45),Z5312,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3060,Z5926,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3323,Z6172,(R u65 Z28 65)⟩,⟨(R Z1041 u88 88),Z4244,Z7805,(R Z1041 u88 88)⟩,⟨Z1941,(R (R (R Z4951 u12 12) u20 20) u76 76),Z1941,Z1941⟩,⟨(R u113 Z2602 113),Z5453,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z247,Z3613,(R Z6540 u98 98),Z247⟩,⟨Z1316,(R Z4564 u36 36),Z1316,Z1316⟩,⟨Z2157,(R (R (R Z5021 u12 12) u76 76) u103 103),Z2157,Z2157⟩,⟨Z2780,(R Z5610 u36 36),Z2780,Z2780⟩⟩,⟨⟨(R Z483 u12 12),Z3794,Z6720,(R Z483 u12 12)⟩,⟨(R Z1462 u76 76),(R Z4767 u72 72),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R Z2292 u76 76),Z5190,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2988,(R Z5773 u36 36),Z2988,Z2988⟩⟩,⟨⟨(R Z748 u16 16),(R Z4043 u72 72),Z7160,(R Z748 u16 16)⟩,⟨(R u24 Z1611 24),(R Z4858 u72 72),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨Z2446,(R Z5334 u20 20),Z2446,Z2446⟩,⟨(R u128 Z3085 128),(R Z5992 u98 98),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3373,Z6252,(R u65 Z63 65)⟩,⟨(R u24 Z1108 24),(R Z4296 u20 20),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1982,(R (R Z4968 u12 12) u76 76),Z1982,Z1982⟩,⟨(R u120 Z2659 120),Z5498,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R Z294 u72 72),Z3647,Z6572,(R Z294 u72 72)⟩,⟨Z1349,(R Z4623 u103 103),Z1349,Z1349⟩,⟨Z2194,(R (R Z5040 u12 12) u76 76),Z2194,Z2194⟩,⟨(R u120 Z2820 120),Z5660,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z525,Z3837,Z6894,Z525⟩,⟨(R u93 Z1489 93),(R (R Z4788 u20 20) u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),Z5240,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3011,Z5806,Z3011,Z3011⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4072 u12 12) u76 76),Z7370,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1730,(R Z4897 u72 72),Z1730,Z1730⟩,⟨(R u49 Z2491 49),(R (R Z5363 u20 20) u36 36),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6030,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3458,Z6366,(R u65 Z118 65)⟩,⟨(R Z1147 u88 88),Z4364,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2032,(R (R Z4985 u12 12) u76 76),Z2032,Z2032⟩,⟨(R u49 Z2682 49),Z5527,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z343,Z3710,Z6612,Z343⟩,⟨Z1376,Z4672,Z1376,Z1376⟩,⟨Z2223,(R Z5079 u20 20),Z2223,Z2223⟩,⟨Z2893,Z5699,Z2893,Z2893⟩⟩,⟨⟨Z558,Z3874,Z7009,Z558⟩,⟨(R u29 Z1508 29),(R Z4811 u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2337 45),Z5283,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3038,Z5845,Z3038,Z3038⟩⟩,⟨⟨Z928,(R (R Z4096 u12 12) u76 76),Z7557,Z928⟩,⟨(R Z1814 u103 103),(R (R Z4916 u12 12) u76 76),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2511 113),(R Z5385 u20 20),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3211,Z6074,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u128 (R u120 Z3301 120) 128),Z6134,(R u1 Z13 1)⟩,⟨(R u83 (R Z986 u81 81) 83),Z4180,(R Z7741 u98 98),(R u83 (R Z986 u81 81) 83)⟩,⟨(R u45 Z1873 45),(R (R (R Z4938 u12 12) u20 20) u76 76),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2552 113),(R Z5416 u20 20),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3559,Z6510,(R (R Z192 u72 72) u76 76)⟩,⟨Z1254,Z4496,Z1254,Z1254⟩,⟨Z2133,(R (R Z5007 u12 12) u76 76),Z2133,Z2133⟩,⟨Z2768,Z5586,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z420 1),Z3760,Z6678,(R u1 Z420 1)⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R (R Z4746 u12 12) u72 72) u76 76),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z5154 u36 36),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z2965,Z5751,Z2965,Z2965⟩⟩,⟨⟨(R Z695 u16 16),(R Z3996 u72 72),(R Z7133 u98 98),(R Z695 u16 16)⟩,⟨(R u29 Z1568 29),(R (R Z4841 u72 72) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2395 45),(R Z5318 u20 20),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3067,Z5946,Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z35,Z3331,(R Z6196 u98 98),Z35⟩,⟨(R u93 Z1070 93),(R Z4253 u20 20),Z7821,(R u93 Z1070 93)⟩,⟨Z1948,(R (R Z4955 u12 12) u76 76),Z1948,Z1948⟩,⟨(R u113 Z2612 113),(R Z5466 u36 36),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z262,Z3618,(R Z6544 u98 98),Z262⟩,⟨Z1327,(R Z4588 u36 36),Z1327,Z1327⟩,⟨Z2175,(R (R Z5026 u12 12) u76 76),Z2175,Z2175⟩,⟨Z2802,Z5623,Z2802,Z2802⟩⟩,⟨⟨Z495,Z3800,Z6740,Z495⟩,⟨(R u29 Z1468 29),(R Z4773 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2298 45),(R (R Z5198 u20 20) u36 36),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2992,(R Z5786 u36 36),Z2992,Z2992⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4052 u12 12) u76 76),Z7245,(R u80 Z758 80)⟩,⟨(R u80 Z1644 80),(R (R Z4867 u36 36) u72 72),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5342 u20 20) u36 36),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u128 Z3090 128),Z6000,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3395,Z6262,(R u65 Z69 65)⟩,⟨Z1120,(R Z4308 u20 20),Z1120,Z1120⟩,⟨Z1987,(R (R Z4972 u12 12) u76 76),Z1987,Z1987⟩,⟨Z2663,Z5506,Z2663,Z2663⟩⟩,⟨⟨(R Z299 u72 72),Z3675,Z6582,(R Z299 u72 72)⟩,⟨Z1353,(R Z4632 u103 103),Z1353,Z1353⟩,⟨Z2203,(R (R Z5045 u12 12) u76 76),Z2203,Z2203⟩,⟨(R Z2839 u103 103),(R Z5671 u36 36),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z533 u12 12),Z3850,Z6948,(R Z533 u12 12)⟩,⟨(R u93 Z1493 93),(R (R Z4792 u20 20) u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),Z5249,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3018,(R Z5821 u103 103),Z3018,Z3018⟩⟩,⟨⟨Z883,(R (R Z4079 u12 12) u76 76),(R Z7523 u98 98),Z883⟩,⟨(R Z1736 u36 36),(R (R Z4904 u12 12) u76 76),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2495 49),(R Z5370 u20 20),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3158,Z6038,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z3465,Z6371,(R u83 (R u65 Z128 65) 83)⟩,⟨(R Z1174 u19 19),(R Z4384 u36 36),(R Z1174 u19 19),(R Z1174 u19 19)⟩,⟨(R (R Z2053 u36 36) u56 56),(R (R Z4990 u12 12) u76 76),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u113 Z2719 113),Z5533,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3719,Z6624,(R (R Z350 u72 72) u103 103)⟩,⟨(R u83 Z1391 83),Z4724,(R u83 Z1391 83),(R u83 Z1391 83)⟩,⟨Z2230,Z5097,Z2230,Z2230⟩,⟨(R u113 Z2921 113),Z5707,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z562 u76 76),Z3878,Z7024,(R Z562 u76 76)⟩,⟨(R u93 Z1528 93),(R Z4815 u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),(R Z5289 u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3044,Z5854,Z3044,Z3044⟩⟩,⟨⟨(R Z932 u81 81),(R (R Z4103 u12 12) u76 76),Z7698,(R Z932 u81 81)⟩,⟨Z1850,(R (R (R Z4921 u12 12) u20 20) u76 76),Z1850,Z1850⟩,⟨(R u113 Z2516 113),(R (R Z5391 u20 20) u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3233 u64 64),Z6082,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 (R u120 Z3307 120) 128),Z6144,(R u1 Z18 1)⟩,⟨(R u83 Z1019 83),Z4200,(R Z7761 u98 98),(R u83 Z1019 83)⟩,⟨(R Z1920 u103 103),(R (R (R (R Z4942 u12 12) u20 20) u36 36) u76 76),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2574 u98 98),Z5430,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨(R u1 Z206 1),Z3581,Z6518,(R u1 Z206 1)⟩,⟨(R u93 Z1286 93),(R Z4523 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2145,(R (R (R Z5012 u12 12) u36 36) u76 76),Z2145,Z2145⟩,⟨(R u120 Z2772 120),Z5595,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3764,Z6683,(R u65 Z441 65)⟩,⟨Z1443,(R Z4753 u72 72),Z1443,Z1443⟩,⟨Z2273,Z5164,Z2273,Z2273⟩,⟨Z2976,(R Z5758 u36 36),Z2976,Z2976⟩⟩,⟨⟨(R u80 Z711 80),(R Z4015 u72 72),Z7145,(R u80 Z711 80)⟩,⟨(R u93 Z1582 93),(R Z4847 u72 72),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2409 109),(R Z5324 u20 20),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3075 u64 64),Z5962,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3339,Z6210,(R u1 Z39 1)⟩,⟨(R u93 Z1083 93),(R (R Z4276 u20 20) u36 36),Z7835,(R u93 Z1083 93)⟩,⟨Z1970,(R (R Z4959 u12 12) u76 76),Z1970,Z1970⟩,⟨(R u113 (R u83 Z2616 83) 113),(R Z5473 u103 103),(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩⟩,⟨⟨Z270,Z3633,(R Z6552 u98 98),Z270⟩,⟨Z1337,Z4596,Z1337,Z1337⟩,⟨(R Z2184 u98 98),(R (R (R Z5030 u12 12) u76 76) u103 103),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R Z2808 u56 56),Z5638,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z505,Z3818,Z6832,Z505⟩,⟨(R u29 Z1475 29),(R Z4779 u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2312 45),(R Z5214 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2996,(R Z5793 u103 103),Z2996,Z2996⟩⟩,⟨⟨(R u80 Z807 80),(R (R (R Z4059 u12 12) u20 20) u76 76),Z7290,(R u80 Z807 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4874 u72 72),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z5347 u20 20),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3094,Z6010,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3422,Z6272,(R u1 Z90 1)⟩,⟨Z1138,(R Z4331 u36 36),Z1138,Z1138⟩,⟨Z1994,(R (R Z4977 u12 12) u76 76),Z1994,Z1994⟩,⟨(R u120 Z2667 120),Z5510,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z309,Z3684,Z6596,Z309⟩,⟨Z1357,(R Z4644 u103 103),Z1357,Z1357⟩,⟨Z2210,(R (R Z5050 u12 12) u76 76),Z2210,Z2210⟩,⟨(R u128 (R u120 Z2871 120) 128),Z5677,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨(R Z537 u12 12),Z3857,Z6957,(R Z537 u12 12)⟩,⟨(R u93 Z1498 93),(R (R Z4797 u20 20) u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2329,Z5255,Z2329,Z2329⟩,⟨Z3025,(R Z5827 u103 103),Z3025,Z3025⟩⟩,⟨⟨Z920,(R (R (R Z4084 u12 12) u36 36) u76 76),Z7537,Z920⟩,⟨(R Z1786 u36 36),(R (R Z4908 u12 12) u76 76),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2500 49),(R (R Z5375 u20 20) u36 36),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3180 u64 64),Z6058,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3491,Z6380,(R (R Z162 u12 12) u20 20)⟩,⟨(R u83 Z1191 83),Z4404,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u120 Z2070 120),(R (R (R Z4994 u12 12) u76 76) u103 103),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2734,Z5541,Z2734,Z2734⟩⟩,⟨⟨(R u24 Z356 24),Z3729,Z6636,(R u24 Z356 24)⟩,⟨(R u83 Z1400 83),(R (R (R Z4734 u12 12) u72 72) u76 76),(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨Z2237,Z5102,Z2237,Z2237⟩,⟨(R u113 Z2934 113),(R Z5717 u103 103),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3882,Z7045,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1534 93),(R Z4824 u72 72),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2362 109),Z5296,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3048,Z5867,Z3048,Z3048⟩⟩,⟨⟨(R u83 Z968 83),(R (R Z4112 u12 12) u76 76),Z7709,(R u83 Z968 83)⟩,⟨Z1854,(R (R Z4925 u12 12) u76 76),Z1854,Z1854⟩,⟨(R u49 Z2523 49),(R Z5397 u20 20),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u128 Z3245 128),Z6090,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z3293 128),Z6106,(R u1 Z5 1)⟩,⟨(R u83 Z979 83),(R (R Z4120 u12 12) u76 76),Z7716,(R u83 Z979 83)⟩,⟨(R Z1865 u98 98),(R (R Z4930 u12 12) u76 76),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u49 Z2528 49),(R Z5403 u20 20),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z3528,Z6392,(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨(R u24 Z1204 24),Z4427,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2107,(R (R Z5000 u12 12) u76 76),Z2107,Z2107⟩,⟨Z2754,Z5569,Z2754,Z2754⟩⟩,⟨⟨(R u24 Z369 24),Z3737,Z6656,(R u24 Z369 24)⟩,⟨(R u83 Z1406 83),(R (R (R Z4739 u12 12) u72 72) u76 76),(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2242,(R Z5117 u36 36),Z2242,Z2242⟩,⟨Z2952,(R Z5730 u103 103),Z2952,Z2952⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z3910 u20 20),Z7093,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),(R (R Z4830 u72 72) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2382,Z5306,Z2382,Z2382⟩,⟨Z3054,Z5910,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3318,Z6154,(R u65 Z24 65)⟩,⟨Z1030,Z4228,Z7799,Z1030⟩,⟨Z1936,(R (R (R Z4947 u12 12) u20 20) u76 76),Z1936,Z1936⟩,⟨(R u49 Z2586 49),Z5448,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3591,(R Z6534 u98 98),(R u65 Z233 65)⟩,⟨(R Z1304 u81 81),(R Z4556 u36 36),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2152,(R (R (R Z5018 u12 12) u36 36) u76 76),Z2152,Z2152⟩,⟨Z2777,Z5605,Z2777,Z2777⟩⟩,⟨⟨Z466,Z3773,Z6696,Z466⟩,⟨Z1454,(R Z4761 u72 72),Z1454,Z1454⟩,⟨Z2285,Z5184,Z2285,Z2285⟩,⟨Z2985,(R (R Z5767 u36 36) u103 103),Z2985,Z2985⟩⟩,⟨⟨Z724,(R Z4028 u72 72),Z7155,Z724⟩,⟨(R u93 Z1594 93),(R Z4852 u72 72),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2433 u103 103),(R Z5329 u20 20),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3082,Z5986,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3355,Z6224,(R u1 Z44 1)⟩,⟨(R u24 Z1099 24),(R Z4288 u20 20),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R Z1975 u98 98),(R (R Z4965 u12 12) u76 76),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R (R Z2652 u20 20) u36 36),Z5493,(R (R Z2652 u20 20) u36 36),(R (R Z2652 u20 20) u36 36)⟩⟩,⟨⟨Z291,Z3642,(R Z6562 u98 98),Z291⟩,⟨Z1345,Z4616,Z1345,Z1345⟩,⟨Z2189,(R (R Z5036 u12 12) u76 76),Z2189,Z2189⟩,⟨(R u120 Z2815 120),Z5654,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z510,Z3825,Z6876,Z510⟩,⟨(R u93 Z1486 93),(R (R Z4785 u20 20) u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),Z5232,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3005,Z5802,Z3005,Z3005⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4067 u12 12) u76 76),Z7350,(R u80 (R Z826 u76 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4886 u72 72),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z5358 u20 20),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3105,Z6020,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3452,Z6360,(R u65 Z115 65)⟩,⟨(R Z1144 u88 88),Z4348,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2001,(R (R Z4982 u12 12) u76 76),Z2001,Z2001⟩,⟨(R u120 Z2673 120),Z5523,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z324,Z3704,Z6606,Z324⟩,⟨Z1364,Z4667,Z1364,Z1364⟩,⟨Z2219,Z5070,Z2219,Z2219⟩,⟨(R u128 (R u120 Z2880 120) 128),Z5690,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨Z555,Z3866,Z6989,Z555⟩,⟨(R u29 Z1504 29),(R (R Z4805 u72 72) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2334 45),(R Z5277 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3034,(R Z5837 u103 103),Z3034,Z3034⟩⟩,⟨⟨Z925,(R (R (R Z4091 u12 12) u76 76) u103 103),Z7543,Z925⟩,⟨Z1800,(R (R (R Z4913 u12 12) u76 76) u103 103),Z1800,Z1800⟩,⟨(R u113 Z2507 113),(R (R Z5381 u20 20) u36 36),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u128 Z3196 128),Z6068,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u128 (R u120 Z3298 120) 128),(R Z6130 u98 98),(R u1 Z9 1)⟩,⟨(R u83 (R Z983 u81 81) 83),Z4156,Z7727,(R u83 (R Z983 u81 81) 83)⟩,⟨Z1869,(R (R Z4935 u12 12) u76 76),Z1869,Z1869⟩,⟨(R u49 Z2532 49),(R Z5410 u20 20),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3547,Z6500,(R (R Z189 u72 72) u76 76)⟩,⟨(R (R u24 (R Z1224 u20 20) 24) u56 56),Z4479,(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R u24 (R Z1224 u20 20) 24) u56 56)⟩,⟨(R u109 Z2121 109),(R (R (R Z5004 u12 12) u76 76) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2762 120),Z5576,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u1 Z408 1),Z3756,Z6668,(R u1 Z408 1)⟩,⟨Z1417,(R (R (R (R Z4743 u12 12) u72 72) u76 76) u103 103),Z1417,Z1417⟩,⟨Z2254,Z5146,Z2254,Z2254⟩,⟨Z2959,Z5740,Z2959,Z2959⟩⟩,⟨⟨(R Z692 u16 16),(R Z3984 u72 72),Z7125,(R Z692 u16 16)⟩,⟨(R u29 Z1565 29),(R Z4838 u72 72),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2386 45),(R Z5313 u20 20),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3061,Z5930,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3324,Z6180,(R u65 Z30 65)⟩,⟨Z1042,Z4247,Z7806,Z1042⟩,⟨Z1943,(R (R Z4952 u12 12) u76 76),Z1943,Z1943⟩,⟨(R u113 Z2603 113),(R Z5456 u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z255,Z3614,(R Z6541 u98 98),Z255⟩,⟨Z1321,(R Z4572 u36 36),Z1321,Z1321⟩,⟨Z2158,(R (R Z5022 u12 12) u76 76),Z2158,Z2158⟩,⟨Z2785,(R Z5615 u36 36),Z2785,Z2785⟩⟩,⟨⟨(R Z485 u12 12),Z3795,Z6723,(R Z485 u12 12)⟩,⟨(R Z1463 u76 76),(R Z4770 u72 72),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R Z2293 u76 76),Z5191,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2989,(R Z5774 u36 36),Z2989,Z2989⟩⟩,⟨⟨(R u80 Z755 80),(R Z4044 u72 72),Z7161,(R u80 Z755 80)⟩,⟨(R u24 Z1617 24),(R (R Z4862 u36 36) u72 72),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2456 u64 64),(R Z5335 u20 20),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3086,Z5994,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3375,(R Z6254 u98 98),(R u65 Z64 65)⟩,⟨(R u24 Z1109 24),(R Z4301 u20 20),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1983,(R (R (R Z4969 u12 12) u36 36) u76 76),Z1983,Z1983⟩,⟨(R u120 Z2660 120),Z5500,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z295 u72 72),Z3649,Z6576,(R Z295 u72 72)⟩,⟨Z1350,(R Z4624 u103 103),Z1350,Z1350⟩,⟨Z2197,(R (R Z5041 u12 12) u76 76),Z2197,Z2197⟩,⟨(R u120 Z2822 120),Z5661,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z530,Z3842,Z6897,Z530⟩,⟨(R u93 Z1490 93),(R (R (R Z4789 u20 20) u36 36) u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),Z5244,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3012,Z5808,Z3012,Z3012⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4075 u12 12) u76 76),Z7375,(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1733 u36 36),(R Z4901 u72 72),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2492 49),(R Z5366 u20 20),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6032,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3460,Z6368,(R u65 Z125 65)⟩,⟨Z1148,Z4368,Z1148,Z1148⟩,⟨Z2034,(R (R Z4986 u12 12) u76 76),Z2034,Z2034⟩,⟨(R u113 Z2708 113),Z5529,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3715,Z6614,(R Z347 u72 72)⟩,⟨(R Z1382 u19 19),Z4688,(R Z1382 u19 19),(R Z1382 u19 19)⟩,⟨Z2224,(R Z5083 u20 20),Z2224,Z2224⟩,⟨(R u49 Z2895 49),Z5700,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z559 u76 76),Z3875,Z7011,(R Z559 u76 76)⟩,⟨(R u29 Z1509 29),(R Z4812 u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2338 45),Z5284,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3041,Z5850,Z3041,Z3041⟩⟩,⟨⟨Z929,(R (R Z4099 u12 12) u76 76),Z7559,Z929⟩,⟨Z1815,(R (R Z4918 u12 12) u76 76),Z1815,Z1815⟩,⟨(R u113 Z2512 113),(R Z5387 u20 20),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3228,Z6076,Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u128 (R u120 Z3304 120) 128),Z6136,(R u1 Z14 1)⟩,⟨(R u83 (R Z988 u81 81) 83),Z4184,(R Z7745 u98 98),(R u83 (R Z988 u81 81) 83)⟩,⟨(R u109 Z1905 109),(R (R (R Z4939 u12 12) u20 20) u76 76),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2553 113),Z5422,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3564,Z6512,(R (R Z193 u72 72) u76 76)⟩,⟨(R u29 Z1255 29),Z4508,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2136,(R (R Z5009 u12 12) u76 76),Z2136,Z2136⟩,⟨Z2769,Z5589,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z421 1),Z3761,Z6680,(R u1 Z421 1)⟩,⟨(R (R Z1438 u12 12) u20 20),(R (R (R Z4748 u12 12) u72 72) u76 76),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨Z2269,(R Z5155 u36 36),Z2269,Z2269⟩,⟨Z2967,Z5752,Z2967,Z2967⟩⟩,⟨⟨(R u80 Z708 80),(R Z4000 u72 72),(R Z7134 u98 98),(R u80 Z708 80)⟩,⟨(R u29 Z1569 29),(R Z4842 u72 72),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2396 45),(R (R Z5319 u20 20) u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3068,Z5954,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3333,Z6200,(R u1 Z36 1)⟩,⟨(R u93 Z1076 93),(R Z4256 u20 20),Z7824,(R u93 Z1076 93)⟩,⟨Z1954,(R (R (R Z4956 u12 12) u36 36) u76 76),Z1954,Z1954⟩,⟨(R u113 Z2613 113),(R Z5470 u36 36),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z263,Z3619,(R Z6546 u98 98),Z263⟩,⟨Z1329,(R Z4591 u103 103),Z1329,Z1329⟩,⟨Z2178,(R (R Z5027 u12 12) u76 76),Z2178,Z2178⟩,⟨Z2804,(R Z5629 u103 103),Z2804,Z2804⟩⟩,⟨⟨Z502,Z3811,Z6741,Z502⟩,⟨(R u29 Z1469 29),(R Z4775 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2299 45),(R Z5199 u20 20),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2993,(R Z5788 u36 36),Z2993,Z2993⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4055 u12 12) u76 76),Z7275,(R u80 Z759 80)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z4868 u72 72) u103 103),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5343 u20 20),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u128 Z3091 128),Z6004,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3413,Z6264,(R Z87 u98 98)⟩,⟨Z1127,(R Z4309 u20 20),Z1127,Z1127⟩,⟨Z1989,(R (R Z4973 u12 12) u76 76),Z1989,Z1989⟩,⟨Z2664,Z5507,Z2664,Z2664⟩⟩,⟨⟨Z300,Z3677,Z6584,Z300⟩,⟨Z1354,(R Z4639 u103 103),Z1354,Z1354⟩,⟨Z2205,(R (R Z5046 u12 12) u76 76),Z2205,Z2205⟩,⟨(R u120 Z2867 120),(R Z5672 u103 103),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z534 u12 12),Z3854,Z6950,(R Z534 u12 12)⟩,⟨(R u93 Z1495 93),(R (R Z4793 u20 20) u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2325 109),(R Z5250 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3021,(R Z5822 u103 103),Z3021,Z3021⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4080 u12 12) u76 76),Z7531,(R Z906 u20 20)⟩,⟨Z1765,(R (R (R Z4905 u12 12) u20 20) u76 76),Z1765,Z1765⟩,⟨(R u49 Z2497 49),(R Z5372 u20 20),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3175,Z6040,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3467,Z6372,(R u65 Z129 65)⟩,⟨(R u83 Z1186 83),Z4388,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨(R (R Z2056 u36 36) u56 56),(R (R Z4991 u12 12) u76 76),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R u113 Z2720 113),Z5535,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3722,Z6630,(R (R Z351 u72 72) u103 103)⟩,⟨(R u83 Z1394 83),Z4731,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2232,Z5099,Z2232,Z2232⟩,⟨(R u113 Z2927 113),(R (R Z5709 u36 36) u103 103),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z563 u76 76),Z3879,Z7025,(R Z563 u76 76)⟩,⟨(R u93 Z1531 93),(R (R Z4816 u36 36) u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2359 109),(R Z5290 u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3045,Z5855,Z3045,Z3045⟩⟩,⟨⟨(R Z933 u81 81),(R (R Z4104 u12 12) u76 76),Z7702,(R Z933 u81 81)⟩,⟨Z1851,(R (R Z4922 u12 12) u76 76),Z1851,Z1851⟩,⟨(R u113 Z2518 113),(R (R Z5392 u20 20) u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3234 u64 64),Z6084,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u128 (R u120 Z3308 120) 128),Z6146,(R u65 Z19 65)⟩,⟨(R u83 Z1023 83),Z4204,Z7769,(R u83 Z1023 83)⟩,⟨Z1924,(R (R (R Z4943 u12 12) u20 20) u76 76),Z1924,Z1924⟩,⟨Z2575,Z5434,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z221 65),Z3582,Z6520,(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),Z4527,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2146,(R (R (R (R Z5013 u12 12) u36 36) u76 76) u103 103),Z2146,Z2146⟩,⟨(R u120 Z2773 120),Z5596,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z446 65),Z3765,Z6684,(R u65 Z446 65)⟩,⟨Z1444,(R Z4754 u72 72),Z1444,Z1444⟩,⟨Z2276,(R Z5170 u103 103),Z2276,Z2276⟩,⟨Z2978,(R Z5759 u36 36),Z2978,Z2978⟩⟩,⟨⟨(R u80 Z712 80),(R Z4016 u72 72),Z7146,(R u80 Z712 80)⟩,⟨(R u93 Z1590 93),(R Z4848 u72 72),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2412 109),(R Z5325 u20 20),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R Z3078 u64 64),Z5964,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3341,Z6212,(R u1 Z40 1)⟩,⟨(R Z1091 u81 81),(R Z4277 u20 20),Z7840,(R Z1091 u81 81)⟩,⟨(R Z1971 u98 98),(R (R Z4960 u12 12) u76 76),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 (R u83 Z2617 83) 113),Z5480,(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩⟩,⟨⟨Z281,Z3635,(R Z6554 u98 98),Z281⟩,⟨Z1341,Z4603,Z1341,Z1341⟩,⟨Z2185,(R (R (R Z5031 u12 12) u76 76) u103 103),Z2185,Z2185⟩,⟨(R Z2809 u56 56),Z5644,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z506 u76 76),Z3820,Z6836,(R Z506 u76 76)⟩,⟨(R u29 Z1476 29),(R Z4781 u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2313 109),Z5216,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2997,(R Z5794 u103 103),Z2997,Z2997⟩⟩,⟨⟨(R u80 Z813 80),(R (R (R Z4060 u12 12) u20 20) u76 76),Z7311,(R u80 Z813 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4877 u72 72) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2474 80),(R Z5351 u20 20),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u128 Z3095 128),Z6012,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3427,Z6274,(R u1 Z92 1)⟩,⟨Z1139,(R Z4332 u36 36),Z1139,Z1139⟩,⟨Z1995,(R (R Z4978 u12 12) u76 76),Z1995,Z1995⟩,⟨Z2668,Z5515,Z2668,Z2668⟩⟩,⟨⟨Z310,Z3689,Z6601,Z310⟩,⟨Z1358,(R Z4648 u103 103),Z1358,Z1358⟩,⟨Z2211,(R (R Z5054 u12 12) u76 76),Z2211,Z2211⟩,⟨(R u120 Z2872 120),(R Z5682 u103 103),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z538,Z3859,Z6984,Z538⟩,⟨(R u93 Z1499 93),(R (R Z4798 u20 20) u72 72),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2330 45),Z5256,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3028,(R Z5829 u103 103),Z3028,Z3028⟩⟩,⟨⟨Z921,(R (R Z4085 u12 12) u76 76),Z7539,Z921⟩,⟨(R Z1787 u36 36),(R (R Z4909 u12 12) u76 76),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2502 49),(R (R Z5376 u20 20) u36 36),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3181 u64 64),Z6060,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3495,Z6382,(R (R Z163 u12 12) u36 36)⟩,⟨(R u83 Z1192 83),Z4412,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R u120 Z2073 120),(R (R Z4995 u12 12) u76 76),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2742,Z5552,Z2742,Z2742⟩⟩,⟨⟨(R u24 Z359 24),Z3730,Z6640,(R u24 Z359 24)⟩,⟨(R u83 Z1401 83),(R (R (R (R Z4735 u12 12) u20 20) u72 72) u76 76),(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨Z2238,Z5110,Z2238,Z2238⟩,⟨(R u113 Z2939 113),Z5718,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3883,Z7059,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1535 93),(R Z4825 u72 72),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2363 109),Z5298,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3049,Z5868,Z3049,Z3049⟩⟩,⟨⟨(R u83 Z969 83),(R (R Z4115 u12 12) u76 76),Z7710,(R u83 Z969 83)⟩,⟨Z1861,(R (R Z4926 u12 12) u76 76),Z1861,Z1861⟩,⟨(R u49 Z2524 49),(R Z5398 u20 20),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u128 Z3246 128),Z6092,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u128 Z3294 128),Z6114,(R u1 Z6 1)⟩,⟨(R u83 Z980 83),Z4132,Z7720,(R u83 Z980 83)⟩,⟨(R Z1866 u98 98),(R (R Z4931 u12 12) u76 76),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u49 Z2529 49),(R Z5405 u20 20),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z177,Z3531,Z6396,Z177⟩,⟨(R u24 Z1209 24),Z4435,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u109 Z2110 109),(R (R Z5001 u12 12) u76 76),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2755 u56 56),Z5570,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u24 Z372 24),Z3738,Z6658,(R u24 Z372 24)⟩,⟨Z1409,(R (R (R Z4740 u12 12) u72 72) u76 76),Z1409,Z1409⟩,⟨Z2243,Z5133,Z2243,Z2243⟩,⟨Z2953,(R Z5731 u103 103),Z2953,Z2953⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3946,Z7120,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1556 29),(R Z4831 u72 72),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2383 45),Z5310,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3055,(R Z5914 u98 98),Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3319,Z6156,(R u65 Z25 65)⟩,⟨Z1031,Z4236,Z7800,Z1031⟩,⟨Z1937,(R (R (R Z4949 u12 12) u20 20) u76 76),Z1937,Z1937⟩,⟨(R u49 Z2587 49),Z5449,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3595,(R Z6536 u98 98),(R u65 Z239 65)⟩,⟨Z1307,(R (R Z4559 u36 36) u103 103),Z1307,Z1307⟩,⟨Z2154,(R (R (R Z5019 u12 12) u36 36) u76 76),Z2154,Z2154⟩,⟨Z2778,Z5606,Z2778,Z2778⟩⟩,⟨⟨Z478,Z3774,Z6704,Z478⟩,⟨Z1457,(R Z4765 u72 72),Z1457,Z1457⟩,⟨(R Z2290 u76 76),Z5185,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2986,(R Z5771 u36 36),Z2986,Z2986⟩⟩,⟨⟨(R Z746 u16 16),(R Z4032 u72 72),Z7156,(R Z746 u16 16)⟩,⟨(R u93 Z1595 93),(R Z4856 u72 72),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2435,(R (R Z5330 u20 20) u36 36),Z2435,Z2435⟩,⟨(R u128 Z3083 128),Z5988,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3357,Z6228,(R u1 Z45 1)⟩,⟨(R u24 Z1106 24),(R Z4292 u20 20),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R Z1976 u98 98),(R (R Z4966 u12 12) u76 76),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R (R (R Z2653 u20 20) u36 36) u56 56),Z5496,(R (R (R Z2653 u20 20) u36 36) u56 56),(R (R (R Z2653 u20 20) u36 36) u56 56)⟩⟩,⟨⟨Z292,Z3644,(R Z6564 u98 98),Z292⟩,⟨Z1347,Z4619,Z1347,Z1347⟩,⟨Z2191,(R (R Z5037 u12 12) u76 76),Z2191,Z2191⟩,⟨(R u120 Z2817 120),(R Z5655 u103 103),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z511 u76 76),Z3830,Z6890,(R Z511 u76 76)⟩,⟨(R u93 Z1487 93),(R (R Z4786 u20 20) u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),Z5233,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3006,Z5804,Z3006,Z3006⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4068 u12 12) u76 76),(R Z7354 u98 98),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4887 u72 72),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z5360 u20 20),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6022,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3455,(R Z6362 u98 98),(R u65 Z116 65)⟩,⟨(R Z1145 u88 88),Z4352,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2002,(R (R (R Z4983 u12 12) u76 76) u103 103),Z2002,Z2002⟩,⟨Z2678,Z5525,Z2678,Z2678⟩⟩,⟨⟨Z325,Z3706,Z6608,Z325⟩,⟨Z1366,Z4668,Z1366,Z1366⟩,⟨Z2220,(R Z5073 u20 20),Z2220,Z2220⟩,⟨(R u128 (R u120 Z2883 120) 128),Z5691,(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨Z556,Z3868,Z6990,Z556⟩,⟨(R u29 Z1506 29),(R Z4808 u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2335 45),Z5278,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3035,Z5840,Z3035,Z3035⟩⟩,⟨⟨Z926,(R (R (R Z4092 u12 12) u76 76) u103 103),Z7544,Z926⟩,⟨Z1811,(R (R Z4914 u12 12) u76 76),Z1811,Z1811⟩,⟨(R u113 Z2508 113),(R Z5383 u20 20),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u128 Z3197 128),Z6070,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u128 (R u120 Z3299 120) 128),(R Z6132 u98 98),(R u1 Z11 1)⟩,⟨(R u83 (R Z984 u81 81) 83),(R Z4160 u103 103),Z7730,(R u83 (R Z984 u81 81) 83)⟩,⟨(R Z1870 u98 98),(R (R Z4936 u12 12) u76 76),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2549 113),(R Z5411 u20 20),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3550,Z6504,(R Z190 u72 72)⟩,⟨(R (R u24 (R Z1226 u20 20) 24) u56 56),(R Z4483 u103 103),(R (R u24 (R Z1226 u20 20) 24) u56 56),(R (R u24 (R Z1226 u20 20) 24) u56 56)⟩,⟨(R u109 Z2122 109),(R (R Z5005 u12 12) u76 76),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2763 120),Z5578,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u1 Z414 1),Z3758,Z6674,(R u1 Z414 1)⟩,⟨Z1420,(R (R (R Z4744 u12 12) u72 72) u76 76),Z1420,Z1420⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z5148 u36 36),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z2962,Z5742,Z2962,Z2962⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z3988 u20 20) u72 72),Z7126,(R Z693 u16 16)⟩,⟨(R u29 Z1566 29),(R (R Z4839 u36 36) u72 72),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2393 45),(R Z5316 u20 20),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3062,Z5931,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3327,Z6192,(R u65 Z32 65)⟩,⟨(R u29 Z1044 29),Z4248,Z7810,(R u29 Z1044 29)⟩,⟨Z1945,(R (R Z4953 u12 12) u76 76),Z1945,Z1945⟩,⟨(R u113 Z2604 113),(R Z5464 u36 36),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z256,Z3615,(R Z6542 u98 98),Z256⟩,⟨Z1322,(R Z4580 u36 36),Z1322,Z1322⟩,⟨Z2159,(R (R Z5023 u12 12) u76 76),Z2159,Z2159⟩,⟨Z2787,(R Z5617 u103 103),Z2787,Z2787⟩⟩,⟨⟨Z491,Z3797,Z6724,Z491⟩,⟨(R Z1464 u76 76),(R Z4771 u72 72),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R Z2294 u76 76),Z5192,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2990,(R Z5777 u36 36),Z2990,Z2990⟩⟩,⟨⟨(R u80 Z756 80),(R Z4048 u72 72),Z7165,(R u80 Z756 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z4865 u36 36) u72 72),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2457 u16 16),(R Z5337 u20 20),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3088,Z5996,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3382,(R Z6256 u98 98),(R u65 Z66 65)⟩,⟨(R u24 Z1111 24),(R Z4304 u20 20),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1984,(R (R Z4970 u12 12) u76 76),Z1984,Z1984⟩,⟨(R u120 Z2661 120),Z5501,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z296 u72 72),Z3651,Z6578,(R Z296 u72 72)⟩,⟨Z1351,(R Z4627 u103 103),Z1351,Z1351⟩,⟨Z2198,(R (R Z5042 u12 12) u76 76),Z2198,Z2198⟩,⟨Z2828,Z5662,Z2828,Z2828⟩⟩,⟨⟨Z531,Z3843,Z6898,Z531⟩,⟨(R u93 Z1491 93),(R (R Z4790 u20 20) u72 72),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),Z5246,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3016,Z5816,Z3016,Z3016⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4076 u12 12) u76 76),Z7390,(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1734 u36 36),(R Z4902 u72 72),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2493 49),(R Z5367 u20 20),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6034,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3462,Z6369,(R u83 (R u65 Z126 65) 83)⟩,⟨(R u24 Z1157 24),Z4369,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z2039,(R (R Z4988 u12 12) u76 76),Z2039,Z2039⟩,⟨(R u113 Z2713 113),Z5530,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3716,Z6616,(R (R Z348 u72 72) u103 103)⟩,⟨Z1383,Z4704,Z1383,Z1383⟩,⟨Z2225,Z5090,Z2225,Z2225⟩,⟨(R u49 Z2901 49),Z5701,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z560 u76 76),Z3876,Z7016,(R Z560 u76 76)⟩,⟨(R u29 Z1510 29),(R Z4813 u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2339 45),(R Z5285 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3042,Z5851,Z3042,Z3042⟩⟩,⟨⟨(R Z930 u81 81),(R (R Z4100 u12 12) u76 76),(R Z7694 u98 98),(R Z930 u81 81)⟩,⟨(R Z1817 u103 103),(R (R Z4919 u12 12) u76 76),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2513 113),(R Z5388 u20 20),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3229,Z6078,Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u128 (R u120 Z3305 120) 128),Z6138,(R u1 Z15 1)⟩,⟨(R u83 Z1017 83),Z4188,(R Z7746 u98 98),(R u83 Z1017 83)⟩,⟨(R u109 Z1906 109),(R (R (R Z4940 u12 12) u20 20) u76 76),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2555 113),Z5424,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z194,Z3572,Z6514,Z194⟩,⟨Z1278,(R Z4516 u36 36),Z1278,Z1278⟩,⟨Z2138,(R (R Z5010 u12 12) u76 76),Z2138,Z2138⟩,⟨Z2770,(R Z5590 u103 103),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z434 65),Z3762,Z6681,(R u65 Z434 65)⟩,⟨Z1440,(R (R (R Z4749 u12 12) u72 72) u76 76),Z1440,Z1440⟩,⟨Z2270,Z5158,Z2270,Z2270⟩,⟨Z2970,(R (R Z5753 u36 36) u103 103),Z2970,Z2970⟩⟩,⟨⟨(R u80 Z709 80),(R Z4004 u72 72),Z7138,(R u80 Z709 80)⟩,⟨(R u93 Z1580 93),(R Z4844 u72 72),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2397 45),(R Z5320 u20 20),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3072,Z5956,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3335,Z6204,(R u1 Z37 1)⟩,⟨(R u93 Z1077 93),(R Z4264 u20 20),Z7825,(R u93 Z1077 93)⟩,⟨Z1960,(R (R Z4957 u12 12) u76 76),Z1960,Z1960⟩,⟨(R u113 (R u83 Z2614 83) 113),(R Z5471 u36 36),(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩⟩,⟨⟨Z265,Z3620,(R Z6548 u98 98),Z265⟩,⟨Z1335,(R Z4592 u103 103),Z1335,Z1335⟩,⟨Z2181,(R (R Z5028 u12 12) u76 76),Z2181,Z2181⟩,⟨Z2805,(R Z5630 u103 103),Z2805,Z2805⟩⟩,⟨⟨Z503,Z3813,Z6798,Z503⟩,⟨(R u29 Z1471 29),(R (R Z4776 u72 72) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2302 45),(R Z5203 u20 20),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2994,(R Z5789 u103 103),Z2994,Z2994⟩⟩,⟨⟨Z776,(R (R Z4056 u12 12) u76 76),Z7280,Z776⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z4869 u72 72),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z5344 u20 20) u103 103),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3092,Z6006,Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z88,Z3417,Z6268,Z88⟩,⟨Z1128,(R Z4312 u20 20),Z1128,Z1128⟩,⟨Z1990,(R (R Z4974 u12 12) u76 76),Z1990,Z1990⟩,⟨(R u120 Z2665 120),Z5508,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z302,Z3680,Z6588,Z302⟩,⟨Z1355,(R Z4640 u103 103),Z1355,Z1355⟩,⟨Z2206,(R (R Z5048 u12 12) u76 76),Z2206,Z2206⟩,⟨(R u128 (R u120 Z2868 120) 128),Z5674,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨(R Z535 u12 12),Z3855,Z6951,(R Z535 u12 12)⟩,⟨(R u93 Z1496 93),(R (R Z4794 u20 20) u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2326 109),Z5251,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3022,(R Z5823 u103 103),Z3022,Z3022⟩⟩,⟨⟨(R Z907 u20 20),(R (R (R Z4081 u12 12) u36 36) u76 76),Z7532,(R Z907 u20 20)⟩,⟨Z1783,(R (R Z4906 u12 12) u76 76),Z1783,Z1783⟩,⟨(R u49 Z2498 49),(R (R Z5373 u20 20) u36 36),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3176,Z6046,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3488,Z6376,(R u83 (R u65 Z130 65) 83)⟩,⟨(R u83 Z1187 83),(R Z4391 u103 103),(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨Z2067,(R (R (R Z4992 u12 12) u36 36) u76 76),Z2067,Z2067⟩,⟨(R u113 Z2726 113),Z5539,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3725,Z6632,(R Z352 u103 103)⟩,⟨(R u83 Z1395 83),Z4732,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2235,Z5100,Z2235,Z2235⟩,⟨(R u113 Z2928 113),(R Z5710 u36 36),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z564,Z3880,Z7027,Z564⟩,⟨(R u93 Z1532 93),(R (R Z4818 u72 72) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2360 109),(R Z5291 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3046,Z5856,Z3046,Z3046⟩⟩,⟨⟨(R Z934 u81 81),(R (R Z4109 u12 12) u76 76),Z7705,(R Z934 u81 81)⟩,⟨Z1852,(R (R Z4923 u12 12) u76 76),Z1852,Z1852⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (R Z5394 u20 20) u103 103),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨(R Z3235 u64 64),Z6086,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 (R u120 Z3310 120) 128),Z6148,(R u65 Z20 65)⟩,⟨(R u83 Z1024 83),Z4208,Z7774,(R u83 Z1024 83)⟩,⟨Z1927,(R (R (R (R Z4944 u12 12) u20 20) u76 76) u103 103),Z1927,Z1927⟩,⟨(R u49 Z2576 49),Z5441,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3585,Z6524,(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),Z4543,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2147,(R (R (R Z5014 u12 12) u36 36) u76 76),Z2147,Z2147⟩,⟨(R u120 Z2774 120),Z5599,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u65 Z447 65),Z3767,Z6690,(R u65 Z447 65)⟩,⟨Z1448,(R Z4756 u72 72),Z1448,Z1448⟩,⟨Z2279,(R Z5171 u103 103),Z2279,Z2279⟩,⟨Z2979,(R (R Z5761 u36 36) u103 103),Z2979,Z2979⟩⟩,⟨⟨Z714,(R (R Z4020 u72 72) u103 103),Z7148,Z714⟩,⟨(R u93 Z1591 93),(R (R Z4849 u36 36) u72 72),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2420 109),(R Z5326 u20 20),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u128 Z3079 128),Z5968,(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3351,Z6214,(R u1 Z41 1)⟩,⟨Z1095,(R Z4280 u20 20),Z7844,Z1095⟩,⟨(R Z1972 u98 98),(R (R Z4961 u12 12) u76 76),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2628,(R Z5483 u103 103),Z2628,Z2628⟩⟩,⟨⟨Z282,Z3637,(R Z6556 u98 98),Z282⟩,⟨Z1342,Z4604,Z1342,Z1342⟩,⟨(R Z2186 u98 98),(R (R (R Z5033 u12 12) u76 76) u103 103),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R Z2810 u56 56),Z5645,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z507 u76 76),Z3821,Z6837,(R Z507 u76 76)⟩,⟨(R u29 Z1483 29),(R Z4782 u72 72),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2314 109),Z5222,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2998,(R Z5795 u103 103),Z2998,Z2998⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4063 u12 12) u76 76),Z7312,(R u80 Z819 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4880 u72 72) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R Z5353 u20 20) u36 36),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 Z3096 128),Z6014,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3428,Z6276,(R u1 Z99 1)⟩,⟨Z1140,Z4336,Z1140,Z1140⟩,⟨Z1996,(R (R Z4979 u12 12) u76 76),Z1996,Z1996⟩,⟨Z2669,Z5518,Z2669,Z2669⟩⟩,⟨⟨Z315,Z3690,Z6602,Z315⟩,⟨Z1359,Z4655,Z1359,Z1359⟩,⟨Z2212,(R (R Z5055 u12 12) u76 76),Z2212,Z2212⟩,⟨(R u128 (R u120 Z2874 120) 128),(R Z5684 u103 103),(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨Z550,Z3860,Z6985,Z550⟩,⟨(R u29 Z1501 29),(R Z4801 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),Z5257,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3029,(R Z5830 u103 103),Z3029,Z3029⟩⟩,⟨⟨Z922,(R (R Z4087 u12 12) u76 76),Z7540,Z922⟩,⟨(R Z1788 u36 36),(R (R Z4910 u12 12) u76 76),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2504 49),(R (R Z5377 u20 20) u36 36),(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨(R Z3182 u64 64),(R Z6062 u98 98),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3496,Z6384,(R (R Z164 u20 20) u36 36)⟩,⟨(R u83 Z1193 83),Z4416,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z4996 u12 12) u76 76),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2743,Z5554,Z2743,Z2743⟩⟩,⟨⟨(R u24 Z363 24),Z3732,Z6644,(R u24 Z363 24)⟩,⟨Z1402,(R (R (R Z4736 u12 12) u72 72) u76 76),Z1402,Z1402⟩,⟨Z2239,Z5112,Z2239,Z2239⟩,⟨Z2942,Z5722,Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3884,Z7061,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1536 93),(R Z4826 u72 72),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2364 109),Z5301,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3050,Z5872,Z3050,Z3050⟩⟩,⟨⟨(R u83 Z970 83),(R (R Z4116 u12 12) u76 76),Z7712,(R u83 Z970 83)⟩,⟨Z1862,(R (R (R Z4927 u12 12) u36 36) u76 76),Z1862,Z1862⟩,⟨(R u49 Z2525 49),(R Z5400 u20 20),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3263,Z6093,Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u128 (R u120 Z3295 120) 128),Z6116,(R u1 Z7 1)⟩,⟨(R u83 Z981 83),Z4136,Z7721,(R u83 Z981 83)⟩,⟨(R Z1867 u98 98),(R (R Z4932 u12 12) u76 76),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u49 Z2530 49),(R Z5407 u20 20),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z183,Z3540,(R Z6494 u98 98),Z183⟩,⟨(R u24 Z1215 24),(R Z4440 u103 103),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u109 Z2115 109),(R (R (R Z5002 u12 12) u36 36) u76 76),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2756 u56 56),Z5572,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z375 u16 16),Z3739,Z6660,(R Z375 u16 16)⟩,⟨Z1413,(R (R (R (R Z4741 u12 12) u36 36) u72 72) u76 76),Z1413,Z1413⟩,⟨Z2245,Z5136,Z2245,Z2245⟩,⟨Z2956,Z5735,Z2956,Z2956⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z3975 u12 12) u72 72) u76 76),Z7121,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1557 29),(R Z4835 u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2384 45),Z5311,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3056,Z5922,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3320,Z6160,(R u65 Z27 65)⟩,⟨Z1035,Z4243,Z7801,Z1035⟩,⟨Z1940,(R (R (R Z4950 u12 12) u20 20) u76 76),Z1940,Z1940⟩,⟨(R u49 Z2589 49),Z5452,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z244,Z3596,(R Z6538 u98 98),Z244⟩,⟨Z1309,(R (R Z4560 u36 36) u103 103),Z1309,Z1309⟩,⟨Z2156,(R (R (R Z5020 u12 12) u36 36) u76 76),Z2156,Z2156⟩,⟨Z2779,Z5607,Z2779,Z2779⟩⟩,⟨⟨(R Z480 u12 12),Z3793,Z6713,(R Z480 u12 12)⟩,⟨(R Z1460 u76 76),(R Z4766 u72 72),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R Z2291 u76 76),Z5186,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2987,(R Z5772 u36 36),Z2987,Z2987⟩⟩,⟨⟨(R Z747 u16 16),(R Z4040 u72 72),Z7159,(R Z747 u16 16)⟩,⟨Z1606,(R Z4857 u72 72),Z1606,Z1606⟩,⟨Z2440,(R Z5333 u20 20),Z2440,Z2440⟩,⟨(R u128 Z3084 128),(R Z5990 u98 98),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3359,Z6240,(R u65 Z62 65)⟩,⟨(R u24 Z1107 24),(R Z4293 u20 20),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1980,(R (R Z4967 u12 12) u76 76),Z1980,Z1980⟩,⟨(R (R (R Z2654 u20 20) u36 36) u56 56),Z5497,(R (R (R Z2654 u20 20) u36 36) u56 56),(R (R (R Z2654 u20 20) u36 36) u56 56)⟩⟩,⟨⟨Z293,Z3645,Z6570,Z293⟩,⟨Z1348,Z4620,Z1348,Z1348⟩,⟨Z2193,(R (R Z5039 u12 12) u76 76),Z2193,Z2193⟩,⟨(R u120 Z2818 120),Z5657,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z512,Z3835,Z6893,Z512⟩,⟨(R u93 Z1488 93),(R (R Z4787 u20 20) u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),(R Z5239 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3009,Z5805,Z3009,Z3009⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4071 u12 12) u76 76),Z7362,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1729,(R Z4895 u72 72),Z1729,Z1729⟩,⟨(R u49 Z2490 49),(R Z5362 u20 20),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6024,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3456,(R Z6364 u98 98),(R u83 (R u65 Z117 65) 83)⟩,⟨Z1146,Z4360,Z1146,Z1146⟩,⟨Z2030,(R (R Z4984 u12 12) u76 76),Z2030,Z2030⟩,⟨Z2681,Z5526,Z2681,Z2681⟩⟩,⟨⟨Z340,Z3708,Z6610,Z340⟩,⟨Z1370,Z4671,Z1370,Z1370⟩,⟨Z2222,(R (R Z5078 u20 20) u36 36),Z2222,Z2222⟩,⟨(R u120 (R Z2889 u88 88) 120),Z5693,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z557,Z3873,Z7004,Z557⟩,⟨(R u29 Z1507 29),(R Z4810 u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2336 45),Z5282,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3037,Z5844,Z3037,Z3037⟩⟩,⟨⟨Z927,(R (R Z4095 u12 12) u76 76),Z7550,Z927⟩,⟨(R Z1813 u103 103),(R (R Z4915 u12 12) u76 76),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2509 113),(R Z5384 u20 20),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3209,Z6072,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u128 Z3300 128),Z6133,(R u1 Z12 1)⟩,⟨(R u83 (R Z985 u81 81) 83),Z4164,(R Z7733 u98 98),(R u83 (R Z985 u81 81) 83)⟩,⟨Z1871,(R (R (R Z4937 u12 12) u20 20) u76 76),Z1871,Z1871⟩,⟨(R u113 Z2550 113),(R Z5415 u20 20),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3555,Z6508,(R Z191 u76 76)⟩,⟨(R (R u24 (R Z1227 u20 20) 24) u56 56),(R Z4484 u103 103),(R (R u24 (R Z1227 u20 20) 24) u56 56),(R (R u24 (R Z1227 u20 20) 24) u56 56)⟩,⟨(R u109 Z2128 109),(R (R Z5006 u12 12) u76 76),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u120 Z2764 120),Z5584,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u1 Z415 1),Z3759,Z6676,(R u1 Z415 1)⟩,⟨Z1426,(R (R (R Z4745 u12 12) u72 72) u76 76),Z1426,Z1426⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z5150 u36 36),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z2964,Z5750,Z2964,Z2964⟩⟩,⟨⟨(R Z694 u16 16),(R Z3992 u72 72),(R Z7129 u98 98),(R Z694 u16 16)⟩,⟨(R u29 Z1567 29),(R Z4840 u72 72),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2394 45),(R (R Z5317 u20 20) u36 36),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3066,Z5942,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3328,(R Z6194 u98 98),(R (R u65 Z34 65) u81 81)⟩,⟨Z1065,Z4252,Z7820,Z1065⟩,⟨Z1946,(R (R Z4954 u12 12) u76 76),Z1946,Z1946⟩,⟨(R u113 (R u83 Z2605 83) 113),(R (R Z5465 u36 36) u103 103),(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩⟩,⟨⟨Z261,Z3616,(R Z6543 u98 98),Z261⟩,⟨Z1323,(R Z4584 u36 36),Z1323,Z1323⟩,⟨Z2166,(R (R Z5024 u12 12) u76 76),Z2166,Z2166⟩,⟨Z2801,Z5622,Z2801,Z2801⟩⟩,⟨⟨Z492,Z3799,Z6737,Z492⟩,⟨(R Z1465 u76 76),(R Z4772 u72 72),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2297 45),(R Z5193 u20 20),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2991,(R Z5778 u36 36),Z2991,Z2991⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4051 u12 12) u76 76),Z7207,(R u80 Z757 80)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R Z4866 u36 36) u72 72),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5339 u20 20),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u128 Z3089 128),Z5998,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3385,Z6260,(R u65 Z67 65)⟩,⟨Z1114,(R Z4305 u20 20),Z1114,Z1114⟩,⟨Z1985,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1985,Z1985⟩,⟨Z2662,Z5502,Z2662,Z2662⟩⟩,⟨⟨(R Z297 u72 72),Z3672,Z6580,(R Z297 u72 72)⟩,⟨Z1352,(R Z4628 u103 103),Z1352,Z1352⟩,⟨Z2199,(R (R Z5044 u12 12) u76 76),Z2199,Z2199⟩,⟨Z2831,(R Z5665 u36 36),Z2831,Z2831⟩⟩,⟨⟨Z532,Z3845,Z6927,Z532⟩,⟨(R u93 Z1492 93),(R (R (R Z4791 u20 20) u72 72) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),(R Z5248 u36 36),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3017,(R Z5820 u103 103),Z3017,Z3017⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4077 u12 12) u76 76),Z7514,(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1735 u36 36),(R Z4903 u72 72),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2494 49),(R Z5368 u20 20),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6036,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3464,Z6370,(R u65 Z127 65)⟩,⟨(R u24 Z1158 24),Z4372,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2045,(R (R Z4989 u12 12) u76 76),Z2045,Z2045⟩,⟨(R u113 Z2714 113),Z5531,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3718,Z6620,(R (R Z349 u72 72) u103 103)⟩,⟨(R u83 Z1388 83),Z4723,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨Z2229,Z5095,Z2229,Z2229⟩,⟨Z2916,Z5705,Z2916,Z2916⟩⟩,⟨⟨(R Z561 u76 76),Z3877,Z7019,(R Z561 u76 76)⟩,⟨(R u93 Z1527 93),(R Z4814 u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2356 109),(R Z5287 u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3043,Z5852,Z3043,Z3043⟩⟩,⟨⟨(R Z931 u81 81),(R (R Z4101 u12 12) u76 76),(R Z7695 u98 98),(R Z931 u81 81)⟩,⟨Z1849,(R (R Z4920 u12 12) u76 76),Z1849,Z1849⟩,⟨(R u113 Z2515 113),(R Z5389 u20 20),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3232 u64 64),Z6080,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z3306 128),Z6140,(R u1 Z16 1)⟩,⟨(R u83 Z1018 83),Z4196,(R Z7751 u98 98),(R u83 Z1018 83)⟩,⟨(R u109 Z1917 109),(R (R (R Z4941 u12 12) u20 20) u76 76),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2557 113),Z5426,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3575,Z6516,(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),Z4519,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2144,(R (R Z5011 u12 12) u76 76),Z2144,Z2144⟩,⟨(R u120 Z2771 120),Z5591,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3763,Z6682,(R u65 Z440 65)⟩,⟨Z1441,(R (R (R Z4750 u12 12) u72 72) u76 76),Z1441,Z1441⟩,⟨Z2271,Z5163,Z2271,Z2271⟩,⟨Z2975,(R Z5754 u36 36),Z2975,Z2975⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4012 u36 36) u72 72),Z7143,(R u80 Z710 80)⟩,⟨(R u93 Z1581 93),(R Z4846 u72 72),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2398 45),(R Z5322 u20 20),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3073 u64 64),Z5960,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3337,Z6208,(R u1 Z38 1)⟩,⟨(R u93 Z1082 93),(R (R Z4273 u20 20) u36 36),Z7830,(R u93 Z1082 93)⟩,⟨Z1965,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1965,Z1965⟩,⟨(R u113 Z2615 113),(R Z5472 u36 36),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z267,Z3632,(R Z6550 u98 98),Z267⟩,⟨Z1336,Z4595,Z1336,Z1336⟩,⟨(R Z2183 u98 98),(R (R (R Z5029 u12 12) u76 76) u103 103),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2807,Z5633,Z2807,Z2807⟩⟩,⟨⟨Z504,Z3816,Z6831,Z504⟩,⟨(R u29 Z1472 29),(R Z4777 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2303 45),(R Z5207 u20 20),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2995,(R Z5790 u103 103),Z2995,Z2995⟩⟩,⟨⟨(R u80 Z806 80),(R (R (R Z4057 u12 12) u20 20) u76 76),Z7285,(R u80 Z806 80)⟩,⟨Z1659,(R Z4873 u72 72),Z1659,Z1659⟩,⟨(R u80 Z2468 80),(R Z5345 u20 20),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3093,Z6008,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3420,Z6270,(R u1 Z89 1)⟩,⟨Z1131,Z4316,Z1131,Z1131⟩,⟨Z1993,(R (R Z4976 u12 12) u76 76),Z1993,Z1993⟩,⟨(R u120 Z2666 120),Z5509,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z308,Z3682,Z6592,Z308⟩,⟨Z1356,(R Z4643 u103 103),Z1356,Z1356⟩,⟨Z2209,(R (R Z5049 u12 12) u76 76),Z2209,Z2209⟩,⟨(R u120 Z2869 120),Z5675,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z536 u12 12),Z3856,Z6955,(R Z536 u12 12)⟩,⟨(R u93 Z1497 93),(R (R Z4796 u20 20) u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2328 109),Z5253,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3023,(R Z5825 u103 103),Z3023,Z3023⟩⟩,⟨⟨Z908,(R (R (R Z4083 u12 12) u36 36) u76 76),Z7534,Z908⟩,⟨Z1784,(R (R Z4907 u12 12) u76 76),Z1784,Z1784⟩,⟨(R u49 Z2499 49),(R (R (R Z5374 u20 20) u36 36) u103 103),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3179 u64 64),Z6048,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3489,Z6378,Z141⟩,⟨Z1190,(R Z4392 u103 103),Z1190,Z1190⟩,⟨(R u120 Z2068 120),(R (R Z4993 u12 12) u76 76),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2731,Z5540,Z2731,Z2731⟩⟩,⟨⟨Z354,Z3726,Z6634,Z354⟩,⟨Z1396,(R (R (R Z4733 u12 12) u72 72) u76 76),Z1396,Z1396⟩,⟨Z2236,Z5101,Z2236,Z2236⟩,⟨(R u113 Z2933 113),(R Z5711 u36 36),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z618,Z3881,Z7029,Z618⟩,⟨(R u93 Z1533 93),(R Z4823 u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2361 109),Z5295,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3047,Z5866,Z3047,Z3047⟩⟩,⟨⟨(R u83 Z967 83),(R (R Z4111 u12 12) u76 76),Z7706,(R u83 Z967 83)⟩,⟨Z1853,(R (R Z4924 u12 12) u76 76),Z1853,Z1853⟩,⟨Z2522,(R (R Z5396 u20 20) u103 103),Z2522,Z2522⟩,⟨(R u128 Z3242 128),Z6088,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3313 128),Z6150,(R u65 Z21 65)⟩,⟨(R u83 Z1025 83),Z4220,Z7789,(R u83 Z1025 83)⟩,⟨Z1930,(R (R (R Z4945 u12 12) u20 20) u76 76),Z1930,Z1930⟩,⟨(R u49 Z2577 49),Z5443,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3586,Z6528,(R u65 Z227 65)⟩,⟨(R u93 Z1293 93),(R Z4553 u36 36),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2150,(R (R (R Z5015 u12 12) u36 36) u76 76),Z2150,Z2150⟩,⟨(R u120 Z2775 120),(R Z5600 u103 103),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z455,Z3769,Z6692,Z455⟩,⟨Z1450,(R (R Z4758 u36 36) u72 72),Z1450,Z1450⟩,⟨Z2280,Z5176,Z2280,Z2280⟩,⟨Z2982,(R (R Z5765 u36 36) u103 103),Z2982,Z2982⟩⟩,⟨⟨Z715,(R Z4023 u72 72),Z7149,Z715⟩,⟨(R u93 Z1592 93),(R Z4850 u72 72),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2421 109),(R Z5327 u20 20),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3080,Z5974,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3352,Z6216,(R u1 Z42 1)⟩,⟨(R u24 Z1096 24),(R (R Z4281 u20 20) u103 103),Z7846,(R u24 Z1096 24)⟩,⟨(R Z1973 u98 98),(R (R Z4963 u12 12) u76 76),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R (R Z2649 u36 36) u56 56),(R Z5486 u103 103),(R (R Z2649 u36 36) u56 56),(R (R Z2649 u36 36) u56 56)⟩⟩,⟨⟨Z283,Z3639,(R Z6558 u98 98),Z283⟩,⟨Z1343,Z4611,Z1343,Z1343⟩,⟨(R Z2187 u98 98),(R (R (R Z5034 u12 12) u76 76) u103 103),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z2811 u56 56),Z5651,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R Z508 u76 76),Z3823,Z6856,(R Z508 u76 76)⟩,⟨(R u93 Z1484 93),(R Z4783 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),Z5223,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2999,Z5797,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4064 u12 12) u76 76),Z7313,(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4881 u72 72) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u128 Z2478 128),(R (R Z5355 u20 20) u103 103),(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨(R u128 Z3097 128),Z6016,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3430,Z6280,(R u1 Z101 1)⟩,⟨(R Z1142 u88 88),(R Z4340 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1998,(R (R Z4980 u12 12) u76 76),Z1998,Z1998⟩,⟨(R u120 Z2671 120),Z5519,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z320,Z3691,Z6603,Z320⟩,⟨Z1360,Z4656,Z1360,Z1360⟩,⟨Z2217,(R (R Z5056 u12 12) u76 76),Z2217,Z2217⟩,⟨(R u128 (R u120 Z2877 120) 128),(R Z5685 u103 103),(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨Z551,Z3861,Z6986,Z551⟩,⟨(R u29 Z1502 29),(R (R Z4803 u36 36) u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2332 45),(R Z5274 u36 36),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3031,(R Z5831 u103 103),Z3031,Z3031⟩⟩,⟨⟨Z923,(R (R Z4088 u12 12) u76 76),Z7541,Z923⟩,⟨(R Z1789 u36 36),(R (R (R Z4911 u12 12) u36 36) u76 76),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2505 49),(R (R Z5379 u20 20) u36 36),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3183,(R Z6064 u98 98),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3519,Z6386,(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R Z1198 u88 88),Z4420,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2083,(R (R Z4997 u12 12) u76 76),Z2083,Z2083⟩,⟨Z2744,Z5557,Z2744,Z2744⟩⟩,⟨⟨(R u24 Z365 24),Z3733,Z6648,(R u24 Z365 24)⟩,⟨(R u83 Z1403 83),(R (R (R Z4737 u12 12) u72 72) u76 76),(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2240,Z5113,Z2240,Z2240⟩,⟨Z2946,(R Z5725 u103 103),Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3885,Z7066,(R u45 (R u29 Z638 29) 45)⟩,⟨Z1553,(R Z4827 u72 72),Z1553,Z1553⟩,⟨(R u109 Z2365 109),Z5302,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3051,Z5874,Z3051,Z3051⟩⟩,⟨⟨(R u83 Z971 83),(R (R Z4117 u12 12) u76 76),Z7714,(R u83 Z971 83)⟩,⟨Z1863,(R (R Z4928 u12 12) u76 76),Z1863,Z1863⟩,⟨(R u49 Z2526 49),(R Z5401 u20 20),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u128 Z3291 128),Z6094,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41597 ok41597)
