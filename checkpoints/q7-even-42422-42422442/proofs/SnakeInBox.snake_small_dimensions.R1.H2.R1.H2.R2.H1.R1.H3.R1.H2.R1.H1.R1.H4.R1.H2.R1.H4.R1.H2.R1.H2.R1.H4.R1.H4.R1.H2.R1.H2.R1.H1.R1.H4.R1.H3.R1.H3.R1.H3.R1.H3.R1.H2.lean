import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s27042 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 109962102800456) (lf 286725) (lf 286725)) (node (lf 1062952877763674252) (lf 123158994092108) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7449698319) (lf 1130534362313244752) (lf 7449698319) (lf 7449698319)) (node (lf 16577896691) (lf 9076536757075279380502) (lf 16577896691) (lf 16577896691))) (node (node (lf 1138699) (lf 138551552901244) (lf 1138699) (lf 1138699)) (node (lf 101717107957927) (lf 137998104920076) (lf 101717107957927) (lf 101717107957927)) (node (lf 12617969311018801217558) (lf 675614719486377992) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2089211) (lf 1044925280483147812) (lf 2089211) (lf 2089211))) (node (node (lf 99516339626117) (lf 918834389206007862) (lf 99516339626117) (lf 99516339626117)) (node (lf 1040447) (lf 1130494776001740822) (lf 1040447) (lf 1040447)) (node (lf 16980353181) (lf 8781623031379431981064) (lf 16980353181) (lf 16980353181)) (node (lf 3522869) (lf 936856480001851440) (lf 3522869) (lf 3522869))) (node (node (lf 99517413499013) (lf 1008905284120641580) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333810761) (lf 138002668585008) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257863) (lf 7969822180245194080270) (lf 15638257863) (lf 15638257863)) (node (lf 3178861) (lf 9076843028238220197958) (lf 3178861) (lf 3178861)))) (node (node (node (lf 7158066364012550996100) (lf 878297596391964716) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131404458745999) (lf 9298113886230101524552) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027399313) (lf 1130538761970434152) (lf 14027399313) (lf 14027399313)) (node (lf 16443662517) (lf 1044917583901753366) (lf 16443662517) (lf 16443662517))) (node (node (lf 112710479093899) (lf 123159530078275) (lf 112710479093899) (lf 112710479093899)) (node (lf 9076653868811560468630) (lf 1098963530625744908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 7305658325498614562824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70927023792239) (lf 8560181053094384680996) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 100065692762246) (lf 963882480107700300) (lf 100065692762246) (lf 100065692762246)) (node (lf 614467) (lf 1071941933532561430) (lf 614467) (lf 614467)) (node (lf 942183) (lf 7231862344203410636812) (lf 942183) (lf 942183)) (node (lf 3195205) (lf 1062977062656868400) (lf 3195205) (lf 3195205))) (node (node (lf 1035923583015338118) (lf 1144037462198173740) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311039013061) (lf 891813891691561016) (lf 119311039013061) (lf 119311039013061)) (node (lf 7449976939) (lf 9002686729286012026900) (lf 7449976939) (lf 7449976939)) (lf 3309943))) (node (node (node (lf 13221666949) (lf 123156980588590) (lf 13221666949) (lf 13221666949)) (node (lf 1482805) (lf 1130494775062216712) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 9002641686692668473352) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783987) (lf 882787998927192086) (lf 17114783987) (lf 17114783987))) (node (node (lf 122891) (lf 94568470151212) (lf 122891) (lf 122891)) (node (lf 1548443) (lf 1130517865209397262) (lf 1548443) (lf 1548443)) (node (lf 1008925627905638600) (lf 7674674271766769500168) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3318163) (lf 891803990382477350) (lf 3318163) (lf 3318163))) (node (node (lf 466965) (lf 900815593455288366) (lf 466965) (lf 466965)) (node (lf 7822338331541218279556) (lf 1071946881670430756) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 8560181039900245147660) (lf 1876069) (lf 1876069)) (node (lf 3359055) (lf 8560181070686570725444) (lf 3359055) (lf 3359055))) (node (node (lf 3825508361) (lf 1008922876441165870) (lf 3825508361) (lf 3825508361)) (node (lf 630859) (lf 1130517868833275972) (lf 630859) (lf 630859)) (node (lf 16980484325) (lf 7969822183543728963604) (lf 16980484325) (lf 16980484325)) (lf 3506559))) (node (node (node (lf 13355835527) (lf 109964048269379) (lf 13355835527) (lf 13355835527)) (node (lf 103915996881045) (lf 1130533257969762312) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330671253) (lf 8559955857719852957704) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577798329) (lf 9076843001849941131286) (lf 16577798329) (lf 16577798329))) (node (node (lf 936828446616682632) (lf 123156846215212) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953559221) (lf 1130511268542185492) (lf 12953559221) (lf 12953559221)) (node (lf 2056395) (lf 7969885227341442498568) (lf 2056395) (lf 2056395)) (node (lf 3522847) (lf 8707800042780114944038) (lf 3522847) (lf 3522847))) (node (node (lf 990895282651873428) (lf 918844285615964232) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 44535120453701) (lf 1062940781927301158) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 9076473702282449567758) (lf 16443547845) (lf 16443547845)) (node (lf 3178841) (lf 8707908145663846449220) (lf 3178841) (lf 3178841))) (node (node (lf 15772016811) (lf 1144037462735044660) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082829) (lf 1130522267014070342) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911023) (lf 8781587009179482718228) (lf 16040911023) (lf 16040911023)) (lf 116557896908867)))) (node (node (node (node (lf 1204357) (lf 116559172567124) (lf 1204357) (lf 1204357)) (node (lf 26941189349391) (lf 123159530963028) (lf 26941189349391) (lf 26941189349391)) (node (lf 1504262754050588686) (lf 138002668978256) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 9224480056519836713138) (lf 7674593214670058078230) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624254603) (lf 1135017068199903304) (lf 13624254603) (lf 13624254603)) (node (lf 135802505339063) (lf 891797947766325260) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441748119) (lf 7231862342004387381256) (lf 119311441748119) (lf 119311441748119)) (node (lf 70926889558125) (lf 1107975676205858852) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 954848892909928580) (lf 112163072114764) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819292335) (lf 1130504671606538262) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 8707908112678497615880) (lf 17114587351) (lf 17114587351)) (node (lf 3473719) (lf 1071964470836232240) (lf 3473719) (lf 3473719))) (node (node (lf 1026919682631049378) (lf 963875884916981804) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 99135164195684672269221896) (lf 138004279394352) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911015) (lf 8707908115977032499214) (lf 16040911015) (lf 16040911015)) (node (lf 3342701) (lf 8707836094666878156880) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1409392645) (lf 918828892922937388) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664260750) (lf 1008923978502946900) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430150867) (lf 1099008061853302892) (lf 14430150867) (lf 14430150867)) (node (lf 16980549813) (lf 1107967979624464406) (lf 16980549813) (lf 16980549813))) (node (node (lf 112710479126669) (lf 123159664312387) (lf 112710479126669) (lf 112710479126669)) (node (lf 466999) (lf 747682759824424974) (lf 466999) (lf 466999)) (node (lf 5973401673) (lf 8781397851398063046664) (lf 5973401673) (lf 5973401673)) (node (lf 14093884496544902529086) (lf 8560226089090658467876) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 117659959222406) (lf 1144031962760986710) (lf 117659959222406) (lf 117659959222406)) (node (lf 1663171) (lf 747687708499165220) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 7231871351402665394188) (lf 1990885) (lf 1990885)) (node (lf 3162439) (lf 7305793459875714990136) (lf 3162439) (lf 3162439))) (node (node (lf 3825524773) (lf 7896026214343152943150) (lf 3825524773) (lf 3825524773)) (node (lf 119310502109321) (lf 1130522266074546232) (lf 119310502109321) (lf 119310502109321)) (node (lf 9224444023324234301610) (lf 738671705970737172) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3219847))) (node (node (node (lf 4764803079) (lf 105565197197364) (lf 4764803079) (lf 4764803079)) (node (lf 93089501971846011145191444) (lf 1130504670667014152) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974708232082422267924) (lf 6051171642093026263048) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114783959) (lf 8707754997987748134934) (lf 17114783959) (lf 17114783959))) (node (node (lf 96216999387271) (lf 12886179984) (lf 96216999387271) (lf 96216999387271)) (node (lf 1564827) (lf 1130533258372415502) (lf 1564827) (lf 1564827)) (node (lf 1827037) (lf 8781478916191355863048) (lf 1827037) (lf 1827037)) (node (lf 3482023) (lf 1098969576328527910) (lf 3482023) (lf 3482023))) (node (node (lf 5973155861) (lf 900818891990171700) (lf 5973155861) (lf 5973155861)) (node (lf 1630279) (lf 828753601303609382) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 8560262104693537964044) (lf 7852630117) (lf 7852630117)) (node (lf 3539279) (lf 891820486949388356) (lf 3539279) (lf 3539279))) (node (node (lf 7046897713) (lf 864791196093300788) (lf 7046897713) (lf 7046897713)) (node (lf 1679437) (lf 1130531062973005892) (lf 1679437) (lf 1679437)) (node (lf 16980484269) (lf 7674728321559367811092) (lf 16980484269) (lf 16980484269)) (lf 10940022928))) (node (node (node (lf 7305658333200028598407) (lf 116561118781524) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9002857885867424759956) (lf 1130537656016338952) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406036) (lf 9076464691784659927048) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443449529) (lf 7305658340891777351716) (lf 16443449529) (lf 16443449529))) (node (node (lf 1543675923) (lf 900815592649981998) (lf 1543675923) (lf 1543675923)) (node (lf 12685058221) (lf 1130517865612050452) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 9002902895471056437256) (lf 6241820749) (lf 6241820749)) (node (lf 3326247) (lf 8707908129171172032550) (lf 3326247) (lf 3326247))) (node (node (lf 157234323701774) (lf 1144024266984898632) (lf 157234323701774) (lf 157234323701774)) (node (lf 48933703852103) (lf 1098969578946330662) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 7231862345302922264590) (lf 1892455) (lf 1892455)) (node (lf 3440987) (lf 7969930297422576746566) (lf 3440987) (lf 3440987))) (node (node (lf 26941055082509) (lf 1008916279908171830) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 1130533262130511942) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960233) (lf 9076770943156391444500) (lf 16040960233) (lf 16040960233)) (lf 15033565251)))) (node (node (node (node (lf 1204359) (lf 117658213859395) (lf 1204359) (lf 1204359)) (node (lf 61026049777679) (lf 1135024766727454806) (lf 61026049777679) (lf 61026049777679)) (node (lf 184723389907016) (lf 1130533263338471512) (lf 184723389907016) (lf 184723389907016)) (node (lf 68727329300565) (lf 9002758787979561713686) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1206988890263601156) (lf 963882476215304259) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 100617327796375) (lf 972862741059141644) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 8560027915313891016712) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672121417788) (lf 8560118002699601379364) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 954862087519248516) (lf 138551351181436) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 106115624304824) (lf 1130512368188047382) (lf 106115624304824) (lf 106115624304824)) (node (lf 1013431976714764496) (lf 8781713103371979554824) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3391803) (lf 1062958370958917680) (lf 3391803) (lf 3391803))) (node (node (lf 1368103) (lf 1008916279237083180) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 138004682096688) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 6789077440436839301140) (lf 1908841) (lf 1908841)) (node (lf 3195253) (lf 1044949471350030416) (lf 3195253) (lf 3195253)))) (node (node (node (lf 9463472261) (lf 123158389948460) (lf 9463472261) (lf 9463472261)) (node (lf 3691421747) (lf 698136016694919176) (lf 3691421747) (lf 3691421747)) (node (lf 16309182611) (lf 6051162634893771505672) (lf 16309182611) (lf 16309182611)) (node (lf 9298262528114529304756) (lf 7969822184643240591382) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 112711552966797) (lf 1144031966183538774) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953526455) (lf 828747553117241358) (lf 12953526455) (lf 12953526455)) (node (lf 119311441764553) (lf 891787497708060680) (lf 119311441764553) (lf 119311441764553)) (node (lf 1148555359906676926) (lf 8781623046772594769956) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 3825393685) (lf 819749700650844204) (lf 3825393685) (lf 3825393685)) (node (lf 97926681115943860034904130) (lf 828752501791981604) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990887) (lf 891789696731316236) (lf 1990887) (lf 1990887)) (node (lf 3293511) (lf 7674737348549831868472) (lf 3293511) (lf 3293511))) (node (node (lf 3288653833) (lf 7527172397661583638574) (lf 3288653833) (lf 3288653833)) (node (lf 128107132035209) (lf 1130533261190987832) (lf 128107132035209) (lf 128107132035209)) (node (lf 13429788191944845590572) (lf 9002749779680795328532) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3441021))) (node (node (node (lf 4764917767) (lf 123157383241780) (lf 4764917767) (lf 4764917767)) (node (lf 101716973740197) (lf 1130512367248523272) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307530389) (lf 6051198663690790535176) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577650871) (lf 891795198181949462) (lf 16577650871) (lf 16577650871))) (node (node (lf 95667176464518) (lf 117658214334550) (lf 95667176464518) (lf 95667176464518)) (node (lf 2056371) (lf 698140415546802196) (lf 2056371) (lf 2056371)) (node (lf 1810587) (lf 7969876220142187741192) (lf 1810587) (lf 1810587)) (node (lf 3244301) (lf 7969876236634862157862) (lf 3244301) (lf 3244301))) (node (node (lf 10330573028832359645192) (lf 123157517402166) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 118210990497927) (lf 891803996086911014) (lf 118210990497927) (lf 118210990497927)) (node (lf 6778560549) (lf 9076861010750892507148) (lf 6778560549) (lf 6778560549)) (node (lf 3424597) (lf 8781587035567761784900) (lf 3424597) (lf 3424597))) (node (node (lf 1400875) (lf 900825490670551092) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 1130534361507938372) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298226494919463764140) (lf 9076680871163843870740) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 98966986424372))) (node (node (node (lf 110510650499207) (lf 117660629778499) (lf 110510650499207) (lf 110510650499207)) (node (lf 1499191) (lf 137997837139976) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 7231799291609604079624) (lf 1761367) (lf 1761367)) (node (lf 135256306548920) (lf 8707610890496253411364) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 14161207443) (lf 1144009972528431150) (lf 14161207443) (lf 14161207443)) (node (lf 16980091053) (lf 1130531059751780372) (lf 16980091053) (lf 16980091053)) (node (lf 15101305037) (lf 8560226073697495678984) (lf 15101305037) (lf 15101305037)) (node (lf 3457327) (lf 891813885987192880) (lf 3457327) (lf 3457327))) (node (node (lf 417827) (lf 123159530668116) (lf 417827) (lf 417827)) (node (lf 48933166964745) (lf 91269868027942) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 8560027918612425900046) (lf 7047274535) (lf 7047274535)) (node (lf 3318163) (lf 9002947965552190685254) (lf 3318163) (lf 3318163))) (node (node (lf 90673421238059478307651620) (lf 1144037462869262390) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8117504253868195217548) (lf 1130538759688732742) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130857723298000) (lf 738672805482364950) (lf 130857723298000) (lf 130857723298000)) (lf 94568940011564)))) (node (node (node (node (lf 1335435) (lf 138549405122684) (lf 1335435) (lf 1335435)) (node (lf 91277957943849737030778894) (lf 1144052856703139964) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 123709085556881) (lf 1071984265065775208) (lf 123709085556881) (lf 123709085556881)) (node (lf 13724936101522781798452) (lf 882787994900496406) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 86321394720907) (lf 1144026466477916236) (lf 86321394720907) (lf 86321394720907)) (node (lf 9076653869361651925158) (lf 1062934733606715404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 738665114269679624) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1139548161054703804) (lf 7969876235535350530084) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 5838921751) (lf 123158725263432) (lf 5838921751) (lf 5838921751)) (node (lf 12953567416) (lf 1130522263792844822) (lf 12953567416) (lf 12953567416)) (node (lf 123709958062288) (lf 5534689831825006821388) (lf 123709958062288) (lf 123709958062288)) (node (lf 3522875) (lf 1044953867785797680) (lf 3522875) (lf 3522875))) (node (node (lf 100617059360903) (lf 1008918478260371500) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912455614601) (lf 138005219033136) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257865) (lf 7969669061156398088212) (lf 15638257865) (lf 15638257865)) (node (lf 3211639) (lf 9076861052532334362712) (lf 3211639) (lf 3211639)))) (node (node (node (lf 10000375941) (lf 918829986596020270) (lf 10000375941) (lf 10000375941)) (node (lf 12282388627) (lf 698140414741495816) (lf 12282388627) (lf 12282388627)) (node (lf 64327135158293) (lf 7305541231908302716936) (lf 64327135158293) (lf 64327135158293)) (node (lf 69826975031351) (lf 7305793441184017317910) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7527046286980976582794) (lf 139653010145347) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11585104751533025017898) (lf 1130511268139532302) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 14564384969) (lf 1098953083654111240) (lf 14564384969) (lf 14564384969)) (node (lf 3162371) (lf 9003056033251550101540) (lf 3162371) (lf 3162371))) (node (node (lf 729111) (lf 954857689472204844) (lf 729111) (lf 729111)) (node (lf 117111747322053) (lf 972867689868099620) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 7305793435686459179020) (lf 1925315) (lf 1925315)) (node (lf 3391821) (lf 8707908139066776682552) (lf 3391821) (lf 3391821))) (node (node (lf 7046750217) (lf 9371846805035894243374) (lf 7046750217) (lf 7046750217)) (node (lf 8560226109437932765320) (lf 1107986673805738040) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16980484331) (lf 828743699055116308) (lf 16980484331) (lf 16980484331)) (lf 3383707))) (node (node (node (lf 11208302727) (lf 954863182198366262) (lf 11208302727) (lf 11208302727)) (node (lf 103916265447573) (lf 1130522262853320712) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704738771141) (lf 7231790284410349322248) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577896681) (lf 936831194455736342) (lf 16577896681) (lf 16577896681))) (node (node (lf 114908697059465) (lf 105564660170796) (lf 114908697059465) (lf 114908697059465)) (node (lf 9224227824150015983770) (lf 137998641790996) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826971) (lf 9002893888271801679880) (lf 1826971) (lf 1826971)) (node (lf 3408159) (lf 8560181054193896308774) (lf 3408159) (lf 3408159))) (node (node (lf 103914386137229) (lf 117660630351958) (lf 103914386137229) (lf 103914386137229)) (node (lf 1035937878814244998) (lf 972868789379727398) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638241445) (lf 6789077437138304417806) (lf 15638241445) (lf 15638241445)) (node (lf 3424599) (lf 8560262135479863541828) (lf 3424599) (lf 3424599))) (node (node (lf 11745468587) (lf 1144019870549000244) (lf 11745468587) (lf 11745468587)) (node (lf 100344237589254090412032012) (lf 138001863671876) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8523735087) (lf 9002902902068126203924) (lf 8523735087) (lf 8523735087)) (lf 109962102702152))) (node (node (node (lf 900799099506311300) (lf 15033958467) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 65424633159703) (lf 738675560435449868) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003847) (lf 8559964864919107715080) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056315) (lf 882795691481890852) (lf 2056315) (lf 2056315))) (node (node (lf 3556941829) (lf 123157383086132) (lf 3556941829) (lf 3556941829)) (node (lf 516151) (lf 1130537656821645332) (lf 516151) (lf 516151)) (node (lf 16980353237) (lf 9076734907762302648328) (lf 16980353237) (lf 16980353237)) (node (lf 3391797) (lf 1062950674377408560) (lf 3391797) (lf 3391797))) (node (node (lf 1466531) (lf 7379481350381815316524) (lf 1466531) (lf 1466531)) (node (lf 44535120437257) (lf 138001863180336) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798663) (lf 7969741115451901263886) (lf 7986798663) (lf 7986798663)) (node (lf 3342691) (lf 8707836089169320017990) (lf 3342691) (lf 3342691))) (node (node (lf 130303739076749) (lf 123158725656648) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 1130531063778312272) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15973810384) (lf 7674584207470803320854) (lf 15973810384) (lf 15973810384)) (lf 98966986522676))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 109961632350275) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709974640019669132) (lf 1135019269169315916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449665551) (lf 1098992668690514000) (lf 7449665551) (lf 7449665551)) (node (lf 16443662547) (lf 747680004737122326) (lf 16443662547) (lf 16443662547))) (node (node (lf 1006739467) (lf 918844280247222339) (lf 1006739467) (lf 1006739467)) (node (lf 135802102669491) (lf 828747552983023628) (lf 135802102669491) (lf 135802102669491)) (node (lf 12618104419557713788950) (lf 6125057697579801018376) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056435) (lf 1062939679261065252) (lf 2056435) (lf 2056435))) (node (node (lf 117108525670533) (lf 963870385479794742) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953575607) (lf 85222217875478) (lf 12953575607) (lf 12953575607)) (node (lf 9298167940976408625308) (lf 9002983960264349253640) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3359031) (lf 972885277557686320) (lf 3359031) (lf 3359031))) (node (node (lf 125906229502117) (lf 7379517379178834346028) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852041) (lf 118757658394672) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257831) (lf 8707745986390446866446) (lf 15638257831) (lf 15638257831)) (node (lf 3195245) (lf 1044943973791891526) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1089541) (lf 810742501865848876) (lf 1089541) (lf 1089541)) (node (lf 855780147877691534) (lf 1008923977697640520) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101206673) (lf 138004279591016) (lf 15101206673) (lf 15101206673)) (node (lf 134706483601589) (lf 1062931982679670806) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 86321394720901) (lf 123159530987604) (lf 86321394720901) (lf 86321394720901)) (node (lf 1515577) (lf 698140415144149006) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 7969741112153366380552) (lf 1777753) (lf 1777753)) (node (lf 69826975227967) (lf 8781541981979301953572) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 117657878806662) (lf 1144026465202847820) (lf 117657878806662) (lf 117657878806662)) (node (lf 680003) (lf 1130534358420930582) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 7305649320498383061004) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227973) (lf 1099005860212703280) (lf 3227973) (lf 3227973))) (node (node (lf 1035927981061849222) (lf 7379508373079091216430) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035269) (lf 1130512370469748792) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 9076473705580984451092) (lf 16040960235) (lf 16040960235)) (lf 3342711))) (node (node (node (lf 13221798021) (lf 123156979802158) (lf 13221798021) (lf 13221798021)) (node (lf 64325255864357) (lf 85221278351368) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632900) (lf 9076428662987640897544) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880279) (lf 7674737329858134196246) (lf 16577880279) (lf 16577880279))) (node (node (lf 122887) (lf 95667981778990) (lf 122887) (lf 122887)) (node (lf 2056381) (lf 1044920335231418382) (lf 2056381) (lf 2056381)) (node (lf 761939) (lf 7969822176946659196936) (lf 761939) (lf 761939)) (node (lf 3326211) (lf 936839987327270950) (lf 3326211) (lf 3326211))) (node (node (lf 729109) (lf 918829991964803118) (lf 729109) (lf 729109)) (node (lf 8412634141899923931268) (lf 1107975678689460260) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 8707754992490189996044) (lf 7315726437) (lf 7315726437)) (node (lf 3408207) (lf 8707755023276515573828) (lf 3408207) (lf 3408207))) (node (node (lf 7046897701) (lf 1008923975952810030) (lf 7046897701) (lf 7046897701)) (node (lf 15772262603) (lf 972885282054144068) (lf 15772262603) (lf 15772262603)) (node (lf 15906676941) (lf 8560117993903508357140) (lf 15906676941) (lf 15906676941)) (lf 3178881))) (node (node (node (lf 11208417415) (lf 109964250579016) (lf 11208417415) (lf 11208417415)) (node (lf 134702322458773) (lf 1071941932593037320) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 8707529810309797806088) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577667257) (lf 9076861016248450646038) (lf 16577667257) (lf 16577667257))) (node (node (lf 114358941237388) (lf 1135001673762045996) (lf 114358941237388) (lf 114358941237388)) (node (lf 12953559213) (lf 891797948303196180) (lf 12953559213) (lf 12953559213)) (node (lf 1663131) (lf 8560181037701221892104) (lf 1663131) (lf 1663131)) (node (lf 3309861) (lf 9076734924254977064998) (lf 3309861) (lf 3309861))) (node (node (lf 990895282651873420) (lf 954873082634993736) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 48933166964805) (lf 1130533259983028262) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547813) (lf 6125057700878335901710) (lf 16443547813) (lf 16443547813)) (node (lf 3277145) (lf 9076843027138708570180) (lf 3277145) (lf 3277145))) (node (node (lf 8633859947400709554314) (lf 963875885588070454) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871749) (lf 1044943975603830854) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718383) (lf 9002947938064399990804) (lf 17114718383) (lf 17114718383)) (lf 116561319952468)))) (node (node (node (node (lf 1335429) (lf 116558702215235) (lf 1335429) (lf 1335429)) (node (lf 26941189316623) (lf 1135023667215827028) (lf 26941189316623) (lf 26941189316623)) (node (lf 1504262753647902734) (lf 1044953871208480856) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 2007157) (lf 7969741119849947774998) (lf 2007157) (lf 2007157))) (node (node (lf 11476787339) (lf 1135017065582231619) (lf 11476787339) (lf 11476787339)) (node (lf 101717107859607) (lf 1130512367516958732) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610110881991) (lf 7305649318299359805448) (lf 122610110881991) (lf 122610110881991)) (node (lf 68727329366077) (lf 90168543805476) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 954862087519248530) (lf 116561118625876) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 17114325175) (lf 882790749182656534) (lf 17114325175) (lf 17114325175)) (node (lf 139653010940118) (lf 9003056017858387312648) (lf 139653010940118) (lf 139653010940118)) (node (lf 3506487) (lf 936857579513495600) (lf 3506487) (lf 3506487))) (node (node (lf 1026915284114751620) (lf 123158188621868) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485861384) (lf 129752774836272) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781959) (lf 9076861011850404134926) (lf 16577781959) (lf 16577781959)) (node (lf 3285391) (lf 9076770976141740277840) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 918841537910636588) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664227982) (lf 1144037465016746070) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309199059) (lf 1130537662727225452) (lf 16309199059) (lf 16309199059)) (node (lf 16443547861) (lf 82471962411030) (lf 16443547861) (lf 16443547861))) (node (node (lf 112711552868493) (lf 123159665205334) (lf 112711552868493) (lf 112711552868493)) (node (lf 466997) (lf 1130494775464869902) (lf 466997) (lf 466997)) (node (lf 5973385289) (lf 9002758780282980319240) (lf 5973385289) (lf 5973385289)) (node (lf 1148555360443678942) (lf 9002947946860493013028) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 963870385950048390) (lf 138553498665084) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1728707) (lf 1130494776941264932) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 7305658327697637818380) (lf 1876163) (lf 1876163)) (node (lf 3211591) (lf 7674728341350577111096) (lf 3211591) (lf 3211591))) (node (node (lf 2617548809) (lf 1008906383766503470) (lf 2617548809) (lf 2617548809)) (node (lf 128106595131529) (lf 1044936279022436408) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 7305649324896429572116) (lf 1941613) (lf 1941613)) (lf 3375485))) (node (node (node (lf 1543626759) (lf 105565196410932) (lf 1543626759) (lf 1543626759)) (node (lf 93091568025198314593337380) (lf 882790748243132424) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726246480931749908) (lf 6124958618387998687240) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783927) (lf 8781541974282720559126) (lf 17114783927) (lf 17114783927))) (node (node (lf 783705509597364358) (lf 109961632940104) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 2056383) (lf 1071941932995690510) (lf 2056383) (lf 2056383)) (node (lf 1810643) (lf 828737106817253384) (lf 1810643) (lf 1810643)) (node (lf 3547567) (lf 1107976775717486630) (lf 3547567) (lf 3547567))) (node (node (lf 466953) (lf 963869286773473332) (lf 466953) (lf 466953)) (node (lf 5839069255) (lf 1130504672680280102) (lf 5839069255) (lf 5839069255)) (node (lf 7315693637) (lf 8707908114877520871436) (lf 7315693637) (lf 7315693637)) (node (lf 3244369) (lf 7969930296323065118788) (lf 3244369) (lf 3244369))) (node (node (lf 7046832137) (lf 7379517383576880857140) (lf 7046832137) (lf 7046832137)) (node (lf 59928551710789) (lf 1062957274601717828) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906480301) (lf 7969876226739257507860) (lf 15906480301) (lf 15906480301)) (lf 10470162499))) (node (node (node (lf 1122313) (lf 116561118134339) (lf 1122313) (lf 1122313)) (node (lf 9002839869819446395028) (lf 1107970729612066824) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9002984002601856041108) (lf 6124994647185017716744) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 15638143161) (lf 7674593222366639472676) (lf 15638143161) (lf 15638143161))) (node (node (lf 10134659219) (lf 954858788178526254) (lf 10134659219) (lf 10134659219)) (node (lf 12685058205) (lf 972862741596012564) (lf 12685058205) (lf 12685058205)) (node (lf 8389369941) (lf 9076689871766028861448) (lf 8389369941) (lf 8389369941)) (node (lf 3457321) (lf 9003056034351061729318) (lf 3457321) (lf 3457321))) (node (node (lf 303139) (lf 954875281658249292) (lf 303139) (lf 303139)) (node (lf 57729796874311) (lf 1130537658029604902) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 7305649321597894688782) (lf 7449944167) (lf 7449944167)) (node (lf 3473755) (lf 8560226107782356140102) (lf 3473755) (lf 3473755))) (node (node (lf 59926672416805) (lf 1008918478931460150) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306960629957) (lf 1071965573368102982) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960209) (lf 9076843000750429503508) (lf 16040960209) (lf 16040960209)) (lf 15033983120)))) (node (node (node (node (lf 1335431) (lf 15033720988) (lf 1335431) (lf 1335431)) (node (lf 91276186993368266130636814) (lf 1144031965982212182) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14027432137) (lf 1130537661385048152) (lf 14027432137) (lf 14027432137)) (node (lf 68727329300533) (lf 9076545764274534137878) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1207006482449645572) (lf 123158993141827) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 105015642742935) (lf 1130522263121756172) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 8707601867903835865096) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852565098911132447113276) (lf 8707691955289546227748) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1237015) (lf 139650862809214) (lf 1237015) (lf 1237015)) (node (lf 106115624304824) (lf 936833944711200790) (lf 106115624304824) (lf 106115624304824)) (node (lf 1013431976714764496) (lf 9003074032256896827400) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440955) (lf 1071965570347876400) (lf 3440955) (lf 3440955))) (node (node (lf 3691372583) (lf 9371846803936382615596) (lf 3691372583) (lf 3691372583)) (node (lf 110514274869385) (lf 134150821412912) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621353597059760200) (lf 7231799298206673846292) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3277173) (lf 9076861048134287851600) (lf 3277173) (lf 3277173)))) (node (node (node (lf 10000343173) (lf 819750800632234030) (lf 10000343173) (lf 10000343173)) (node (lf 12282405043) (lf 1130481580922486792) (lf 12282405043) (lf 12282405043)) (node (lf 8929188018558074372242) (lf 6124949611188743929864) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 8560117995003019984918) (lf 2023543) (lf 2023543))) (node (node (lf 6346382602072256233604) (lf 138553498501187) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953526453) (lf 1130504671069667342) (lf 12953526453) (lf 12953526453)) (node (lf 14564384981) (lf 936823494652854280) (lf 14564384981) (lf 14564384981)) (node (lf 9408965512754617893054) (lf 9076770951952484466724) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 5972877333) (lf 105564660269100) (lf 5972877333) (lf 5972877333)) (node (lf 97926090784102505085681668) (lf 882795697320525860) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892547) (lf 972854491231944716) (lf 1892547) (lf 1892547)) (node (lf 3408201) (lf 8560181064089500958776) (lf 3408201) (lf 3408201))) (node (node (lf 7046832167) (lf 7822320302841473335342) (lf 7046832167) (lf 7046832167)) (node (lf 128107668906121) (lf 1071957876786708536) (lf 128107668906121) (lf 128107668906121)) (node (lf 13429720636300764741676) (lf 738671711339446292) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3473789))) (node (node (node (lf 4765048839) (lf 123157382455348) (lf 4765048839) (lf 4765048839)) (node (lf 101716973740181) (lf 936833943771676680) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470319301) (lf 6124985639985762959368) (lf 134704470319301) (lf 134704470319301)) (node (lf 135805995245751) (lf 7969930271034297679894) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 95667109314694) (lf 15033663632) (lf 95667109314694) (lf 95667109314694)) (node (lf 1400987) (lf 738675560972320788) (lf 1400987) (lf 1400987)) (node (lf 1827027) (lf 8560172030501967134728) (lf 1827027) (lf 1827027)) (node (lf 3293453) (lf 8560172046994641551398) (lf 3293453) (lf 3293453))) (node (node (lf 1286299) (lf 109964048957512) (lf 1286299) (lf 1286299)) (node (lf 127008023044231) (lf 1130512369261789222) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906709733) (lf 6051207674188580175886) (lf 15906709733) (lf 15906709733)) (node (lf 3539285) (lf 9002947964452679057476) (lf 3539285) (lf 3539285))) (node (node (lf 3154485291) (lf 954868686199095348) (lf 3154485291) (lf 3154485291)) (node (lf 59929625468997) (lf 1098986071620747332) (lf 59929625468997) (lf 59929625468997)) (node (lf 1957999) (lf 7674737328758622568468) (lf 1957999) (lf 1957999)) (lf 12886237328))) (node (node (node (lf 110510650499205) (lf 117660831973462) (lf 110510650499205) (lf 110510650499205)) (node (lf 31339772698647) (lf 698136016963354636) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 7305586267904576503816) (lf 65426915254343) (lf 65426915254343)) (node (lf 1108019664322756792) (lf 8781397866791225835556) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 7748434236364146507923) (lf 105565197041716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091037) (lf 1062934734143586324) (lf 16980091037) (lf 16980091037)) (node (lf 16980386013) (lf 8707800026287440527368) (lf 16980386013) (lf 16980386013)) (node (lf 3506479) (lf 936849882931986480) (lf 3506479) (lf 3506479))) (node (node (lf 1351843) (lf 123159664885846) (lf 1351843) (lf 1351843)) (node (lf 57729259986953) (lf 101165472088112) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986864231) (lf 8781388847497343172622) (lf 7986864231) (lf 7986864231)) (node (lf 3514795) (lf 9076734941847163109446) (lf 3514795) (lf 3514795))) (node (node (lf 90673421238059478307651596) (lf 918844288031883336) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707800064226900869260) (lf 138001997889606) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15973843176) (lf 6789140491931134230550) (lf 15973843176) (lf 15973843176)) (lf 94568469520428)))) (node (node (node (node (lf 1597579) (lf 138548935098435) (lf 1597579) (lf 1597579)) (node (lf 131403384971431) (lf 1008918480139419720) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027432081) (lf 1130534363923857512) (lf 14027432081) (lf 14027432081)) (node (lf 13724904574675183108148) (lf 891795194289455126) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 95117487743115) (lf 1144026463994478659) (lf 95117487743115) (lf 95117487743115)) (node (lf 9076653869361651925142) (lf 1130533258238197772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 747672308155727880) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1139548161054572732) (lf 8560172045895129923620) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 5838921751) (lf 1135017066924834888) (lf 5838921751) (lf 5838921751)) (node (lf 12953551032) (lf 1044920335768289302) (lf 12953551032) (lf 12953551032)) (node (lf 123709823844560) (lf 7969660049559096819724) (lf 123709823844560) (lf 123709823844560)) (node (lf 3350935) (lf 1071975465952673840) (lf 3350935) (lf 3350935))) (node (node (lf 127005875364007) (lf 9371864818334892130348) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107668906183) (lf 10402922544) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908965) (lf 8559964871516177481748) (lf 1908965) (lf 1908965)) (node (lf 3228023) (lf 9076861061328427384936) (lf 3228023) (lf 3228023)))) (node (node (node (lf 11074117765) (lf 918841538044854318) (lf 11074117765) (lf 11074117765)) (node (lf 16308953267) (lf 1130485978969063432) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610181) (lf 7969624018563054534664) (lf 64327403610181) (lf 64327403610181)) (node (lf 13798732086116386390102) (lf 7674728322658879438870) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 7527046286980775231620) (lf 139653010710654) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1564861) (lf 891797947900542990) (lf 1564861) (lf 1564861)) (node (lf 15101272277) (lf 74775381016584) (lf 15101272277) (lf 15101272277)) (node (lf 3187075) (lf 9076843009546522525732) (lf 3187075) (lf 3187075))) (node (node (lf 5972877321) (lf 963864888726962220) (lf 5972877321) (lf 5972877321)) (node (lf 112713432342661) (lf 1044925283906158628) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 7969876222341210996748) (lf 1925283) (lf 1925283)) (node (lf 3440973) (lf 9076861034940148318264) (lf 3440973) (lf 3440973))) (node (node (lf 3825606693) (lf 7822338317239982850094) (lf 3825606693) (lf 3825606693)) (node (lf 8560262138234951729288) (lf 891820488761327684) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726093) (lf 972858889278455828) (lf 15906726093) (lf 15906726093)) (lf 3408255))) (node (node (node (lf 13355786375) (lf 123157517459510) (lf 13355786375) (lf 13355786375)) (node (lf 101716973625493) (lf 1044920334828765192) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307415701) (lf 7305577260705321746440) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577896665) (lf 9002983967960930648086) (lf 16577896665) (lf 16577896665))) (node (node (lf 114908697043081) (lf 900814493138354220) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094074925) (lf 828747553519894548) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 9076680864566774104072) (lf 1728715) (lf 1728715)) (node (lf 3440927) (lf 8707755006783841157158) (lf 3440927) (lf 3440927))) (node (node (lf 121506572181645) (lf 15033958556) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466154191170060422) (lf 1130522264866586662) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443613413) (lf 7674521152677973508110) (lf 16443613413) (lf 16443613413)) (node (lf 3473751) (lf 8707836088069808390212) (lf 3473751) (lf 3473751))) (node (node (lf 11611234443) (lf 1008916279773954100) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 936857584546742342) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718443) (lf 9076689878363098628116) (lf 17114718443) (lf 17114718443)) (lf 109960827043907))) (node (node (node (lf 109960357789828) (lf 15033983168) (lf 109960357789828) (lf 109960357789828)) (node (lf 93694038668630720082395158) (lf 747682759690207244) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426781003799) (lf 8707538817509052563464) (lf 65426781003799) (lf 65426781003799)) (node (lf 1024123) (lf 891802890870849572) (lf 1024123) (lf 1024123))) (node (node (lf 5704687637) (lf 1135006071808557108) (lf 5704687637) (lf 5704687637)) (node (lf 8523341879) (lf 738675561106538518) (lf 8523341879) (lf 8523341879)) (node (lf 14832803997) (lf 936823497874341896) (lf 14832803997) (lf 14832803997)) (node (lf 3424565) (lf 1071957873766367280) (lf 3424565) (lf 3424565))) (node (node (lf 1351717) (lf 7527055302971760164908) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 108862053597232) (lf 57730333745221) (lf 57730333745221)) (node (lf 6912794663) (lf 828740400520232974) (lf 6912794663) (lf 6912794663)) (node (lf 3178857) (lf 9076770970644182138950) (lf 3178857) (lf 3178857))) (node (node (lf 846771849111306380) (lf 1135017070146060360) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449747527) (lf 1062963871671484496) (lf 7449747527) (lf 7449747527)) (node (lf 15839592656) (lf 7969732112650693017622) (lf 15839592656) (lf 15839592656)) (lf 12886237340))))) (node (node (node (node (node (lf 1106053) (lf 112160655638595) (lf 1106053) (lf 1106053)) (node (lf 1062952877763625100) (lf 1144026468424073292) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1504262754050588742) (lf 1130537660848177232) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 16443662515) (lf 6789149499130388987926) (lf 16443662515) (lf 16443662515))) (node (node (lf 9597722763) (lf 918844288233209928) (lf 9597722763) (lf 9597722763)) (node (lf 105015777091751) (lf 882790748511567884) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104419557713690646) (lf 738665108900970504) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2056427) (lf 1071946878650023972) (lf 2056427) (lf 2056427))) (node (node (lf 117110136348821) (lf 123157517303862) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953575599) (lf 137998776008726) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 9076770936559321677832) (lf 15101321431) (lf 15101321431)) (node (lf 3408183) (lf 1044942872669356080) (lf 3408183) (lf 3408183))) (node (node (lf 125906229436549) (lf 1008906383632285740) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874249) (lf 138003205521456) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 8707754993589701623822) (lf 16577847527) (lf 16577847527)) (node (lf 3244397) (lf 9076861042636729712710) (lf 3244397) (lf 3244397)))) (node (node (node (lf 872488965) (lf 107215270019116) (lf 872488965) (lf 872488965)) (node (lf 1071961176664260774) (lf 1144037464077221960) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839167571) (lf 1071986464089030764) (lf 5839167571) (lf 5839167571)) (node (lf 16980549861) (lf 1071939182068629526) (lf 16980549861) (lf 16980549861))) (node (node (lf 95117487743109) (lf 1135023667417153620) (lf 95117487743109) (lf 95117487743109)) (node (lf 3825655861) (lf 1130485979371716622) (lf 3825655861) (lf 3825655861)) (node (lf 48934106603593) (lf 8560036922513145774088) (lf 48934106603593) (lf 48934106603593)) (node (lf 14093889002893577470014) (lf 9076689887159191650340) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 117659959222418) (lf 1135023663994601556) (lf 117659959222418) (lf 117659959222418)) (node (lf 1614019) (lf 1130537656955863062) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 8560027917512914272268) (lf 1892581) (lf 1892581)) (node (lf 3260741) (lf 1108013059601662000) (lf 3260741) (lf 3260741))) (node (node (lf 8486322024707295297670) (lf 1008905284254859310) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455598217) (lf 936849887965347896) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726059) (lf 675621316556144660) (lf 15906726059) (lf 15906726059)) (lf 3449251))) (node (node (node (lf 7231862348606289805445) (lf 123158389964846) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 64325255864341) (lf 137997836484616) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762089264516544363790356) (lf 630578723212591112) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880247) (lf 7969885235038023893014) (lf 16577880247) (lf 16577880247))) (node (node (lf 385039) (lf 98966516662324) (lf 385039) (lf 385039)) (node (lf 1564851) (lf 1130531059349127182) (lf 1564851) (lf 1564851)) (node (lf 680011) (lf 8560117987306438590472) (lf 680011) (lf 680011)) (node (lf 3350935) (lf 972868784883105830) (lf 3350935) (lf 3350935))) (node (node (lf 3825377289) (lf 123156980531246) (lf 3825377289) (lf 3825377289)) (node (lf 8412670170696942895236) (lf 91269867372582) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 9002902897670079692812) (lf 7852597349) (lf 7852597349)) (node (lf 3440975) (lf 9002902928456405270596) (lf 3440975) (lf 3440975))) (node (node (lf 7046733833) (lf 1135030263077634094) (lf 7046733833) (lf 7046733833)) (node (lf 13758980235) (lf 1130522266879852612) (lf 13758980235) (lf 13758980235)) (node (lf 15906676909) (lf 8707691946493453205524) (lf 15906676909) (lf 15906676909)) (lf 3211649))) (node (node (node (lf 13355901063) (lf 112163071557699) (lf 13355901063) (lf 13355901063)) (node (lf 6936804533563976614036) (lf 1130534357481406472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834406084) (lf 8781316786604770230280) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443580633) (lf 747687701318516772) (lf 16443580633) (lf 16443580633))) (node (node (lf 114358941237384) (lf 819750799357165614) (lf 114358941237384) (lf 114358941237384)) (node (lf 12953559197) (lf 1130512368053829652) (lf 12953559197) (lf 12953559197)) (node (lf 9224371956932425629850) (lf 8707754990291166740488) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3326245) (lf 8560262118987189125158) (lf 3326245) (lf 3326245))) (node (node (lf 8117414155484147122316) (lf 123158725361736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259987013) (lf 1071947981182058534) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 738668407435853838) (lf 15369543845) (lf 15369543845)) (node (lf 3359067) (lf 8781713136357328388164) (lf 3359067) (lf 3359067))) (node (node (lf 1417261) (lf 123158188703798) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 1130531063107223622) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773452463) (lf 9076734914359372414996) (lf 140203773452463) (lf 140203773452463)) (lf 117657408553027)))) (node (node (node (node (lf 1597573) (lf 116561320050772) (lf 1597573) (lf 1597573)) (node (lf 61026184060967) (lf 1144030866470584404) (lf 61026184060967) (lf 61026184060967)) (node (lf 1712209) (lf 1130531064315183192) (lf 1712209) (lf 1712209)) (node (lf 68727329415253) (lf 8707610882799672016918) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7453250302387237781643) (lf 1144024264971190339) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802102669479) (lf 936833944040112140) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 7674584199774221926408) (lf 135804250415303) (lf 135804250415303)) (node (lf 114852675792889672658419804) (lf 7305739405685070168100) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 954862087049461892) (lf 117660630253654) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 17114325167) (lf 1130511268676403222) (lf 17114325167) (lf 17114325167)) (node (lf 123710025179345) (lf 9076842994153359736840) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522871) (lf 972886377069330480) (lf 3522871) (lf 3522871))) (node (node (lf 1026919682161262724) (lf 7527172396562072010796) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912455614661) (lf 138004547862576) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 6051207677487115059220) (lf 16577781927) (lf 16577781927)) (node (lf 3482023) (lf 8707908152260916215888) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 123156846370860) (lf 4630683653) (lf 4630683653)) (node (lf 8781505959233624260750) (lf 1144052858850623612) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916691) (lf 1108015261108060268) (lf 14295916691) (lf 14295916691)) (node (lf 16443547829) (lf 7231952421693516349462) (lf 16443547829) (lf 16443547829))) (node (node (lf 95118293049477) (lf 1135024762163740739) (lf 95118293049477) (lf 95118293049477)) (node (lf 106115288719541) (lf 85221681004558) (lf 106115288719541) (lf 106115288719541)) (node (lf 1549287205854937160) (lf 828737101985349640) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1148555360443678910) (lf 9076734923155465437220) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 188437) (lf 783720903631814700) (lf 188437) (lf 188437)) (node (lf 1613893) (lf 90170355744804) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 8707610877302113878028) (lf 1876131) (lf 1876131)) (node (lf 3227975) (lf 8560172056890246201400) (lf 3227975) (lf 3227975))) (node (node (lf 7046750245) (lf 9371765740242601426990) (lf 7046750245) (lf 7046750245)) (node (lf 128107668971721) (lf 1130531062167699512) (lf 128107668971721) (lf 128107668971721)) (node (lf 68726792478797) (lf 7674584206371291693076) (lf 68726792478797) (lf 68726792478797)) (lf 3391869))) (node (node (node (lf 4764852231) (lf 900818892459933748) (lf 4764852231) (lf 4764852231)) (node (lf 93091568025198314593337364) (lf 1130511267736879112) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400518164) (lf 639585917098639368) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577781975) (lf 9002902903167637831702) (lf 16577781975) (lf 16577781975))) (node (node (lf 79174434898054) (lf 112160656195660) (lf 79174434898054) (lf 79174434898054)) (node (lf 1466539) (lf 1130534357884059662) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 7305793433487435923464) (lf 1810635) (lf 1810635)) (node (lf 3178765) (lf 8560118003799113007142) (lf 3178765) (lf 3178765))) (node (node (lf 729097) (lf 123157383184436) (lf 729097) (lf 729097)) (node (lf 98531217821732469624815622) (lf 882796796832153638) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 9003056020057410568204) (lf 7852564549) (lf 7852564549)) (node (lf 3375445) (lf 8560226106682844512324) (lf 3375445) (lf 3375445))) (node (node (lf 7046897673) (lf 7527091336166825705524) (lf 7046897673) (lf 7046897673)) (node (lf 59928820162629) (lf 1130533261996294212) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590573) (lf 8560172037099036901396) (lf 139104127590573) (lf 139104127590573)) (lf 13087506576))) (node (node (node (lf 4899020805) (lf 116561320345684) (lf 4899020805) (lf 4899020805)) (node (lf 9002857884217955877012) (lf 1130538755527983112) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002017000365523092) (lf 675614714117668872) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135256306680024) (lf 7969741127546529169444) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 14161191059) (lf 963865987433283630) (lf 14161191059) (lf 14161191059)) (node (lf 16980091061) (lf 1130522263658627092) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 891787501600555016) (lf 8389369933) (lf 8389369933)) (node (lf 3440941) (lf 9076843010646034153510) (lf 3440941) (lf 3440941))) (node (node (lf 319523) (lf 123158993797196) (lf 319523) (lf 319523)) (node (lf 44535120453641) (lf 1107976778201088038) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 7674584203072756809742) (lf 7986815079) (lf 7986815079)) (node (lf 3490139) (lf 8707800060372300988486) (lf 3490139) (lf 3490139))) (node (node (lf 59926672416781) (lf 1008923976489680950) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886822541) (lf 1130534361642156102) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040927441) (lf 9076861015148939018260) (lf 16040927441) (lf 16040927441)) (lf 138548129792067)))) (node (node (node (node (lf 1597575) (lf 15033663555) (lf 1597575) (lf 1597575)) (node (lf 91277957943850287122169894) (lf 138553499058300) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724066449) (lf 1062977065811017832) (lf 114912724066449) (lf 114912724066449)) (node (lf 68727329169461) (lf 747680010105831446) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9887797121270128132100) (lf 123158994116684) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 135801968320663) (lf 1044920335097200652) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068487) (lf 9002749773083725561864) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664527037) (lf 7305793448880598712356) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 450583) (lf 918844284810657864) (lf 450583) (lf 450583)) (node (lf 106115624304824) (lf 1130517865746268182) (lf 106115624304824) (lf 106115624304824)) (node (lf 123709958095064) (lf 9076861008551869251592) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473723) (lf 972891874627551280) (lf 3473723) (lf 3473723))) (node (node (lf 3691307015) (lf 7822338316140471222316) (lf 3691307015) (lf 3691307015)) (node (lf 119311039013063) (lf 138005084799024) (lf 119311039013063) (lf 119311039013063)) (node (lf 1908967) (lf 7305586274501646270484) (lf 1908967) (lf 1908967)) (node (lf 3309941) (lf 8707908156658962727000) (lf 3309941) (lf 3309941)))) (node (node (node (lf 11074084997) (lf 900815593925050414) (lf 11074084997) (lf 11074084997)) (node (lf 12148170899) (lf 698139315229851656) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 630578717843881992) (lf 1744981) (lf 1744981)) (node (lf 69826975260759) (lf 8781478923887937257494) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 7526974222789667537028) (lf 138553499082876) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105565532897460) (lf 882790748645785614) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709622509769) (lf 972852292208689160) (lf 123709622509769) (lf 123709622509769)) (node (lf 25770860670) (lf 8707908128071660404772) (lf 25770860670) (lf 25770860670))) (node (node (lf 188425) (lf 900814493943660588) (lf 188425) (lf 188425)) (node (lf 97926681079912863791333380) (lf 891802896575283236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 1044912086343614476) (lf 1892515) (lf 1892515)) (node (lf 3424585) (lf 891813889879621688) (lf 3424585) (lf 3424585))) (node (node (lf 3825524745) (lf 7896107279136445759534) (lf 3825524745) (lf 3825524745)) (node (lf 8560262142083443769540) (lf 1130534360702631992) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13429788191944845393964) (lf 747678905225494548) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3539325))) (node (node (node (lf 9597689991) (lf 1135006073083625524) (lf 9597689991) (lf 9597689991)) (node (lf 99517816152213) (lf 1130517864806744072) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 666607514862911496) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310192311) (lf 8560226081394077073430) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 79724190736521) (lf 138548935262332) (lf 79724190736521) (lf 79724190736521)) (node (lf 2056363) (lf 747682760227078164) (lf 2056363) (lf 2056363)) (node (lf 1827019) (lf 8707745983091911983112) (lf 1827019) (lf 1827019)) (node (lf 3424537) (lf 8707745999584586399782) (lf 3424537) (lf 3424537))) (node (node (lf 1269907) (lf 112163072213068) (lf 1269907) (lf 1269907)) (node (lf 1035945575462789314) (lf 936839992360697894) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443580645) (lf 6124994650483552600078) (lf 16443580645) (lf 16443580645)) (node (lf 3359063) (lf 9076734940747651481668) (lf 3359063) (lf 3359063))) (node (node (lf 3020251147) (lf 963875885453852724) (lf 3020251147) (lf 3020251147)) (node (lf 59928551661581) (lf 1130537660042870852) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523735147) (lf 8560181044298291658772) (lf 8523735147) (lf 8523735147)) (lf 12886081603))) (node (node (node (lf 79174032212100) (lf 15033958435) (lf 79174032212100) (lf 79174032212100)) (node (lf 65424767508519) (lf 1130481581190922252) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 7674521149379438624776) (lf 48934106488855) (lf 48934106488855)) (node (lf 135255501242552) (lf 9002758795676143108132) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 1220629) (lf 900818891184865332) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 1071941933398343700) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 8781587002582412951560) (lf 15101304989) (lf 15101304989)) (node (lf 3522863) (lf 972878680487821360) (lf 3522863) (lf 3522863))) (node (node (lf 1368227) (lf 138553498763388) (lf 1368227) (lf 1368227)) (node (lf 48933703852101) (lf 138001057775664) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927751) (lf 9076536752677232869390) (lf 7449927751) (lf 7449927751)) (node (lf 3162467) (lf 936857582734803014) (lf 3162467) (lf 3162467))) (node (node (lf 95119232770189) (lf 954873085050912840) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 1130522267685158992) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130857723298000) (lf 7231862349700968775702) (lf 130857723298000) (lf 130857723298000)) (lf 107213927710764)))) (node (node (node (node (lf 1335443) (lf 139648446742595) (lf 1335443) (lf 1335443)) (node (lf 131404458746023) (lf 9371864833728054919240) (lf 131404458746023) (lf 131404458746023)) (node (lf 15101206729) (lf 1099005862830047336) (lf 15101206729) (lf 15101206729)) (node (lf 16980549875) (lf 936831191234248726) (lf 16980549875) (lf 16980549875))) (node (node (lf 112709673787531) (lf 963886874261880899) (lf 112709673787531) (lf 112709673787531)) (node (lf 9076626847213796245654) (lf 1071941932861472780) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 6789149491433807593480) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1139548160517701820) (lf 7674737337554715590692) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 118209782145171) (lf 1144024266179592264) (lf 118209782145171) (lf 118209782145171)) (node (lf 565315) (lf 1130531059885998102) (lf 565315) (lf 565315)) (node (lf 843877) (lf 6125057699778824273932) (lf 843877) (lf 843877)) (node (lf 3547567) (lf 1098997064119550000) (lf 3547567) (lf 3547567))) (node (node (lf 819750800901554310) (lf 1008923975818592300) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502125705) (lf 882806692436803640) (lf 119310502125705) (lf 119310502125705)) (node (lf 1908937) (lf 8707538824106122330132) (lf 1908937) (lf 1908937)) (node (lf 3252619) (lf 9076870070726705397868) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221601413) (lf 954858784151855150) (lf 13221601413) (lf 13221601413)) (node (lf 16308920467) (lf 738675560167014408) (lf 16308920467) (lf 16308920467)) (node (lf 48933972254741) (lf 8559919828922833928200) (lf 48933972254741) (lf 48933972254741)) (node (lf 13798732086116386390070) (lf 8560172038198548529174) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 7527046286980976582788) (lf 1144052852273938499) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1548467) (lf 1130512367651176462) (lf 1548467) (lf 1548467)) (node (lf 14564368585) (lf 7231952413996934955016) (lf 14564368585) (lf 14564368585)) (node (lf 3195139) (lf 9076861023945032040484) (lf 3195139) (lf 3195139))) (node (node (lf 5973155863) (lf 123156846313516) (lf 5973155863) (lf 5973155863)) (node (lf 125908377247941) (lf 1130531060825522212) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 8560172032700990390284) (lf 1990819) (lf 1990819)) (node (lf 3457357) (lf 7674737355146901635140) (lf 3457357) (lf 3457357))) (node (node (lf 3288637449) (lf 7896125293534955274286) (lf 3288637449) (lf 3288637449)) (node (lf 8560262142083443769480) (lf 1130512371275055172) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726061) (lf 81372450783252) (lf 15906726061) (lf 15906726061)) (lf 3441023))) (node (node (node (lf 10134610055) (lf 123158390030390) (lf 10134610055) (lf 10134610055)) (node (lf 134702591025317) (lf 1130531058946473992) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771093) (lf 7674512142180183867400) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577896633) (lf 9076770944255903072278) (lf 16577896633) (lf 16577896633))) (node (node (lf 79724123619464) (lf 918828891647868972) (lf 79724123619464) (lf 79724123619464)) (node (lf 8389107765) (lf 1130504671472320532) (lf 8389107765) (lf 8389107765)) (node (lf 2056403) (lf 882780302345797640) (lf 2056403) (lf 2056403)) (node (lf 3473695) (lf 9076689888258703278118) (lf 3473695) (lf 3473695))) (node (node (lf 846763051944411276) (lf 138551351279740) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1035945575395639430) (lf 1044926383417786406) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676933) (lf 7969669057857863204878) (lf 15906676933) (lf 15906676933)) (node (lf 3490135) (lf 9076770969544670511172) (lf 3490135) (lf 3490135))) (node (node (lf 15772000427) (lf 1008923976355463220) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939107644646129676) (lf 1130517868967493702) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943791) (lf 891794098670321684) (lf 16040943791) (lf 16040943791)) (lf 112159850332227))) (node (node (node (lf 109960827576454) (lf 138551351337084) (lf 109960827576454) (lf 109960827576454)) (node (lf 93696104730989123407855654) (lf 1130494775330652172) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426780905495) (lf 8781325793804024987656) (lf 65426780905495) (lf 65426780905495)) (node (lf 1040507) (lf 936838887815643172) (lf 1040507) (lf 1040507))) (node (node (lf 99516339626131) (lf 105565331259446) (lf 99516339626131) (lf 99516339626131)) (node (lf 516143) (lf 1130493676490096662) (lf 516143) (lf 516143)) (node (lf 16980353229) (lf 8560262102494514708488) (lf 16980353229) (lf 16980353229)) (node (lf 3473717) (lf 1107986671322202160) (lf 3473717) (lf 3473717))) (node (node (lf 3557138469) (lf 1008901985585709100) (lf 3557138469) (lf 3557138469)) (node (lf 48933166948361) (lf 138001997414448) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040927463) (lf 891790796242944014) (lf 16040927463) (lf 16040927463)) (node (lf 3211625) (lf 972886379753832518) (lf 3211625) (lf 3211625))) (node (node (lf 1062952877763674276) (lf 1144024269400817736) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5436399631) (lf 1130533262801600592) (lf 5436399631) (lf 5436399631)) (node (lf 1990771) (lf 8560027923010472411158) (lf 1990771) (lf 1990771)) (lf 12886179907))))) (node (node (node (node (node (lf 1138821) (lf 112163273539660) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 963886881375436884) (lf 1433647) (lf 1433647)) (node (lf 1504246260973486094) (lf 1130538760359821392) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 16577880275) (lf 7305658333195195957270) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476770955) (lf 963880277192015939) (lf 11476770955) (lf 11476770955)) (node (lf 105015777091735) (lf 1130511268005314572) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311441748167) (lf 6789140484234552836104) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 1098968476816900132) (lf 2072701) (lf 2072701))) (node (node (lf 810733704834072708) (lf 109964048859208) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 17114341567) (lf 828747553654112278) (lf 17114341567) (lf 17114341567)) (node (lf 17114603743) (lf 972852294893371400) (lf 17114603743) (lf 17114603743)) (node (lf 3424567) (lf 1062957271447273520) (lf 3424567) (lf 3424567))) (node (node (lf 810742502000967812) (lf 900825490133680172) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57730333745161) (lf 127553751547952) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911047) (lf 8781623034677966864398) (lf 16040911047) (lf 16040911047)) (node (lf 3309933) (lf 8560262142076933308496) (lf 3309933) (lf 3309933)))) (node (node (node (lf 4630585349) (lf 918828887084204067) (lf 4630585349) (lf 4630585349)) (node (lf 1071952929991475342) (lf 9298113888429124780108) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5704933395) (lf 1130534364192292972) (lf 5704933395) (lf 5704933395)) (node (lf 16980549845) (lf 1098960780235505686) (lf 16980549845) (lf 16980549845))) (node (node (lf 95118293082253) (lf 1144030862041055299) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825655861) (lf 738675560569667598) (lf 3825655861) (lf 3825655861)) (node (lf 5973401685) (lf 8707610875103090622472) (lf 5973401685) (lf 5973401685)) (node (lf 14093889002893577404478) (lf 7969930278730879074340) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 963870385950048390) (lf 1144030863249358932) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1630403) (lf 1130538756467507222) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 747674507178983436) (lf 1925349) (lf 1925349)) (node (lf 3293509) (lf 1108015258624950320) (lf 3293509) (lf 3293509))) (node (node (lf 3288653861) (lf 7379517380278345973806) (lf 3288653861) (lf 3288653861)) (node (lf 128107668906181) (lf 1130517868027969592) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943819) (lf 6125057704176870785044) (lf 16040943819) (lf 16040943819)) (lf 3187075))) (node (node (node (lf 1105927) (lf 1144009971319988270) (lf 1105927) (lf 1105927)) (node (lf 64324987297813) (lf 828747552714588168) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632852) (lf 5534662808028219293704) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783975) (lf 8560181045397803286550) (lf 17114783975) (lf 17114783975))) (node (node (lf 96216999387275) (lf 100066028290102) (lf 96216999387275) (lf 96216999387275)) (node (lf 1564843) (lf 1062934733740933134) (lf 1564843) (lf 1564843)) (node (lf 1558312547454173258) (lf 8707691939896383438856) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 3449251) (lf 1044926379994775590) (lf 3449251) (lf 3449251))) (node (node (lf 5972860937) (lf 105565197140020) (lf 5972860937) (lf 5972860937)) (node (lf 8412670172895966150788) (lf 137999849750566) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 891789700623810572) (lf 7047258181) (lf 7047258181)) (node (lf 3457359) (lf 9076689904751377694788) (lf 3457359) (lf 3457359))) (node (node (lf 3825606665) (lf 1144037462332391470) (lf 3825606665) (lf 3825606665)) (node (lf 1053954476615417994) (lf 1044942876092203076) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16980484301) (lf 7305793440084505690132) (lf 16980484301) (lf 16980484301)) (lf 3244417))) (node (node (node (lf 13356032135) (lf 112163273834572) (lf 13356032135) (lf 13356032135)) (node (lf 9002857885867424759972) (lf 1098963530357309448) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8117540287063797563540) (lf 9002677715489687502856) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443580601) (lf 6789149506826970382372) (lf 16443580601) (lf 16443580601))) (node (node (lf 114358941221000) (lf 105564794388526) (lf 114358941221000) (lf 114358941221000)) (node (lf 16980123837) (lf 936833944576983060) (lf 16980123837) (lf 16980123837)) (node (lf 1810525) (lf 8781541966586139164680) (lf 1810525) (lf 1810525)) (node (lf 3260711) (lf 8781623047872106397734) (lf 3260711) (lf 3260711))) (node (node (lf 188431) (lf 1135017067730141256) (lf 188431) (lf 188431)) (node (lf 40136939708425) (lf 1130534359494672422) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074085041038983332) (lf 6789140487533087719438) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391835) (lf 9076861041537218084932) (lf 3391835) (lf 3391835))) (node (node (lf 26941055131685) (lf 7896107283534492270646) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 1062958374113345606) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144045712696983726) (lf 8560262109091584475156) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 117660831580246)))) (node (node (node (node (lf 1138823) (lf 117658684194902) (lf 1138823) (lf 1138823)) (node (lf 61026184060943) (lf 123159665180758) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436448841) (lf 1062968269717995608) (lf 5436448841) (lf 5436448841)) (node (lf 68727329415221) (lf 8781397859094644441110) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1155085) (lf 963882481382768716) (lf 1155085) (lf 1155085)) (node (lf 135802102669463) (lf 1130517865075179532) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 7969732104954111623176) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792889672658288700) (lf 7674674287159932289060) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7822230220957683957892) (lf 15033958544) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1144019871287656622) (lf 891797948437413910) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 123709890961617) (lf 1044909888931430408) (lf 123709890961617) (lf 123709890961617)) (node (lf 3359035) (lf 1044943972181000240) (lf 3359035) (lf 3359035))) (node (node (lf 8412526040113556504708) (lf 7896107278036934131756) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119310502125765) (lf 130852286480432) (lf 119310502125765) (lf 119310502125765)) (node (lf 15503777959) (lf 675621311187435540) (lf 15503777959) (lf 15503777959)) (node (lf 3178869) (lf 9076843033735778336848) (lf 3178869) (lf 3178869)))) (node (node (node (lf 4630814725) (lf 123156845584428) (lf 4630814725) (lf 4630814725)) (node (lf 3288719405) (lf 698134917183275016) (lf 3288719405) (lf 3288719405)) (node (lf 16309215443) (lf 1130538762238869612) (lf 16309215443) (lf 16309215443)) (node (lf 16443416757) (lf 7305739397988488773654) (lf 16443416757) (lf 16443416757))) (node (node (lf 112710479093893) (lf 1144031961552699459) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416639157) (lf 137998239137806) (lf 12416639157) (lf 12416639157)) (node (lf 123709622509781) (lf 882780298319101960) (lf 123709622509781) (lf 123709622509781)) (node (lf 1148555360443547838) (lf 8560262117887677497380) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1543675913) (lf 810742501396086828) (lf 1543675913) (lf 1543675913)) (node (lf 46734412161093) (lf 137999715532836) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 882782497342357516) (lf 1925351) (lf 1925351)) (node (lf 3260743) (lf 882806690624864312) (lf 3260743) (lf 3260743))) (node (node (lf 3825606695) (lf 123158188638254) (lf 3825606695) (lf 3825606695)) (node (lf 119311039013001) (lf 1062950677531951160) (lf 119311039013001) (lf 119311039013001)) (node (lf 68726792233005) (lf 8560027921910960783380) (lf 68726792233005) (lf 68726792233005)) (lf 3416479))) (node (node (node (lf 2617434119) (lf 954862082686738484) (lf 2617434119) (lf 2617434119)) (node (lf 93091568025198314593222676) (lf 891797947497889800) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311307530437) (lf 5534689829625983565832) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781943) (lf 9076689879462610255894) (lf 16577781943) (lf 16577781943))) (node (node (lf 95667176464522) (lf 116558702706772) (lf 95667176464522) (lf 95667176464522)) (node (lf 1466523) (lf 1130538755930636302) (lf 1466523) (lf 1466523)) (node (lf 2056413) (lf 7674728314962298044424) (lf 2056413) (lf 2056413)) (node (lf 3195149) (lf 7305793449980110340134) (lf 3195149) (lf 3195149))) (node (node (lf 729145) (lf 900819991501799478) (lf 729145) (lf 729145)) (node (lf 127008023060679) (lf 1130511269750145062) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564517) (lf 1044912087954685964) (lf 7852564517) (lf 7852564517)) (node (lf 3391829) (lf 8707800059272789360708) (lf 3391829) (lf 3391829))) (node (node (lf 10920940896786848202760) (lf 1008906384169156660) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 44535388872717) (lf 1071964473856475204) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127393965) (lf 9002893894868871446548) (lf 139104127393965) (lf 139104127393965)) (lf 95668451541038))) (node (node (node (lf 598025) (lf 117660630409302) (lf 598025) (lf 598025)) (node (lf 9002857885867424645268) (lf 85221279006728) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834291348) (lf 6789077433839769534472) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 135256306679992) (lf 8560036937906308562980) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 12013723795) (lf 123156980432942) (lf 12013723795) (lf 12013723795)) (node (lf 12684992669) (lf 1044920335634071572) (lf 12684992669) (lf 12684992669)) (node (lf 15101305045) (lf 7969930263337716285448) (lf 15101305045) (lf 15101305045)) (node (lf 3457325) (lf 9076861025044543668262) (lf 3457325) (lf 3457325))) (node (node (lf 352291) (lf 963886878959517780) (lf 352291) (lf 352291)) (node (lf 57730333745223) (lf 1130538757541249062) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 7969732108252646506510) (lf 7047274567) (lf 7047274567)) (node (lf 3539291) (lf 8781587036667273412678) (lf 3539291) (lf 3539291))) (node (node (lf 59926403915789) (lf 1135030263614505014) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132676) (lf 1130537660177088582) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906709713) (lf 6125057705276382412822) (lf 15906709713) (lf 15906709713)) (lf 139647641436227)))) (node (node (node (node (lf 1204363) (lf 15033983132) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122169870) (lf 139653010686078) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101206733) (lf 1130533264412213352) (lf 15101206733) (lf 15101206733)) (node (lf 13724936101522781798484) (lf 828744798566744086) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1207006484530044932) (lf 1135019264605519939) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 7010591510958326464662) (lf 1130531059214909452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 9076536749378697986056) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1139548161054703836) (lf 7674728330355460833316) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 712727) (lf 963880281084444744) (lf 712727) (lf 712727)) (node (lf 12953567420) (lf 972862741730230294) (lf 12953567420) (lf 12953567420)) (node (lf 123709958095056) (lf 1062924287440945160) (lf 123709958095056) (lf 123709958095056)) (node (lf 3506491) (lf 1044949469739221040) (lf 3506491) (lf 3506491))) (node (node (lf 88859811120685952352403462) (lf 7896125292435443646508) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107132035271) (lf 135250333057072) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257865) (lf 7674521155976508391444) (lf 15638257865) (lf 15638257865)) (node (lf 3162487) (lf 9076843038133824847960) (lf 3162487) (lf 3162487)))) (node (node (node (lf 13221568645) (lf 918829992434565166) (lf 13221568645) (lf 13221568645)) (node (lf 16308936883) (lf 1130484879457419272) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610195) (lf 7231754255613330292744) (lf 64327403610195) (lf 64327403610195)) (node (lf 69826975162423) (lf 9076626829067826954262) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 7527046280383705464964) (lf 139653010448510) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 417835) (lf 882783600545136654) (lf 417835) (lf 417835)) (node (lf 15101272279) (lf 1044909887320358920) (lf 15101272279) (lf 15101272279)) (node (lf 25770860668) (lf 8781695104366632828964) (lf 25770860668) (lf 25770860668))) (node (node (lf 466967) (lf 918828892453175340) (lf 466967) (lf 466967)) (node (lf 97926681115941660810297348) (lf 1130512369127571492) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 8560117989505461846028) (lf 1990891) (lf 1990891)) (node (lf 3375437) (lf 8560226100085774745656) (lf 3375437) (lf 3375437))) (node (node (lf 7046897703) (lf 1008916279371300910) (lf 7046897703) (lf 7046897703)) (node (lf 7969930299079227113608) (lf 1130537659237564472) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13429788191944442740780) (lf 9002758786880050085908) (lf 13429788191944442740780) (lf 13429788191944442740780)) (lf 3359103))) (node (node (node (lf 10134560903) (lf 105565331415094) (lf 10134560903) (lf 10134560903)) (node (lf 103916265447589) (lf 972862740790706184) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510599237781) (lf 6789068426640514777096) (lf 121510599237781) (lf 121510599237781)) (node (lf 9372058511608756486326) (lf 9076734915458884042774) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 114908697059469) (lf 139648446890110) (lf 114908697059469) (lf 114908697059469)) (node (lf 2056347) (lf 85222083657748) (lf 2056347) (lf 2056347)) (node (lf 2056415) (lf 8781532959386884407304) (lf 2056415) (lf 2056415)) (node (lf 3359007) (lf 7969885243834116915238) (lf 3359007) (lf 3359007))) (node (node (lf 1269899) (lf 116561118724180) (lf 1269899) (lf 1269899)) (node (lf 963880284776317062) (lf 1130517866820010022) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241477) (lf 675618012652552206) (lf 15638241477) (lf 15638241477)) (node (lf 3408215) (lf 936856483223175236) (lf 3408215) (lf 3408215))) (node (node (lf 7181017131) (lf 123158188687412) (lf 7181017131) (lf 7181017131)) (node (lf 100344827939109294114947140) (lf 1130538759554515012) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523735143) (lf 8781541973183208931348) (lf 8523735143) (lf 8523735143)) (lf 13087801488))) (node (node (node (lf 900799099506311300) (lf 15033958563) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 65424767508503) (lf 698139315498287116) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254295) (lf 7969669054559328321544) (lf 65426915254295) (lf 65426915254295)) (node (lf 134155989614776) (lf 828752495148138532) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 3556941843) (lf 963869285968166964) (lf 3556941843) (lf 3556941843)) (node (lf 4228309039) (lf 1130534358286712852) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 9002947931467330224136) (lf 14832804045) (lf 14832804045)) (node (lf 3375413) (lf 1044936275599491120) (lf 3375413) (lf 3375413))) (node (node (lf 1400995) (lf 139653010391166) (lf 1400995) (lf 1400995)) (node (lf 57729796874309) (lf 107762541953072) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 747675606690611214) (lf 7449927719) (lf 7449927719)) (node (lf 3195235) (lf 8560262136579375169606) (lf 3195235) (lf 3195235))) (node (node (lf 103915460010125) (lf 963880284305670216) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 1044949473161969744) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15973843152) (lf 7305649325995941199894) (lf 15973843152) (lf 15973843152)) (lf 95668451639342)))) (node (node (node (node (lf 1597587) (lf 783720904101576748) (lf 1597587) (lf 1597587)) (node (lf 131403384938639) (lf 7896161336625625464904) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085524113) (lf 1130537662458789992) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443662549) (lf 972859988790083606) (lf 16443662549) (lf 16443662549))) (node (node (lf 95118293049483) (lf 963886881576763476) (lf 95118293049483) (lf 95118293049483)) (node (lf 9076653869361651826838) (lf 1130534357749841932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 7231871349203642138632) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9335178535360133824700) (lf 7969885242734605287460) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 118209782145159) (lf 954875280852942924) (lf 118209782145159) (lf 118209782145159)) (node (lf 581699) (lf 1062934734277804054) (lf 581699) (lf 581699)) (node (lf 876645) (lf 738667307924226060) (lf 876645) (lf 876645)) (node (lf 3178821) (lf 1108004263508508720) (lf 3178821) (lf 3178821))) (node (node (lf 1035927981531652258) (lf 1135030262943416364) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128106595147913) (lf 1130511270958104632) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 8781325800401094754324) (lf 1925227) (lf 1925227)) (node (lf 3277175) (lf 9076897092324469669996) (lf 3277175) (lf 3277175)))) (node (node (node (lf 11074183301) (lf 954870335063883822) (lf 11074183301) (lf 11074183301)) (node (lf 8929043885775664726162) (lf 747682759421771784) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610133) (lf 8707493781512778776584) (lf 64327403610133) (lf 64327403610133)) (node (lf 13798700558169410289718) (lf 8707745990788493377558) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1171471) (lf 1144052856904466556) (lf 1171471) (lf 1171471)) (node (lf 1548459) (lf 936833944174329870) (lf 1548459) (lf 1548459)) (node (lf 15101272265) (lf 7305739390291907379208) (lf 15101272265) (lf 15101272265)) (node (lf 3219847) (lf 828753594659766310) (lf 3219847) (lf 3219847))) (node (node (lf 172041) (lf 1144008873822109740) (lf 172041) (lf 172041)) (node (lf 8412670172896167502018) (lf 1062939682415673380) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 7969885229540465754124) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490125) (lf 7969885260326791331908) (lf 3490125) (lf 3490125))) (node (node (lf 7046832165) (lf 1008918478394589230) (lf 7046832165) (lf 7046832165)) (node (lf 8560262142083443753096) (lf 936856485035114564) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 139104127639725) (lf 7231952420594004721684) (lf 139104127639725) (lf 139104127639725)) (lf 3473791))) (node (node (node (lf 11208351879) (lf 109964049014856) (lf 11208351879) (lf 11208351879)) (node (lf 134702591025301) (lf 1062934733338279944) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705007206597) (lf 7969660047360073564168) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577798361) (lf 8707908120375079010326) (lf 16577798361) (lf 16577798361))) (node (node (lf 936828446616682632) (lf 963864887921655852) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8389107757) (lf 882790749048438804) (lf 8389107757) (lf 8389107757)) (node (lf 1728667) (lf 7674737322161552801800) (lf 1728667) (lf 1728667)) (node (lf 3490079) (lf 8560226090190170095654) (lf 3490079) (lf 3490079))) (node (node (lf 990878240020267148) (lf 139650862907518) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1646665) (lf 1130531060959739942) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 8781325797102559870990) (lf 15906676901) (lf 15906676901)) (node (lf 3539287) (lf 972885280242204740) (lf 3539287) (lf 3539287))) (node (node (lf 11745452171) (lf 1135030263480287284) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082885) (lf 972886381565771846) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718439) (lf 8560226080294565445652) (lf 17114718439) (lf 17114718439)) (lf 112163273441356))) (node (node (node (lf 109960827576452) (lf 138551351017539) (lf 109960827576452) (lf 109960827576452)) (node (lf 93696104730989123407855638) (lf 85221546786828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419557713788998) (lf 9076473698983914684424) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2072827) (lf 972867685371478052) (lf 2072827) (lf 2072827))) (node (node (lf 117108525670547) (lf 900819990696493110) (lf 117108525670547) (lf 117108525670547)) (node (lf 8523341871) (lf 747682760361295894) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 8707836055084459556872) (lf 14832738461) (lf 14832738461)) (node (lf 3506485) (lf 891820483057057840) (lf 3506485) (lf 3506485))) (node (node (lf 88255274414894044026257412) (lf 7822230229749414133804) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259970569) (lf 114359611818032) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 972855590743572494) (lf 16577798375) (lf 16577798375)) (node (lf 3309929) (lf 8707908146763358076998) (lf 3309929) (lf 3309929))) (node (node (lf 1062944631225090188) (lf 963882483328925772) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449747471) (lf 1071971070926241872) (lf 7449747471) (lf 7449747471)) (node (lf 7986913395) (lf 8707601875600417259542) (lf 7986913395) (lf 7986913395)) (lf 13087801500))))))
set_option maxRecDepth 524288 in
private def p27042 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x420c2ff827908b942d6183831684b309648118e96a1673aa43909091191a19ac0a68ea6a123424402b8df900aa42ca848ce8f191a4244031805f1bf242ce0b38d6ca12306d47354fff806601da390d091191a3aa439087a1864e16041cf83588ec305d43aa47298ca20a72390d091191a3aa474e90b30cd619843338ea71d5a3aac23985ff0f4237e48438e6b00a6420c39587290f521e9c39087611ffe01ec1d58e97087612b27ffc023006e408474b47a18af20c7c02890690e621dc43d0863f04e209e473581751ffd42ce2ce90b288df00cc03a446b88d6132c23750b39d3a3a3c8598ea700f600cc0a48daca1670c7c32f86651d5a3aac2ff807b004600dc0198e971b5a15341228441066e1b0430d50b185c607ea857c03300f542b60d78e7ca157194424e50a982863a9a853c1391d4d0d161928344a14313ec0af509f859a088a84cc325007a428222ec731213218fa12cc45b08ba427c74b425384b2094c16c45b38b4216ca831c581064e0e6c83150a5885a1392851c5330a6a0082850c3ed0685124624884e488bf0c9c2bf839b08bd427e2a68eaaa13b190429f509b8092420a848cea921223a3c84d8e6b036239f231dc6a10c75426e3358ea70b06400c09d8df88eef1ea43bb8522a1331dc43d0509782ea068a360c6c10e4d42563d38796a1273a3c848c1c71cf9423e14681a2a11b0c740138336a10b0c94842508b83c20b62844c027204142160209084a10f160c8015085874e0d12841c31f0af211cc1a65081800a00542b08459068941fe3ae872aa0fb1cc483ad0750b2541ee26a83eea0f3161432b90778a6e179a83ac7710efd41ce80f877aa0430c742a6843b066d127e19383932041127624e84d3093d41c60338fdea0df10a424d506d887a0cda835c56108b2408a068c32501a141a62bc847d0699419e02b807a853f162c02d835a853b0a74162829ea0cb1abc2f35063891e0d6a830c009000a048282fc00502450d56193835484df01841ac426b84de0af4135505d89de416e28285128eab019c3aa4799891a0d52094c5230c761ddc3d48798824b04a40088124a003192c80050598ada15142ff85930ef61e9c3cb863ca0af05cc01d8186a0ab1074377c4bf0a31028600b80a10ee911563c686ee85131154272428385120a0c16c505386120a5a828c0eb0245413e2ec8409209b1ce43d78742a09703ac08650498b461742821c0ff20853f5e1828fd68a3715742fa45198a36132428c471985721c7438c504784fe41163de87078f4a1c1a821c4fb02c1058e0a98162a083055c0a980b4885710ac304503f8e561e463d48790a07b021406641db82ee076c010503b860a0c4281cc0130a7d40de18f805306991e4e3c58792a06b08cc16c503380820422818c1750b1214fa244c0f1091210ca817c0e300f940b62c48059034140ae03d807d00aa038a814c38506d62942813c1d9044540963d887518f4a1d42811c3250752408601b83448c0f14fc341860709c90cd618e8334a03f1e9c394501d89a2138c1f8501b80ae01da6c8c13f026a052c6c8468d8cf61a3280ccaef027e04b452d80571635405e80b8a39025a28d280bc13f026a2b42809c6832025405618e854706ee0cd2809c60309c902f60758108817302e400380bca02313dc19c83f08cab1a0428486550d5d403e2ce84130bf51a4616f85af0d210c6e283831a8d3b19fc27c86270d3d0c6e34083070d61044627e869c8217042c0048110863305cc01a856304ba063203fc31b05760c6203ec07f000a01f2806c05700f91afe02083408d7b000c35f86bca017169c1e3500981120f8405b50078d02190435784d30c111b563d286d4a00b155c19f500382ea0a2c0d1500186161ab222fc48d06b5114e229845f09c93ffe2c181a29ffb08ec16c4ffb8c5e19ca7fcc23305313fde020810c8d671a043594357864e0d5a7fac32502e6010c0104ff3885213927f8c55d07d60d1a3cac1d903f51b06360879495972b3456584e49fdf159402183429fdb1dc43934357891e0e541ab4feb872e1b962c08fe68d8b1b14372408d82ae02323b1c78b0ec53fa619383569fcf0c9c1ac4fe58b1e08927efc3271fbd3f8e2038fe18d921b727efc58f06b13f762c681a2834b05d40d24fdb81d604827d1c4f51f453f6608180ff00413f5e0ec82289fab13dc233435d864e0d727e9c3270b1e0d727e3c1531f8d3f4617283169f9f1c8c368c79d0da13f3617383169f8b054c7e247418f721d023c2c79d0f091c0627883f08d971b2c38047c78f3a1f1a7e5c67f0d391d763d487208eab163c0d147478f721d52364c6c90e8d1d663b9875c8d8f1b1c3ac4fc98eba1dcc3854fc182a63f027e3c4ff1f8b0b940b140b189fe02c27e0c5011f811ab634086ac9f87055c0664fc185e6058a7dfc6fb0f4a1ec27dec1d904493eee15082cd045902be05781629f7305dc0bc82d89f6f076410046f98f5e1be27dac329065613927d9c42509053ec6193858700ca0d627d7c2331f5b076417482d88eeb058c0af82eb021903462b08344819f033c00780d08deb1b2c37a46bb8d761dd429146f18f1a1bc27d5c0eb00413ea621484688f5b1ebc3d646d78f721b5a7d3c7c10dbf1dcc36f47b78f721eda7d2c2e1062102c60a980b11f470bbc0b1416182a605821e1c3c307dd3e862d482d309c9) (q (ReplayFast.packedGroup 6 0x435686a90d987fa051286bc54d066d435681690bb20da41a24f3c117022a279a85dd0bb1ac635c40d98d649aeb164c6ba877b203e1cfa869ce7f08ee3a2285cc05b217140be02c807b006240ba868c2bb0541433e01b85570685433626a8516a18b359c6b281af1ac5430617281609d6711f475950bd9bf611cc70050bba10e05141fe9014a15b016403c50a982ea162484b8021047203ca3c6c78d1d22399c0d98e76a14f11d423b8ea4a1431d2c3914ea387fe0ff4751509b88c60342843c05b1fd141b602d8774966f2cd459b84e49f770c247dd506982ce37da82ec03101c540b602b90670012048a3d7c7af1d1940567508fa19cd206cc73d4d739ae63a841bb8e949d53161c1ad4dab879e40526b9c36b06c23a6a646c65f0cca182429f47b99aca07246b847af9cf6072475047a9a0a236aa3d3c09900411e9627a815e8f3f0ff41fd8d728f3b134c234478d8f1a3a040d78e6e8f1b06dc0e48e648f1716240d047798b1e0d6a3bac58106b51dce7da8c8c8ee301547f3476f82a61dd23b5c6851f41091619282448e7f0c7c83446918cf61a42057c4ff015d1a4e33d869282ff05ac0bf4331863a0cc2199c31d0665065e0b68196869b0c7c1a646a98cfa1aa2352c67d0d491a3e33d868e8d4f19f4353471d86f63aa2386c71d0e191b8638e86e08e371dcc39f46c38e361b0a398c7710e611b4e3b886d28e7b1e3439e46eb8f1a1baa39ac7a50e691bee3d286fa8e271ebc38946b98f5e1ae239cc7af0e711c563dc87148e071ee438147698f161e7a3a5c79d0e951b3e3d486ce80071e9c00145238ef2148a263c76f098d1d9e3b484c68ecb1dac26347158eca131a389c767098d0ae638982b88e231c5415c46b98e220ae2001c6b900051b0e3618002a017054c85050058b0e0d527f8c4af20b93fbe1b8909a84df0c9c1374fdd82ea40b2215c6830855122619584889f470ca480541118cfe044235fc3250d7d0d5e03283569d3b0c947f84e8f864a401273ec1531f4503ce0aa80f28c131a0c30441e382ee078a355c6810d551abe34086ae8d631a0435841a182ea06820cfc175033d0f1e19483c682bb054c0ae415f82a6057a0b2c15302c9063e0b9818e831b05cc0c6418982e606220c5c173031506760ba819c86830c941a04347864a0d1a2d4c6850b511a6e33f869a8d3319fc34c46978cfe1a5a1adc32706b508fe0bc823e88670cac219418782e6061a34fc67f0d3d0d0e1928342867f0c9419f4e6b80c63f726fcc063210d1956185865484b30c947f7424587ce0d0a0d1c2cd058e0a620a2d06d1d3a09641228df900a639ac0a28e7d03923a3c145805702ea068c2c485910bf142662148496a0db42ec7358df908ba41b2753c4fb021908162a387271d5107fe0ff82bf040937e6854824521323a9c85e80591bf201448538e9ca153091484c8ea7217a016412c90a78b1e0e747f35099827237e23b6c05b06b91c5e26382b90e2e1db2754c02d1d513ebe02d8ead8b0e3f9a14fc39d064e123414f42599cfa05140d982589d2f157484c4dad86123eba12cc1451d3a09147358059215a096238bc7730e2d09667358e971b5a41b412c824500b2429c8628df884b33ab439887710efe051474e856f04b2164a755c05902ea40b42c4821b043a430274bce6b028a3a742b78eab1d5a1cc43b8877f2152051474b85929d5b09148648ead028a3a742b7831f069a41a42388df921970a2c0924eab82823a3a74bc245028a15142a38eab20d63a5a864c05906b11ba638d86e8a18f132c24b50c585163f6a861c033211d43060d190bf85020b6212cc245028a15042a38258a17b39ac85dce7d0366051283ac0370752419a393d0750e4d42b61af83652175424e2a28592a11f016403d4fdd82ea0a547ee506d9d1e05140e48e7c8d7b1af4395501382ea0a342c6819e814313fc050435982ea0d623ccc58b0f311d3e3d7874e9d530c742a3906c8eab0c7c3aa4c8da0261394078843288c3019c7e9428988c20a2219bc31d066d09161228e7c88bb05d422e475588ea0d32122c24519191176145875486b3163484742458396051673e82451d5205142c0832708ba0d7c0d883591919124624a8490a0c71ba4291871b0ef135b6032906288a3114427242459d5205142c0832708ba0d7c1228e6a8f2f1604373c32706b3016c1ac424580ce0d620a2cea91d3a09140238145191a015c02c80551bf239ac6b6816d0af61e5c747866b0cc2199c7538ead1d5611d413c85ff0c7e1e7c3c586e7032e082c73e4797848a05146468059215a39aa0a2ce9d08ba3aa41b883671d4e3a5c33587211d1e05146d647838f521e0a122ce9d08ba0d7c75482450cd63a9c1b8836321763232122ce9d048a117475383631d2e0d7c1b890b9191909167478e9d2126323473e8ea9035e39ac2c18ea90cbe3ab43328eab0bfe11741af8175034642bc1388dad048a1e5c85b90bb9d2e42e601b807aa16f1534220861a8f2f3aa43328eab08ba197c75685ff0af21e3c3d38797069618fa859c1ed0a960f542d947218aae1c82848c1df0445421628385168e43116c842470f8f721c3c15c445d9d521c8422e806500b637e464690910cd604ec753509180b6019c7358c8d036a3a3a22ec721008e3aa474e90912166015c02c8df91cd615ec33586610cce3a9c7568eab08ea) (ReplayFast.packedGroup 6 0x1594245421d9e4e0874777804b036234526b7c03f1add3ade01d80e08c0b181411f4d8b80c6400a131c03f0ac6098c0c64d6b8eae11fa6a8c03d068130be2b28043068d0a061ca8fe6843b012c68a8d8b1e4e03a48348f9b0bda3e4c84d8f3b1ad608740de8ebc843b30bc61680e90b12425c14081a1043a086c16c8f93009615648178eb704ae00ec7b383f30312354407082e3079e24226b5c0671ad5426e02581c71a2941a602581cb1a2940ae075825b0219122e0218344890f122c24384e49f3b116c35f4f858aae0e8c1224eb7808640ba731c0412135091601e82449bdb1cf43b243918aae0e426b7c55904b60632490c0650dc9076e2c0892081d303a40ed8f9b0096345479381b1038e06f47778f3b1d7a37e401f8e63025e37b2490c39704dd0e461c8834283b7012c0ed8d1487f3163c0d041db83963c9a074c04b1a2a03a475e81bd1e4d03a60258d1501d23bbc0d2c1b11e4d03a67ce804b1a2a30bc6168f2703963e6c817806700be3e142018d8a8097076c074839d1f0a012c0188f2707663e6c0d98eef00b201d406a8d8b075e35ba074c04b00622482025c04b1f26076c1d7807d01b2362c0d28eb6809710340ed804b006e0ea4815404b9aa206947318f67063a00ac1e783f920d2362c041804b01d2016c6b540e9834a398c6a88f27215e01ec6f6803501d23af40b581e900061b3404a5069834a398c02a90af025a37b21fcc1db1e4e0e741d98f851f3606cc77783fb07fa01647ce87b91b1506961fc8f3b03b63c9c02b9069073a0ebc1d98f851f263e6c0d98eef07f60ff41458f9d034a362a834cf2720ce00d485e8ebc87f33c9c1fc81af1ddd0fe679383f921753e662238eab8ea21d9a6b3c56303190fe67938c2f185a41a40dd8ebc83ef08cc184829a83b730bc61690d91d7a00d40ed805b214e359c777876103ee163c0d08dad0316158c33981db03ee359c77782af0ec107de6b38eef1e4e429c7cd81db1f320e647c983931ece016c86c8ebd006a30bc616818703ca17d43dc8d8b03923cec75581f707f235426b3d0a71ace3e6a878c4c9093543be2928fe6a1db00d403d50a78f42076a849c05500f541a601a8059205d3e7e2ac818a83b7076c7ccd0d91d7a00d4490c07b00ae01548498e6283b73e1486c8ebd006a24847938c2f185a0d7c0ed90ed1f26036406d83b11b1635447cd80831f32061c2018f9d039206cc79d8eef04ae3aaa7cccf671aa200ac86c8ebd006a3e640f29069031a158c7cf90210e461b440485069a1b23af47cc9069214e3c9a876cf8503b6248403890d91d7a00d47938c2f185a10341da902f0ab23bbc0c690ed035e3cea876d0d91d7a3e64834c25b21dd076e1d28f9303b643b46c541db87563e6c2b790d91d7a00d4490856503160634174832500e20d7c7cc80d50402076c834877b203e1d5473180eb21df050c6f650ed872635aa86cd0d91cc604e47cc50eb89a6144a86cd0bd1e4d248686c8920a1bf10f419b50d99e4e42f475e80351ae942f60df81a703763e6c7778df91e7542ee0e48f9aa14f072479d49219cc62484849c1671b1524864908d691aa141ce23a8369069935a602a903c92433e6475b8d8b124201540478f2700f200dc01a8f671d7a07fc0f488db06ea0dec1b18f931ad23e6a490ceb71b16015479389211f0a0e7c1cc8f9b0bea06cc3dc8eee92433e64731835f0692014423a849d12423e6c2b7906920e60d32490c08f07560ec47b38f9307e60f3c49050699e4e07240df8f3b1d7a0c648498f9ea05f160c2ac9015a12e06840c68dad03153f4e2b2818c9f9f045c48b4eb782ce398a759c2c704011af62b2818a805303a404180290d7935d602b80748d7b0c7c35e87549ae300d40c34d6f87fa3e4a3d0c05b0f4135ae1fe8f849ad33fac7c24d6783663c9a1fcc02b01060f3c6d58fcf01290fce1f984cd07f1354e2e585f4834b087c2c481a48f73087c3c54457a17a11d4759445188ae11423d7c54721bd1d5602887548f531ebc7e98d530f5204e46b747a9a05e1ea43d78eb71ad63f4c6a9805106be0ecc1d48d711ad215bc2a387b91ace43246ba47b98f5e40bc1d987b89fa71ebc75b8d6b0f5201648178145202a35bc1d98d711fa61ebc0a28eb70f3e35aa80ad0151ae237e40a78d66a02b01643cf8fd38b12425c6b2828b0392359a758c0eb1fed3a8e11982649d1b078429f47afa1b21eba231c463068d1ebe8178e8d1fa63ac43d480590f5e405475181448f5f16443d74eb1828a1ea402c8eb1205d3a363d490a71d6e3a84834814f1d1941a66fc9068a14f1ea40a285911d6e01643d78ea3202b162484b828b20d137de8538df69fa73f4c75083b31d3d3f4e1ce839f1d5d3ac61ce8eb09d6f1ea402c8fd28f5340bc3d48d631aca06cc2ce8d708f5343643d44e698a96020c01581ed012a3f3c19a47a9828a1ea4734805b217539ce1078e728f5340bc75b839f20d240bc75b83b3073e3a7c02b81430f513ade0a2901500b60ffc75b835d0366161c74250e983663aba873c02d01060f3c04950e589e61a5a871c54320f943862a18592a1bf1c9c6d54eb187fe0d742c38eb0a1bb097c23250db8efa164a86ac58706b9431627883eea1770ffc1ae85871ce53ade1ff835d0b0e3ada817d02f217536ae0158daaa17740b485d90d51aa6431409c866b1add))) (q (q (ReplayFast.packedGroup 6 0x20ac1e78bfb037e17b460a516589a2138c19283f722ca07ac415916722d206fc54a516989a2138c19283f703d620ac8b38a85079a17b45465167864a0f541e88bbf037e17b45e351658a560c948b281ed10560f540c58b32a2cb062c53c482182aa055c410881f0041458e0f58a78a2c314ac0c5515f88423f0a8aec25d0311453e2f08fe68b7716ec2e1853e9b130bcc2808d891f961874812514582ee05d4111513b9f8200e44c9512583be08a285dc32506520fba812c5c10b7214fa4fbc3bf076e27d62c0835c93e71b243ad49d19e9a33c41b38f6a930f0d841bc8cbe92a713ec3138d88922f13544c342b98572254c4fc84f5120e245c4f9841901521e9428b851909aa12ec4c3c3f507e2010489a496389d618543499025088d245e15c891713f2254c27a890712c627444fe8d89130e44fc4fa4987930e27ec2d784ed07820c0433e910513ee045c21284a70e261c5436c87570e6e05a424080bf07fa0f6c047842301c5274615c89f90a0e241c4a984f5228d258e15c895312c60bac4fc84f5221627d44838f9b015227cc274816101ea182c48b89870c5227ec16f91510f621d4422389f7134712dc88d49638572241c4fc84230c160ae4483895313f213d47d389f712c627ec7e089930c4e268c05480f513ea27f44f98425094e19f4274913a92c70ae44fc8917130e274416d8963120d3e9e28284b70a25111e21284a7088d258e305911b094612ec25b866513ea27dc2fd80fb09d610942d589630d25397e27690bb22a1380625d8518932714044c94da18a023626179869a944b324c75a81b91ce127a629b863093cf14048a749db861a08ae32485090d5d089e11582c7044d07ce11781d303e5272e2128714936b178c4da49b7834608924dac30d0d61269e0548fc0934713cc842499385e605821f4c2f31f820fa40884217818a176410b49918152057a4c7c4f31f95260e2c6819e92f30b9c27991250d35259e1738fca92830c0431c894092cb397c0b38d8892c745143d8494f86021a9a4a4c55f03151bd610b86f50811250608d86a91f4e05a248ec2b3062923fe031819c91eb157c0c447118c961aba15cc07f11ea0b9417082e70562253c4a48115119625944b3911b096e12ec33481250216258c07d86151b41084e0c982f905721c4438386f1042523d68889101122e23d44c889b713d2045417e81d300fe42d415182b3144a45744ed48f5a222440448b807f062e42d415182b305ea23d4211911b096e198c33585f92262049448b88ff134e260c4e589e7045e05f44a78df120ae400a47fc125122e279c47f899312f2263c0c986391c2523fe47f8193128226e44d189b5200605f431c90571c0123fe7098e03045e26e431c89b491eb236c47488ff123a23d40e9811522bb19f416d823103261ae4382827a8de71b7c379515b85ca44428acc2a300fd3efe7df824aa1eb13bc87a515785ca03d40ae469f8ac6157c34f4fc781523f1a8aac2e722a7171c08846ed8dda093a881c4f905ce440a8a8c5af09da1a4a8a7c2f31f951a4627686908ddb1bec376514d8bc640028a5c4f52293141c8a3c4230a2d45163a88446a0a7066482951438b8a45062de853ea27f12ec88d513d883242f2241c759090544ee223874d07821c5204dc0a5013525a617889688137026c01051398d92102289bc4d507e944d62ae8344a2670f041eb510f8a0e1452347c2dd221e1a3a898c589033d44be27a8160a25b017c114512985de44a2895c1ab1d8d1d4e0cc80c904451b2e3a986cb049d44a627a90a6842709ec0b38212a24f157c0c65125860e141c18a865d0d5d448e17190b4a2430b8c880511f814e3f0213ec19304f94476053815ca237108c28c511380aa034a4b4c4f3123317247e54917a226245c4b4891912ca029c0ae807f062e0b1c10081fb0b8a446612d9117807e063248cc91908460c5c88082c706064454053807f060225044a78115222e3f867f0870aa22f064c151827b04620acc4a4511581c6039c0fd805521d943ce2e580ab04013f8636f8fcf818a05a24b4c953222a13d44fc4919a16a25a40539002922f232c48c911309ea02c448a8907122e42d448e83010a2e0c5c206830506060f0447488ff018a176408a90f29ac33f8420449178a0e141448e8fcf122e444447f81250c720c5c18280cf11d203142ec8d5f20f2358288ad11312a6429c483511385c60bbc4a9511186060ac418a47bf85ce44023a4c58b06a911ee062867d0bb210243a187490d921c4c37087bf02d211ec3544fe382360d2c7f18168a1e743cc204510f9f7e0932886c50721f1442e0828160a2130acc03f51078c521a6a882c505096e1452881c6270d3544061828316a1ff0c1411450fd89ea430287dc6390d4943d628290f4a1f312ec87bc4ef0a2943d62578514a1e73f840b450d98b06067a37ac6f50e911d663ac87c0a1af158c0c450bd878e139285dc7b30e7a0f6a853c0a702c53e9618182ad1f49426e01f8186a0db0ac403f50698ab20622801c4f51f893eae0c481870a4a00140d04f9b89ea058a7c9c0651fd13d9e2ac8f3b806a062a777c39f20d9345602e8faa8e2f109438b47b980c23ab210ec44121ad03a62b283a10489012e10e80e9034a012c77741a580be1ee2025c04b034a345237bc70f0dee0932793c2e506213af601d818a8917) (ReplayFast.packedGroup 6 0xb0416982010fea0e345e5876b14be00d48b184d109c60fdc54c897b1d5a01cc1cc88dd079e2fea4bdc17b0fea1dac52f8035167e0b4c16481a7037e2d8460a858303420e7c3b882288ed705ec16082d304021dac0e58c148ed706f459f85590362071c0c48b61175e160c2fec2af212d0e36021803722ea2cfa04ac083012905ee1c682c105a608043fa85fd0ed607b427184d102f60cb41ea83f7230105ee16082d304021fd42fe838d12f61dac0f6815322d623040bd80dd22f6087c8b7497b8ed600dc019897b22d62b7c0d381bb037e04b45a68b9d178e37e4585497b89a2138c01b83f703da0f548c047818b12453c0d0476b89c613445178037006a00cc1fb916314f206fc54a876b0bda45dc3328a77150a134426f8a9108ce10f44ca476b94ee29e454282c109a20b3c26f8aa104da11b44bf438d871a17f40e58a950afa2a5416082d3040206c40de81c714f629e454190970ab20abc0c443d1a2f6087c0d88a7a871b17f43fa82c105a608043b583d1071a1e040e58ac322f6087c413c1b116b91e060e58781178e010c3c3c1bd16751e061b38786871b0e340e58be2871b138c26885871fce0d7c1c683f70f02457c0f68ab507aa108446e47818f0e45821e8c76b0f020f440e58bf68f03138c26883f503da01ac16082d30402039c46e476b837a1dac035916f03da1fd416082d30402138c0aa84d109be055c7fa803f0ab20fdc0e3878122ba11b40d88b4d15aa2da41ea844113291e060d88b488ed7071c2fe857d0fea0b04169820103421e042ee876a8f0f0f547344781966237e457d866b02762ce23b5c00d05820b3c01f855920d240c43b5862104d11dae16784df06b246222fec7f50016003416082d30402138c26c82c909a20b3c26f876b12f608948c281bd0396071c3c385fd168230643c08bb28f0f0b3c26f8a79152a2a0c3c0c5590b060d648c545fd89a2138c3fa84d909be1dac16982c912f608948c281bd0396071c8c383f70452008c005800d058208040f685fd0f021e1c1ea917703b62eea3c3c1ed23011e060a99183178d17f62fe8bc70a9642cc1ea83670f0e3fb419a45fd8aea0c7c0f685a10b06265c5988b9d0ab2152c85983d50a7e1e0441385fd0d75265e2c182cf09be37e41ac89970ab2462e29f9189a2ba18224cbc4d90692137c2508b3315f62d0c1ea847d132d461e005800d059e137c0218b3b23122cc28c2c2d3059225ec11284d109b2138c26f876b0fea002c00682cf230a461c196916b037e06ec52d8a472313160c2ab83590a7e199c3045187a30a28bc0f682c105a60804271815309a20fdc8c18a4aa30b0b0416982010fea0b244bd822909c6054c2688037006a0fdc8b1918501b245dc49b518582ae0b4c164897b019a08a24bfc441048e25fa8c1c3d5126d45ae8b58043006e28f28b5ca4b006a2cca8b3c28b20c125ee8b5897b22ce45fe51e916f039606842c18b3aa2cf25ec8b5916f037a06fc0d0858314b525ee8b5897b14f206fc0d38a9522e629ea4cdc15722cd25ee26884e30fea00dc1fb82c105a608048b5917f22c600dc8c18b3307aa25ec106899b1651460e01b81bf034e46041ea8bc722e62d328c0c153126d45fe5a081bf034e45fa565c0d3159545ae16082d30402138c0aa815309a2055c7fa83f722d62f3c54e83d503da24da8bfcb65183245ce2c181a0a2d71344271815702aa3fd41fb87f5006a0b04169820122d628bc0d88a7b0342160c0e58a94a2d7055c0f6916b07aa25ec4cd80d322f9266e4bd84d9059206842c686b30bb2266a8b5ca4b03622d340d0858322c3072c5e34821891a0a6a3fac2c105a60804415916105820b4c10081550592055c8b9916b104208940ba802122c6054c3fa5175837a297a410d16302aa055c4109175184a08345b08175004214cc0d051759042055c069815502ae45f40ba8021064a45d28b1d17f22c62a628b5d17322c20b04169820109c6055416484d102ae0fdc192802102ea08948bd917d104245fc8b58a98a2ff07a40f68b3ea2fb45f4107820b16c945f627184d909a2137c554820d159545ee0ab80d2a2e7458416082d30402138c0aa82c909a2055c5c58a7f171e2cb48bd81ef07ee0c940108175044a2d14410821101a62ab28b0c2c105a60804271815509a2055c8b08b8b14fe45cc596917b07ea0fdc192802102ea2d140d685ed170d45ee59681ef02aa055c41483d107aa2dfc5bb8325004205d42968b4506860e948bcc1ab148545ce16082d3040220aa8b5ca7b14e629e410581eb104120ae0aa8157105545960d38144a2c3458416082d3040205540ab916503d607b44158a78a2cb458416082d304024594271815509a2055c8b583f722e620a48bb916922de20ae0c581730a560082414c15502ae20a44158020a2ef45dc1e883cd150945de54683d5177d45ce16981550592055c111882122ea00848b98828a2eb20ac8b9c0c5156a0f545395171a2da0eac8b7d16f034e06f451f516f965206c451e516da2da06fc0d98b28a2db2cec0d38b5ca2d70b04169820102a6055c0aa83250fe200828b4c0d91f85458616082d3040245940aa815716c24584010817322d1458616082d3040245945b0916122d3069c59f516781b2032a8b2c4e302aa13440ab817500420c9429583f722ca2a648b3818b167d459e1928bcb03d2)) (q (ReplayFast.packedGroup 6 0x2cec7fa83f10772258248fc15502ae0f3c5bb8bc6904f0134403891f14b6055c0aa8327104e05d401081bd167600fc5778a2f025e2c6a517c45d16d1247e2ce86e4904f247c51f88dd14a628bc413858100060c9c02684e305a6055416484d109be055c0d7916f148e05cc7fa8d6f0cd60fc45258a3508ce295c1e7843d14ce0894531820d1375299e2a982cf09be168c29f86670cc2182248fc82711ba0134271815509a2137c0ab81b1038e45bc53d8b5516923fd46b7866b07e22d342338ad516b20f3c21e80e7123d28762f48a9c92ff2d545a68b29079e07a44c64827900e01344138a5a91bb0134403838d14b6299c1698a830592237450e822903620fe45ae48dd809a136426f83950362071c4bf8b5d1756163c22e88dc94cf201c1c68a5b009a2a0c16981550592055c5f18b310452299c5bbcff50f0d299e5f18a5b178e0d9c5334b69838e2eaa598c807071a2a0c60c81570806034c5614a1b8742286a585c1bd038e2cc2550c2af04d12a0e2f5800294ef29dc1b88367178529de5dd837d17bd25fe0d881c716ba0d645d54807800629dc2f58807009a05540ab8a831fea25fc4e64a8395060dfc1c28bbe9507294c1bb8a4a94ef01340e58a77139a013253bc80706be013416981550592055c7fa897f14960d945278a1d045206cc1fc8a3e943b0b4c164815701a63f941374a1b88b20cfa403c04d0396201a4dcc5370ba1201e403804d05a613641648a571436298c50e832714ee299c1ca8a31045229bc358820f13721a843cc8a6a94ef286c5318a5307fe28c40738fc2943b286c5318a4f080628c450e8a67a2be0ae250eca4f14c60fec5294a1b800628bc50d8a4b100e295c50e85eb14a528762a38dab0eba1df42c985690ada15bc5358a4f091a0d7250dc04d02aa055c50d4807809a05540ab880712fe292c50dcff5139b06fc51e497f83960132403c807009925ee024834c900f072c403496b82aa054c01f8108900f07242a38a2f148e00ac0df81b3147a28fc403871d204228d41318a66900f0d64535856d0e4d17f62d19030809b17f4026814f16e501362fe804d170e0554403812302420a2c1478b4512d6137c25184d9092e0c9c0aa8157004205cc4bd48078bfa05540ab8b03100e265c192897f004205d45a24997894626540998ad6932b05540a984d109be042486e810692ff01345c3815502ae3fd44bdc1ad1659201e2fe804d170e201c5a2896b835a06e459680351485201e4038b7b0b1e128c26c84df06b2237624d835c913f0714596480796062e1c2b7836f0eaa1cac3ae88070276290a403c03700662ddc38e8ad68bfb01345c38a7f170617f444f8b7b0ade201c5218037006a2ddc5968365038606b444c8b73168a2dfc8648dab22ce2e5c38f8b03203e014423e834c900f07140e681b9165a2dcc5a2803f15ae459c403489f8bfa01345c388dd1486071444f8b2d007e2b5a46ec5fd170601345c38035073a2cb40d68fdf1689227e0e681b916e62d1422e8807825e2c0a3b5c155091e048a2fec15502ae201c010852b17061dac0268b87000622545bb815702aa201c010832716f60d9444c8a4307ee07340e281b916e62cb45a285fd0319201e0268807170d22661d782b8912b15741d0883787ca0d0a3b5c04d170e05540ab876b0042201e0b981750feb2cb40d68b448ed72dfc53f84e302a613441928b7707e21b4e1e78806809b29fc271815509a2055c02686d300420c941938b7716f60e345bf83f1079e0d84442876b17060ecc07387de8ed7128c26c84d10a222252371cb83064e2dec1928b7709b2134426f86670cc22e4c2328b97092e10ec239889e8da7000c2f786d317060b4c0ba804d0006154c53f84e309b20b242688b7f0dc62ddc1f883cf0bd22e3c11286b1106e176444c46e382e62cb41608153059e1c841d38ad7068a11645c9826d048e1fe2369c4a30006054c26c84d10bde144440943f782aa055c851404d800617bc0268b7707ee290c3698b8306fa29fc5bf901d079e167426c84d10a22286a0bdc17b16f51b4e005800d000617bc5bf86d307362dec371857d07f62e3a371c553059e137c1fd8b8f0b463232369c3f7148601345bb80030bde2dfc1bc8a7f079e407426c82c90bd2197c5c78b9b0d622e5c22fc6a114390fde00185ef000601341fb8b8307662ddc01a8b2d00660b0416981fb14fe2dfc80e83cf230205f422f8b7b0d9b0d8415c445f85820b241678d6d08be19ac581829b172e2dcc13282771399154629785d087ef2ddc0198ad714fe054c26884df094610f423385ef16fe40741e7896a871b17bc001404d808600dc0208b2d1486013456b417b96fe0ff4556409187060ae2026c1c103562dcc5a28df9160619ac0998b8280071fd4001804d16ee010c01b8b2d148602440e281c1170e19ac5b94091806e290c020817b15ad01360018a7f17161fd402681ef01222cb20bdc1471705024601f8ad7006a04fc52140838ac64572026c4d109c60cb41fb800314fe2e2c1ea82c105a608048c040038fea0b04169820109c613440bd8a99071a0fdc5e5876b14be00d48b18b3f12f6000c039802317f60ec40df8c1480470f3c46e400397ce000c563916917f60f3c1b0898c80072f9c01a8b3f0aa205ac0198af3063a008c041804d01221b3436980030dc603dc0bf497b82f6) (ReplayFast.packedGroup 6 0x28fc52784d905920b3c26f8a6b0542128423e827913510a0612c83e50401087e05f8a43004a0b4c0a982c901ba087c0318a3f0446082c461421f82ce28e2026c649092d00960018025004601340f4c55d006e0e9441b404d804a1e7c01a821f03d2008c0268281004a0ae4039881e850345b436981bf071a0dec2c782811671207e16081530592203618b88c88f3f009403a8023004a1dc6210807a871b06fc36983651669087e012838d0a3a087a1c6c1e9009a05cc0ba916c843f008c00185eb03d200940268003043e1dc416982c904520e323b8c02322d200921c6c1e91832008c012899b07f22b0c2018be2843f30645e382d302aa0b2426884df02ae2d74112820d22da06bc2af8035031a2eac010831904b630742368aef088220fa0f4c38d0047000c10f81e9004617a45fb4023804a008c0f4821f0b12013400190970ee2157c01a818d03920abc5d2477183d21dc402641e9901a008c10f85d3004a05d428e819103d22eec1fe896083d3055c0aa802302ea07a4010821f034a1e7c27184d1004a14741f883cf01c61f7a0f4c80d009a07a40118025043e069401a81bf154e0ff459a480d809a07a40018023004a05d428e821f0bd206943cf815502ae0c9c0108035006620346d587230da206fc55390e715a5203601a86d283d3000c01184e309a200940ba851d07e2087c2f481a5009a1e7c16981550582055c5e383cf101a0c9c010803503f62cec0f49180901b2b0c403c3fd17c51e7e10f80030f3e17a454a479f809a008c10f81a514e600940ba815502ae1e7c01a8021064e0ff4544479f837e29e23b8c1bf0289087e10f85f88da72f1c0df8b32866700d4415421f804a008c0ba851d009a0b4c16481570b0606841148333019a1b4c0f28f67043e1dc43cf86cd151a1fde0f481448f3f209c542477182aa136426881570ee11b4e16982c90046160c01281a1045213440ba815509b2055c06686d30ee301cc1d980210a26054c40b46d382ae0b4c16480230b06068411480cd0582054c18b911512650f4607d896286670e7c3b84023900e008a10fc4e309b2134426f8a8903d22cda011c333009a000c40682c905a6088c0a987f7009a008c19980250a3a087c1af916d09c6136426884df0dca0f4228ec15502ae0c9401b8020843f013410f82d300460b0419981fb004a138c26c84d109be0fc48b6851d073e0f461e88b508a3b45b427184d909a2137c372897f07a3069c59b421f866620ec0264023843e201c1e882c905a6201c11184e30da60b0419981fb043e0094026800309a21e7c40f83f10a3a0f3c414882303d226340398022905320d4414481f85920b4c111879f02aa055c01b8021101a207a41ac1e910470ff4553481fa2e220d23cfc15502ae0d8428e80370042208c2f4917d103e07a43cf482385820b3c1af836b06d244d459d8c0b08b2116c0f48c1d15de09b41238822907729ec0d38a788da71b4c403c2d30666000c02682c922f6201c112482783d22cca369c2d30666000c27184d1064a0fc410f804d0592088c1e886d3101b45f4403c5e922d91b4e41d83cf0a3b0ff455a43d187fa29ca199c21f02ae05547fa84e309a20fc40b98025006a0084199804d00060f445428a7b06c20ae428e83b303662a5228ec15309b21344289881687a3055c0aa8173006a00847fa855f07a22d3401a815309a2137c28e831917a6063412d8adf08da20340d9843f178e19ac5e1451d835e2e721e8c1530da50cce193815315121b4c5dd421f96aa0094026815502a6134426f81570366069c0d78bf7028a2e940b98ff5006a35bc18c8021177e2b9c601846d0882203204bc3650571009616982c902ae2374413802517b614745ff8097044a034c2018abe812f23740128a53104e0134403891f037a071c0a28ba51ade37e4573812f162500964a18025009a201c46e8827123e000c10f8097079e2a2419983d0843f250c02688dd100e209c48f800309c6055426c84d109be055c7fa85e9043e0fec0de8b4087a30f445444025804a250e4138a4f0a3a0fec531451d809a000c40388dd104e17a448f4025809a209c271815509b2134426f8157004a0db41bc8bbb1fea087e0de8b36804b013446e8807104e247c012821f15110f461fd8a9c86670ff41e88a72843f000c1fd8a1c812f2eec2f4851c804b01340de804d11ba201c413891f0006138c26c84d109be009459b83fb1469009602688dd100e209c48f80250362071c4a18b50804b087c01283330e561b3c04b4961979e258455a433391ba087c0268807104e247c00181c7066525860d28b4c86670ccc4b083fb07fa17a427182d309b20b2426884df02ae089456549619bf217a41fd8961025e2c8228ec3fb179d0cce01281b116920ccc39186d114950cce0ab81551fea2e7419a83330a3a10d44bd896b08e22b6c091812f160d292e04a8ab1034a0fec5d94a358bd22d02517c1c71741087e02681e911ba201c413891f0362071c10f8b51166a250e5d08df91ade2c3c0978ae2843f013411781c7036207a40aa815707f60ff44a18ff516522d048bf821f154d250e02681e9100e2374413891f0006138c26883f10bd2250c4b0cb41176635bc57a494385a60b040a982c9025e250c4aa85e9062608946fc8b20923f2a5452d8bf717c6247c1b684e302aa054c2688157037a)))) (q (q (q (ReplayFast.packedGroup 6 0x2c0c5518b0f036605ea1fbc02302aa0094018807b07ee0ccc28e83ab07662654403812302420a3c0594807962e050c568451d8fea362c57d8b03037e2c6a199c1f9066505ee58d881f08062c82059c4d909be0e7c1d98496805312fc2894023804600140188024804720ac014851d0046015402c805b0fea05ec335811309b2137c24c89950166069c3d4417b903e016c02a896a8047147441580290226136426f807b00ea008c06a817b0fea0e7c1d98499132a02cc3d481a7132e2e0a0bdc3f702260b4c0aa84d90592137c0ab817506b206840108229064e12843d4817b037e17a4403451d905600a4413807b0a3a05d44b048278226136426f805500b2016c3fa881f0cc212843d4896b034e2d544138aa892d72dfc4138aac8feb45b43fa4961875645c43fac7f5170d20ae014855f031a062c0fc802500aa0b2416980590446096c0a9896112d6207c415917d00e2230a4b5c961004a016480c812d03662b524b0c02500aa016c0bd482b85a60b0488a807c805307a401480db004a01c402c805b12c2157c0c6825b105525862f7916d05722e1c5a2896106ca25aa415c02901b6009402d807101b207a44bf866b0572059c415497f92fe04b4575497f92fe04cc571497f82662b7c1cbc363057100a60f4807d00ea0d7c1d783b10732011c02a8059132a02cc1cb855f031607e40148aef0266302a014c16d0ae206cc5568a7f17062dec0148ad6872f0e5c0998b39035a302a4b5cbe3035a2cd24b0cb33035a2f1a1cbcaef035a2b4a059cb5902662b52001c0b317f625840018b3f072e297c1d88c15037e2e2a1cbc003146a2cfa001c397000a00ec0014397872e098c4b0897f182a02cc5fd83ad181e0ec452f814715e50e5e0598bfb12c225fc60a83b114be0e5c5f38a1b17960eb4607855906be0b041678c2921121c7c80f8fef185a25ac0c6866104d125ae4b080b317f60eb450d84df09a211944b5497f943625840598bfb09a2137c4bf8a5f075e2874232896b01662fec4b0897f14be0ebc6078a1d14362f2c1cc8be70ade151c0b9835f02aa0b04167815715e600b486f871f203e1d5458f8057004214ac0c6826914970abc0904a1d92c202cc5fd897f14be0ebc6078319175e098c0a48af2943702cc5fd8961074a297c1d18c1512ff072c5c5496192c200144bf8bcb0572286c5b08a4b158e018402a8a1c9497286c5b082b912fe2f2c4b0800502ce2c7c02b8065143b297c5f3837306e230546079081143a1c842ab8a4a947f19ac1344a31817e037250dc2b912fe2f2c4b0800501662fec033805917ce297c1b98c151f0a0b4c1608b8b040206f47cf8b3e92ff0ae450d8a5f06ce2f9c4b08015000a28fc4bf4a1b92c2015402b8ac702ce2c7a4b0c9610005258e2b08a1a92c3258c60a80b317f60b4c0aa82c102a6055c4b080db14be0ae41bf8bcb1fea00f41f38a7292c3258c60a80b317f628c45e589610062297c53cc37f057125864b18c1514f22f9c193815502ae28fc010896116c129e64b18c1514f20ae2518c03d146129e60598bfb06e60d9452f8bcb006228c61f3904092c7000c0598bfb12c6297c7f58f85179626345f34a1d83562cfa4c6c3670571258e001894381b6138e0188078816728c4563898d09c6250c54c803d01660e4c02d8962816728c450e89431532103416982c103fa03940594a3f82aa055c0ba80670041138e5188ac7131a287420684d109c60fbc5188943153228fc07282d30582054c0ab803114e707f405d4a3f881a134427183ef143a2cfc4a18a99208200c452f81ab038a07045b08c1513362eba518cb8b143a2cfc4a18a99081a0b4c16081fd016603548ba40b389c6054c2688157017202cc01e83ee943b250c54c840d09c605542688157007628745b08a311fea0fbc8208b8b147e03540d88a5e947f250c54c815700760554518817300420c9c51f4a3194e62f9c5188b8b00aa297c50e81b116c129ce02d8a5f143a25fa525c2c1059e19ac134818c943b287402f8067147f26345634a1d92862a6401d817302aa055c010832717ce2874518c3fd158d28764a18a9902ae00ec0aa817300420c9c5f381a507f630924a1c08f143a2b1c5258a3114be06440da8943175e28fc6b78af3146204fc52f4a53897a0ef251fca1d158e023c51f8a4b96c2017c0124a3f967e28c40d58a5e946b06f45c54a31943a2b1c0478055000528760aa8157143a297c5188b6107fe0ff46128be7064e161c02d8fe7073e305451a802112c305cc4b04a35806a2582518ca1d14be023c02c8002943b023c4bf802500ce26324cdcdf90b06136426f806706b23f9c1ae839b093526361fe8be692ff2d840d88b8a92c70fdc7f34961835a2cfa4a1cb610372305248fc00501a5237685083349077017c0694837973606c45b84835971e06c45b2482b804a2ab4561882b0396087a415c1e900b62ad41b28aba905305540ab82b900e600840a987fa87f3019c1fc482787fe0ff45f5482386b2126a403cac3100e2fda3cfc79f168a072c5ae479f836206e45c3438d838e2d2210fc025000a290c10f8a3100be1e7c16082d3071a08047cf916e871b1e7c012821f1462018402f805d147e290c16982c9035e291c40f8a63044a0834330838c903f004c00a857d14cd1e7e012821f1462017c369ca3f148606cc52d438d9472) (ReplayFast.packedGroup 6 0x88c59bc589212d13de27b8ff2951b2cdc6d040af932a0bac0a984ff015e02845468a2e890718e450d84a7084a046424141058c5e13ec0824b51969a3af4132471186161c425a6c2650ac609a25a1c2eb020209ac01d815c820b04145a14b4984ce157c5514b4580ba04825a1c4b31f512d060e18ec6967f156c2aa85f09677327464181c319492ce626e84cf08cd2cde12f899295eb2bd4740912b196d2bd657a81b9038a399257acc85035a326a0c0c2e903022bd259ac5c90be52cce0e381cb03623b32553c42f0c8618845534b318c72046463f4b2986ca337a590c233052d2c7e71386891c4502b61748101015a057258dc03100e92c5e5898a4903922972589ca4516ea07345c44b0f80ae0482585c2cd03f52c1e2c6805f0341095612a82d896070ba40c0810104c92bfe119864b05312bee02b812695eb00c40fd4af380b2425a577c4a71f652bae08a827e947b13ec51e4ad784662b446d6868315d516de56b89ee8b6b18a46d0451f8b6e147c2da4aeb846636b4184868514712b9e2c2865695bf172440f4adb8b9607fa56bc19313892a760bc8a9c95ab132489b4ad38d0a077416c4ad185d2060c31682669597015403c4ac782aa08d47d64ac38826354a55fc5ff00512aee03181a08a07140c2724aa181fa04040104a99861608cc2ce8aa12002192c54c86550bb6177c14c829b071a40c400f8122956b168c0fe4ab185d20b3412a81fa955b0b3415f82d314f52aa608b89ec954f08dc304402980520872551c26704d200fc0c54aa1846e18848034a9d846a008254cc62d0cdd2a3607e802095131db4002803706ba0ef2541c22514de08a2533c16114ce058a53dcfb91d1a0b62539c03b1f3d29be02f909694cf00e405b4a638b3a17e2101c20304d9297e16c8fb903ba14fa52dc18303fd291e01e83468edb0efc3b683b4948701640ce425184a20b6251ec10502c922c627d88b0932b0bac4ca44db89b60fba51cc53f146a066c14c4203859a080a51ac6450c9e14fa517c2eb02c128ae2ee85e10a7d288e17c8fe28feb0e1c3fa40a1800e028244fc62f113d20ae27d882a943b15ac87043d185ba0f42028c05120e500b601690de94370bec87d481f85da207a3b5c0650ed527f61be9088843b00b410e49cd80ae41424cdc2df22a1265e17790a6932b13ec8854799864e1e6239fc0510e7d02be0a980ae88c7158423146bd80861af24c7c2e7131d25fe1d590ce8ef3019c3bc496b84b23a5c0fd496182c644ec05b48b182c2058c0428fd8913f08cc0828aa0906f141c18586ae906b13c420b851090570414317846890530ba40a980a71b5a133c0b248278c960a6a40fc6290d31173e27f81628223173c0884807861a178c35643eb8c8e42721f1c3e307d613923fac5470e4e4222231c04108c51e5e1d587968f0f106c85646e39896069c62446c19aca35dc0d58c4c843f05540ab821e8d6712e433a459f800a3f9a28ec05d01a50fde02a83f689bf0dac15c438d802a40e21acc0fb1189087e0b9803b004107e61f282588253000c011c12900461e7c0fc816b004a019c094802303f205ac012879f00be087c0e58ac317c6100c1fe8c190bd62fda10fc12900461e7c0fc816b004a017c5bd8aad08060ff45c785eb16fd07e60fc889f170d07e60e58786804704a4011821f1486296c0b589cc825317a4094816b0046087c0fc8359171e071c5d94359804604a40b5821f03f200941ac806709be017c201838c89bf28bc5bd438d9562071c55641f98cc20e34094816b004a00142a9818d0046087c0fc8b97038e06c45dc8b6d103e160c157851c871b008c094816b043e0094031806500ba0d6440f8835071a100c5bd81b116a10e3655681b115510b3e157812483f307e416484d90afa1acc094855302d60094002818d0046087c2c1835904ba35bc2be88350b02134426f866b0b320acc2349135106e29dc35089fc83f304a40b58025000a3e7c2a9818d002a05cc16784df071a09740fc451d85a60b2402f8229033d0e362a9812902d60094002818d002a008c10f817305a60b2416784df05360d6402f819f0452168c29f86210c110d661ac838d16890d660d881b516e507e6304914082d700ec0fc4129804612d40948a43147a06ec5238df9004606ec5238a6f1472136416484d109be19ac330849b14ae29ac35784770bde17a42888a630d4228aa094c023096a136426f8129165a2c2c6fc8afb0cd6198424d8b39168611dc59c84d909a217bc2ce81450a220e0c5114129838206f45b9851d02520b4c1649013225a0d62094c2c909b214743588b9b171e37e4581816b0b0605d42a982cf09be2e5c4cd86670ae61a845bd84a11726182418f847d0bfe153c094451d8b0605d4533866b0dc504a609488b10b3e14fa25ad16f168a45e459643338072037a059c6690d3500a636090b68047008c059802900aa0ccc583816715610cce01480b300b2015428e8167155206bc55641f98abe07e40c540298592008c160831109b21344012803100f601d41af80db005221ec41440b38592008c160831102aa055c02b802500620ccc05987f502ea39ac010832700ae055426c84df024601ec24b84b510f502ce02b802500620554091812100f61944059451d95fe06bc58143f781aa00920bdc36f0571008e01183f700aa016402d805715fe)) (q (ReplayFast.packedGroup 6 0x95c0df8d2284af016412b4907a15a00d401b81bf1a4101e62118417083a01e461a48db883a0ae203cc0790571113e83e875480f33ebc6988a7f15020d941b78d2f1a6600dc286850f00f20d04007844f1f461392243c423082e02e42f68d37090e34d40dc8d26890f107420b84230bd617b405c848705720dcc69244878846105c05c85ed0bd6107446d89070b0e3ab41aa800f000a14147d18a85152e2a542438d4906fa246c69e44878a1e121a542c37f070e2a4428784af06822a1c54284869523141469d8a931522246e1a08343051224562b08fa8920f350469c83871a7d236e69b8423082e02e42f685eb083a236c48a8d2d0b5e246c4c789069a5b352c0d98d2c9a6f108c20b80b90bda17ac20e90711a6d34e66a18d470846105c20e850f05720dfc69c825912c6348c4718d449a4b352c6a7836706e234f46a4896304b2143c6a68d2511c71a5c34481eb11c534de8a88d4f1a9634d46a081bd038e349469b8259010634f46a683670d12439448d5151839634c48a2c37305714506159903aa2770b940ae510788e615e431f433380660cca176c2ed09e6441a357c3070d5d2e5e12e8b969efb015c8574f5f9ebe3df46764495892a1d227becf4906fa3df27afd13b1a0e0d9c7af513b86c60dc466e513781520fca81bc57b206d44b6391874b082105fe1a58ce0805f00bc0bf512b89de1192650ccbd06c632fa645cca106c6327a644cc8906c6322a74cc3671d3144561728c18a21701640d04b8f80222e3a87dccff1a0e1a2468150e789de11942698514a1bf0b9c34c4fa989de12bc7d44a1b8462286a86ec30d0d59433e2c08354a13b017c8b94fb3860205a278dd09d06fe0dcc77f4aff855e2bfa54cc2af153102860a980a097a70bc47d9489f85f22f4a218c2eb113d08f611e84309dcf0b4c09485ab0582080223dc30108f52a7602e905084db0bac5508a9d04d93b7e0df81a71dbd398e32884969b0f33441bb8cfc9aff099c73182649af33b9c6bc8d87041a35fa773cee71e363b1285bc2bb053542ce2b0834688b3116413450a780ca0d6a851c58f0a7d291e1f68a46a14332f41b28cbea13b3c141b38f0e8acf3cb41b38f32830718b40c1420384060d020c1c1830acd41de839902199a241dc67e4ca3a04233f40d98ca2a11732dc6578365196102de00b8009016d42260768108a10305cc8404b1795ea09445c48a45162706e45a34a3d962e2c4a215c2eb147908de11b842a99370dfc7a54b17962e071c0e58bac96672ccc64d5073a0e63d641b38f76a10305dc0fe507786ca3382839c37306fe3cfa823c55f0ba140f624583f2a073096419f86bf0ac209aa2aac5550ab2099a810c1b103963b9280cd019068140762ab83448407010c101501985d6040401e815c96672ccc80c81b30392327280ccb33194a06bc66249b98a5226e2809c2eb153a09a413381731541401e27f83ee9d8f0d0c005853e8c47157c79d45518a4a1542215c6230855297e1748a5e9d233da47c3837319dd39be1178af49923157419f4a478aba291a11ac23504d92cee02d8257806a01e2128c25704a107060e08e6f192206b40e28b3a9cdf07040e681b71675324664381b91ccd07066488e6f0352070459d4e6f9d9a06ac6624c919d2239bc0da8c909d5f3abc76381ad038a328a763cc8f037239b2757ceaf19fa06ac772420385d200f402082029937401c75f8ec7039a326a803d007196e06dc6565007837206d477b4b2180ba017c5904ff580b603927f9cff311cd3b9e107820b1dcd3c6e1088f1a8b9f02a42e7427d85ee09f272fc5af05be397a7f9c22f11b13fb627d899697a7046c0b44b9d8c3e2e7227cc4f917a5085611782149fcb080401f9126842b074c10a4fe3846231227efd057213605727eac5530ab619ba7e9c2e521692aa608a8aa8983313ec0b1401b9832006c29f40cd800e00140664afb97422bea065c03500e9006e1c6801b01953ece2e686250d313eb627c84649d7b156c3184b6185f62d82746d0d711ea1a62734c0110219389e17391109c4718cc3364d678c86359a6bbcb8709c5359e32685ba8c0f162c3034c8d81f6111a5ffc52517fd312e17c830113e131260e982db0d712bae11882a715d530b61d78ffe8d270b743494c298a6241da37cc6d90df20932612c007002e043260ec99322760432088c2f102212da600c801316d1306600c801301952fee3248bfa84ff0a9c13f4c158b922e6c34c4c0f84760a62125c231049510c6218860898170bec5b086390232411a347c61509d603ec3474c0381f625c25ffc5270bcd286e08c8a1a97f712cc8374bf785c60c5a5f5c5c70d2d2f9e2e9822c97c7189434b4bdf8b0214fa5edc2bd05352f4e3138696979f064405f822294370bec31c904714352f2e0fd8baf8abe2eba5e3c19904452f0e0fe8bbf80762eee2ac818c977308ec5d9c61f08552ebe01a818c94df160c5374bab8c5619da5d2c0431fa52e86004801100e92e76315853e973708040fe8b978076359a5c9c03b007209925c7c00502112e2e114822500be40f25c3c00f000a02da5c1cb65006a09925bfc2a913c92dee534868914c12dde1ff86a696e712c42148b7186723f520c2c101030a09aa5b6c063044d2da6066914496cb09945a6818a96c318e43544b5d846618b43108a3896b31a148454b558452) (ReplayFast.packedGroup 6 0x305c2af88bf031a2d7c00480050516049a61dc6690af2151c5ec877d0eba03cc0e58c3b043a2e5261dc1cb15b130e62708bc9075e30de52681cb16f12f8625e8d2097b303cc2c94ba994d228dc2d6c72704390cc607985250abe362c1988a6903722daa198c5470bfe164c3be875d0f22311419b83310c2e16b45304b85a0fa1cfa5bdc1cb17092c662708b19181a2d6e5d481c917092c662708b11947a2266079889895272e7c0e48b78947f00d45e285470af203cc26784dd0632119460985930efa1dec3ae901f1a3a1cfc576902b163122fe5c480f30e3e407c39f81b1163a297401a83af20cd13862ce835381e60ae2140c2d505860d4a0f4c5990a7d03ce0f4835f147e096445f828109c2165407944e189c20db41b38bc089c329541b08a4c81e707a41af8a3f04b222fc0798c35050215645ec866b0cca05cc34186850a7e0b0c165867f0bde0c4c2708b7b110122fe0f4835f147e096407982810ab230d432f8c390d0a1a0c33f868102e629445de837917ba17b45f68bf30d422a4c2c1853f0cca17bc45f8bef0d122fa2549c1e906be28fc12c80f314a230dc0d88b7c947f0a0454989630b062e941af848b03d203cc51f8d6f0e422c445ad8a59029e29225adc371175206d45ad4b1194a22d4c0da8ba295270fbc20b83ef08360b2c1618317121d13861b38b79038e2e7a1f7c4e1099e0fc40b583ee947f0b0c26782d109ba18bc51f846885030a040f480f306be241c52e8be509160dc461d845b027e2bc2140c0f303d226b41af848b05022a4c528836f09762962549c373070e2f8422d813f15c926b661e8a5106ca2932140c281121e26b41658bf6935b0a044698281121e0b0c16584cf02c23f7c12d8310850303cc0f48a9306be0b5416189ad186a1af412c80ab05012a4e8148a5506e62f724d6c0f303d240a44d6837306ca29345b78a54935b03cc0f4902914a22f741bf8b6f17790d4e06d820083d326b402a80f303d20054342868302e634ac549835317ba2af45f28559162214fa1a9c9ad01e607a46958a93002a1a14341817306a615642ca853e9a570d7c35e82591a4b349403e4b118afa2c42692c2d5058643ca588c3ff17d926a61fd8acc83d326b402a805700b203cc1af82d5058601f406d8b1113520d9461986bd03d20802619cb4f03662de25b7c0e90d7926a607989ad00aa016402b835f00fa036c58882cb05aa088c00a86850d060b0c26b84dd02e62dbc58e8b051ece1564100853f03d215fc2be8b0d09420d8c4d4866b16312dbe58886850d0605cc5b78b5f1556156429f857d08062d9a5b7cb1105960b5411186850d06135c16884dd02e6059c5628aaf0ab214fc2bf857d054212845678c3315992c4655e8167162126a616582d1054226a45918403154926a64d48aab035e2aca4d4cd2516962dbc5b3847d04ee083c4d44d25880606bc5da49ad806a0d7c03d4895974607245be435397920d845fc40f386be03cc69283528c6b0b541618187031a157c10043579676208416a82c317921af4879825881e703cc41083571792181e41081730aca348c693435781e60d7c0e581b906ae41c45a7435782e615946918b4686a705cc0798a4d0aca0a5e6918a411042225452e40f3864e1a1416a84e10d060b5c26b82cb099e1a041688173063a0d5c2a3837f052e348c303853f0ad2161c079804700ca018402d835314760a841168a33148229b45328279042205b44d489ad032e175431a906281e70d5c1bf8173052e348c1af837701e634a6520889583662912079c173064e348c16a84e105a2137401a8b3b0316419c85780f30042026c04680d9091b2e040d98b56852f0d5c1bd837f06be158c2af85250a8e0c7416582d104de43bc023806500ce016c51d8a4114b229845348a330ae2225453285a1042234a45368663052e1232694c16d0bfe09e429186e9032d0d5e410835714ba0d7c692c05b21d920860b9855917bd0d5e1be837906be2fe4606882106ae34943b08d2796be06c45c44d258cc60b2c1689071054120861af8357175a0b2c1688821036a2d7a246c6830d02162c24648218ec220843bc4d238d0a1a0c19390a28b5b16b4000877688b3122c22d84589a4300fc8154d1d86ca0872622c54706fe4232074c04305aa0b0c07448958d0a0b5416586810b0e1ee411185e681d303a444a820097bf1a14341832717bd310622c848a987f0f5419a448d891a195a61ec37306fe2ef261dcc0d06e62962619c27908fa30ca5eccbd906ce29c261cca6d17e20d9c5eb4c3794822d4c1b38b4e986b30d452c8be106ce2f1261acc35149a0dc45de4c3586c60df45284c33841a26a2618c48f1f252a56326849695272a4c1b5837717792a4e5ee836517812a461228200950f0e7415c4a8596ae014c5ee4a7f87320ae24b1c6850d0605cc19285650a7d246e2b7857116a5241e5f28bc906ce2972471c5470a8a2f5246ec3cd0a96236e46e8410890f0b9c34d4079883a105c21185ed0172121c03c807d187901e62438423082e02e42f5841d00f2241c46d8c3f188a246c61c836506de30dc61d82590a1e258c61888e31881246e83881b31865241e483841d0846105c05c848700f2236c7d7891b04b206fc0d98d1c9237246c1b281b31a51246e0d98d2a920f10747d78423082e02e424380790572246c1b289069237))) (q (q (ReplayFast.packedGroup 6 0x3014097825b00522ba2097c02d17ba20842238bf88053151c10e80290eba148486d402d805a150409781e917f20cc460283af0719111e5d381c917010ebe079816b0abe2e040e581c9036629545d38b57006a432488c8635180e1534574438d805a07a42fa812f005a15040f48bf90a8e15bc0798b81039607240d98a55174e2d5c8648589180e362c5c28b1486632e040e581c914aa0c645d341e9825e00b40f48263088e2ba20f4c02d025e03cc2ac83310bd230042018ac10d0a1a0c0b981e90b06017c84b853f001a063415782c305960e320f4c12f005a301419885e918022e042a080f305aa0b2c26784dd16ae089410681af174e35bc574846d088226cc41f81e8866300b42fb812f005a2ff42ac80f30d0a0b5434182c3059605cc2be853f001a3e7c1008c0906620e36189859d10c50cc60978541005a133c33f84dd1ade2e5c574846d180a110434488a4825f150401683ef01e61a143418173025e0cc42ac857d071a14fc0068f9f0bd20b541618201075e0f342d643af971a0ebc0d28b630362298421ec0d516350cc62a0843d079a0f3c1988c1702d62a5a198c12f0a8210f41e787af0fea05ac19847f5825e150421e83cf0fe910f6097843d110a05ac54b83fd0f5e29d2442c43d025e22145c48a9707fa2b140d28b5f0362032c52e4885825e10f43fac7af07fa15bc0798ac90e4a2abc2c481cb039228cc55990c91b162b3c55290e30e7d1ebe0d287930f5e2d1c0e580cb14811ebe0dc81b3019629123c9ca81036629f221ec54107fa00ac09780f30eaa2e2421e8ac5034a2d7a21ec54101e606c40d78a5d175a0c6421e88da8e4b2b1455781b3155504be2a0802d07de03cc342867f02e60fec0978c2702d6157c2e88a9f079e1c9460d87558ade1eba392c6830b5a16548a145ad8b3a2212097c3fb0a8203cc2a583cd0b5a299401383350eba1df43928b91038e06c45da8b671ade37e457b812f16451c9660d856f21c116b62d583fb005a17d416a82c31ece0ff4566820101970154065454d84822afa2a0c02d178216b45e4854d179a17a42a0454d805a2f042a0854d0b5616b45e485590d0a0b5434182c302e615f429f800d031608042d68bc90ab21a0c342857d034a2d3c1c68b7903622934065c0d501951536016854d178116b60168bc107f60ff45e88ab9034a30ca2a6c3fd157115061fd8bd0888f19943338bf502922e9a0f4c6850d0605cc0f4443d8a8e153460f43bb805630fa1d7c3fd15910cc61fe8a74840b1094755844683d315640f4402d86621384016820514ba0ebc131814715e10ebe2708205179200b452e8331183e27f438f901f1fde04ec6108b1d1cd6349a102c02d186e138419884a3005a1a0c33f8a3d040a158c13182ad84ba2ce4318420589c20cc4016856f147a151c07982050abe44645d481cb0fea2e52102c33109461374267846509c200b41a483bb0ade03cc1028a6903962e52102c13d0cfe10ec51086890fea29c209eca6103962e32016c33109c200b41318319027a0ab41028add03922b62156c4e1066200b41318319152604f2102c0f309c20cc40168263063204f42b78204827b128c59c8bc915e210f425182c309ae0b2c26783150a2a2822016c3310946138426784dd08ca0ebc5e48c1f005a2eb409e8b1d055a052457842ad80ae00d416184cf019602f406d8162827b04f45d6402d8a9a03cc2278af1005a1c7c80f82ad02662c72156c03501e60b5416182cb099e015c3c98d7516be01ec06d9037083e058c31a8471024a0ab44ad43af8662128c26e84cf08ca00d407982d5059615bc47183af17aa15043aa8b250b5a1e4c5b581b3172916b61d785ac8a8303cc395875d005a2be42d6844fa232096c2a0855f0502426a1d7c8e30ade0cc4079844f075e1c923b8c771169607245a34771836e06cc5ba47258e4a2c040d98b048e4b00d402b87711ae90ebe19888e30ade128c26e84cf08ca03cc02c83af0e4a1d543978769117e10ec21f8bd715c217fc883827104ee2bcc5cf8525223122fe23a84d70692128c26e8497006a03cc45f472589ae0d2419884a309ba133c23288e3075e125c02c803501e60b5416587250f262c9c5868473087622fe50f8899884201d23c9c0591aea0a2c06c8b5514851c9619884a311c60ebc2708672875f15bc19880f3219239ac1d787551612072458243af8ade03cc83e433186621c945ad8353075e0cc42708a3c8e4b0cc42708b11181916b65db81c917290cc62d683310e4a1384610889914da072c5cc47258cc616b230bc3af050201f22d6c4e1069230342b78c0d0c2e16b45bd8a588b5b2f1407984cf09ba00d418c8465182616b457690af04b639a22d6c5470b59185e5e28c0d0a8e03cc26784dd08420eec18c8465182615042d68aec8a8300d412d8ba102190cc6270834916320d4c1988c0d147e0eea198c353163215e4270831f01e619a41d78c390a82297453485470b261df43bd875d203e347439f8a371476446469084350661150658c8353187215e427080f30c2e44642a0872517b21df43bd875d203e423439f84351a42072c58247258cd215e40798c1f0bfe2f8458e873f08fa1cbc3b481150c7d185e58c8353187219a42bc84e101e630ec60f8af10a9a17fc10e84410e3e1c9480f87930e7e25ec58e84710052185c61182410d12) (ReplayFast.packedGroup 6 0x15142c985cb0ef62fa45b1804b203e014c84140958bfe420c81f861a810700b401480010aca1af426784dd025e0eac1d48c1701060c6488c84690b9630ba041c02d000204bc1d58b89012a2f942b283250d0a1a0c5d681af16be40c4041412f800209640168d250d790256000832d07260d5a016c001005a025409786070002258c5f2858316fa06c45a9412f812a00b40b78173000215946918591025e0256000802d0aca05cc14b8a50805b10343428001064a1a0c2b2802d2062258c2c185f8805b00044b1802d069200a420686bd027a15f460b85cb012a096209ec02900021af41fd8c27183616742e58258825f05b45d2402d8b2200045d2816d1a5100a6206800112c616ac01681c7025e00a4528802d038e04bc52e8a45027a00b409780010aca0c943428683206206d2097c1c700021af42d582d5058608044b1825b03d216241168be5025e2df2116c1e900021af42d582d50586080412b89630b12071c1fe872483d3000435e85ab05aa0b0c100822d04ae07a2116c0010d7a16ac16a82c30402096c1168bec84b7000435e8393167602ac12c422d8b56000435e82d505860804000822d07260ffc55e825780aa10f2116c0010d7a09640558b3b0459071e00086bd0b560b541618201005a258c410857d038e0eac4bf80ab00f907a61fe89a8838f29440dac3fb14c9032e7fd8ba4805b16ac065840d0002258c016800112c61654035840d01e60ef415c4171a23211a20b6c06b05aa0b5c1658a3d03962c5a065c00106a616ac25e900f185d02565298c2e81070fec60d402d904200a62c385f480030004206802900d600b441080830b1e019c838835d09720efa041c029005a208412b8d26805b00b40418029005a2ef40138001081a0fbc07981730ab202545f4854b079a0cd43918785019607942d981c717d9032e0168bbd000202545f483cd0052009c079854b066a1c7c2ac831d0d0a1a0c0b990691f3e003429f858302da2d4c5f781b504ba2e8a014c001081a0fbc01680f305aa0b0c0b980290ab220845de8a511ece02545f48201079a071c5f680cb02e1071e34286830afa16b429f4095805a20845de8559000210341f780f30d0a1a0c340817302d617a45458bed079e2fcc2d6853f0afe165c22f8bf0805300a404a417187fe2af204ac02d010700045f28083005a2ef42a38001081a0fbc079816b06622a2c5be81e500560f3c6d587230eba1b443be8095157a04bc0d28bed0ad6164a097c1b316a500a60b9812f02e200a4530855f1a4634a209ec1b3148100a6000840d00b600a40e381e9184e161c5c681b316c607245d8813d0eda3aa20f4c3270d0a1a0c0b9855f1a4614fc2c38b9103662d9a014c17300522f342af8d23186500a6079856b0002151c2c9877d0eba36ac02d803502e600a40b5855f1a461e4a014ca9b00520ffc56441c781e62a1a0b8c12f064e000420683ef01e61a1416a86830596133c26e8173182e2f2452e816b0abe2a5c691853f17120f3c5af85871836089410689b1073a0d3c0d78c0d137a2eb425381e908ca26ea09ec4d709ba1174411412f800216ac041c40d0bf500a606a8074800300b400080290b56020c0978171027a2f920b8c82114a20ec47b385ed050208b45f6412f81060004014802d01e61a1434184cf0cfe13740b9812f177a2f9418e854b0ab205c46b781e915ca11b45f7821d08821c7c0b6853f114a1a245f9416d8ad215f42bf858317da2fc45a985a10bfe05b435d4171805a2e8c01681c716f904be000808310422e240358a3d0362096c5af4083800205c42c8802d010622541568a3c810704bc1568a4504b6020a097c0290a8600b40798a51025e1d743be85930ada246c8648bf082e300b40b7800102e2096c12bc1cb162505c6035817083d31a0c33f856304c607a2116c0350ba603cc16a82cb04ae2b2c5a98abd045a084447442ad81e629fa12dc4d709ba163c3b0806708ba0a347f3835d072a126a0b8c591147904be0168bbd005216ac07984cf09ba0c645f7821d15ca113c12d84650c2e426a014c02d01e604bc5de8be90abe2df42f78be502e2294401a818d048207245d1831904b62fbc0148ae482e317bc5f2816f83962df2097c173104204bc60b855f1a462e245af81b1027b297401a805b073201ea097c173025e348c2af9071073204f2097c0f301062d1c0dc8a7f1489020e07981b3039629fc5204001805a05cc5ee882117f200045fe855f1a461232000c02d17ba20845fc8447005a2f744108bf9025e301404181e51782151c0798679055a2d5c3b0806708ba09c41468b15180e17fc2b6800118022e042c9877b212a18fc23884771d522fd41ce81cb14a900062b685ff0a8e0c742d08a1d20b21df43bd86a30f061d743bb90950b6616c40b7800102e218fc1e583d30d161c5c19b42ad805a2f744108bf903662e02097c02d17ba20845fc86830cfe05cc2b182631a4604bc0f4c669055904be5ab81b7174d020e0168bdd10422fe41f780f305860b440b9812f151e0cc45fe81e9180a158c131808321ae348c5c18b57037229520f4c1e9088d0cc6342867f208d07a65e0854707aa0eec3ae877d06620e3433181e8871b182c5e084cf0cfe13745fa84650876289a198c689181107a6603856d0b2504be0168bdd10422fe45e080f30076415c0c582410ac6)) (q (ReplayFast.packedGroup 6 0x179a26ec1bd034e06fc652448d891a1ffc29c852b0ba20d3c0f485fb093f19ac03f448d8ffe14e429982e7220242d42f344879cce39dc0d88c8688db3afc0d68ef688bf0d843aa445d81a6039222cc5b5183904f609e8862889f3cdc79583651e61111e78b8f0106ca3c2a220d1010bcd10f606585e6887726b44834413822e35721f7c3ef10e50ebe17783ae87df0d2c4314329864e0c9419489d106ca0f4e1b98cce86530c9c1928f3d03963daa021c329064a17b42f49006805b010c01643cd97b644421e5c6610bf50d3e43d881705ca444442e83cb0a66007c00a831702420c1484b8115108a064c3f58e03069e08bc41843cba21221ea1ddc0a701c50ebe0538fb6874717244f343a18b8e279a1caceab08890d4e28082f313ce454c1a9438d85e2172434c435785e224621a9c5c912c10d3e00f800d05de029c7f6810d02b90cde2e48966866b167403d433198a631540d38c5082cb0bcc0b2432b89fe264218cc2330616209a156d0a106e60dfc79442979d0e39d40d88c94850b16742fd428186162bfa131c4d90a29097600a800d20820092116c15309ea05ba0f4c519083a07a20fcc1bf034e3b920f4c02f05710636182902682e313d428a416d9e1e0dec77f413d90ce0cbc436402f805e0d7c00a800d00f504ae7868f1906ca3c0a017c02f027a04ac0de816c82570c94193802f0a5614cc09e812b14ee30d400a800d202a05c41b381b11dad05c619281b11da105b6095802f064e0c9474c8e9e827b04ac0178327064a04f4781412b805e0df41b88325064e043c53b8c35002a003477f81b1037a3b3c8178e94821f41cc1b8838706fa3d02026c50909c900be026868702da14ac00f800d064a04ac0b88cd1050217bc2f689e7103e33fc65a8d01031a043c2a585a1191e317c0f585b10f121b1401781bb048e330c3338d0282e30134193832502da14ac00681e90bde05c440f818d0cce322465081f906c606ec65741f9837632c20f4c327064a09740bfc36306de334a0b8c171009a04ac0fc816d0a6614ac1938015001a0c9419585ef103e1a5c0c684c91912125c0f48661212e32840d48c8a8257189c131404d82da05c4193822d11760134455817f11560c9c192812b0bda0d2c12e412b91560c9c00f8015064a400442e812b023631cc1b18c70845b05c445a8327064a3d7c0b68285045a0d8c1b78cd30bde17b466a8cd70d121a8466c865919b50a160b888b5064e0c947af816d050217bc2f690fb1a0219643508d04845b0c9c1928ccd06f6338c2f785ed19ca339c34486a119d21964675416d82da08b2140c327064a4082131c32506563eb20fcc8ab094a228a026c509009905c6192817103f20dc41b1832702da0dbc669832b08461f5c03f834b0fce1414330849684bb333412dc37b19c507e60b88327029a293c193832502e205b42118c35199a096c25487e682e30c941938c3503f208b41318423064e0c9412e8f3f20e6105c3ef87d7065e01fc3f1866702e1097612e84f508461f3212ec32906561394282842304b9098e1938ce1064a334461a81f904c6108c116426384b609761a587e684b743d428287e31f6a0cbc27887de845b0c9c192822d19a233841b08cee845b0c9c192822d06da0de479f422d864e0c947a583671ed107e6193832514ee295a0f4c3270656398a0e3c4f1217505b60b68327064a071a0e5c37f1651071e0e38ccd06d2333a0e3c37506c6337a0b6c37d02d906de1709140809b0c9c195804c836b0b8418b4171864a0cac895416f8d02141c7da416d864e0c941c183711e7904f61b38f0c825f36ac1bb872681e70a1485f40e981b62c6a065c2e52201025678d908a8107291c2318164808706fc01681c31de500b679b81bb1e2d00a62798486800300a40218001174e2e0427081c917f10006016802900862fd40008ba50482258c2b286bd01e6133c26e825d223230142348ae9185e10fc0418bf90a8a354c2c385890b0a2f745428095180d020e0168001174a09742b29119099e1374234848b0b32258a021c04300022e94041862f0195020e000802d0106159488c84cf09ba11a424580cb882630ba041c00100860e8c1d28a3c8087000416185650d7a0b540fc8a90805b00045d282c305a200b402183a108b1010e041802900862fe2041c02d00022e9416182d1074e1c8462040438052020c0218c04810700b40148ba7000241ac0e68a54808700b40148ba70002258c5d286bd05860b44305826908b6122c6178043180216240db8b56808716442e98ac2805b00a400089630ad22e94079825d0086020c60285450b26020c0148001174a0974602804312c600b42c68c070a8a17fc2b282410efa1e4430d8435204629540e58b8081072dbc00040438002258c016858300521af40748bf8805b00a400086bd01d200b43358bf8805b00a400086bd01d21232014c0010d7a010c206802d00520ea412c807b00fa015405580e28053020c0008963025e00a42c68770805304bc01480830b22032c000412f805200b40008565099e137418c81708053020c2c880010d7a159419286850d06122c617802920622b0a014c001185e122c04185910d7a2b0c0008c2f0aca00b481180290d7a04bc2e58c10825f00042b2802d093e258c2c28c2f010600a42b486bd01e604bc18c8770825f04bc2e58c2a825f) (ReplayFast.packedGroup 6 0x7408387f102ea05cc404868910aa05f46d48da703623142404cdb303d636f2198c33103d604fc64c4331827e32ea14bc29706623b240d58cb88ff3002c00983348fb304a47dc82e105ca107a318d0e91cd911a60ba81731b52369c0d98dae88cf32b40d58ebe804705dc0bc82e32102008c16c441f8486204a198c1bd034e32aa121c52d02ea002c00e853d02e611a43ec84670c62043420f9055068a43f440482430ff22134037833090131f64005801d08ce043487e8808848703ec41184ab00de14d4009817318be12dc1ad8242904705d40b988890c2a319c6d881ab1b6d107e005801300f6107c03a48178282313a400c801028605340a78c5690032004661814118bd20060a5813f1b81119e82a801d21f2134c25d851909de14ec29a852d001614f4400810708ce105c38b48018fb212ec28c852d2006091487390f50a6a44fc005801300ee0ae41ae807f0cce043c04a902102ea05cc26e8c88883f107c37747d988d221f442487d30fb213d429a852d0016004c00e853d20aa446c882885f09760d744378631021a21a41a580fb0c2a37623ecc4690a6a14b40058013003a14f408388490fa621f482a911b084612ec25b863106b614b400583451002202407d86151bb2373c1b08de28fa3144429a8013083a3f9a3e4c63904fd11a623484bb096e12fc3e487d10572004c29a835b0a5a002c1a2853d003a10cc08684f30cfe208c0358c1d0ff2203c40b8ae30fb1208e15c852d00160d1400e810d183a208c3fcc0fb0ff1208e009853506b6002c411807b18b51f6629d80190fb1208e009800b104601ec62c4823802614d41ad800b065e208c20c807b101d208e1a5888e8fb3143489e47d188d212fc3e887d8902f0dcc1b38dcd029619ac6df424398b63164628836518c219ac3328c570486319a3e8c469003a12ec25f800b002601dc3e48535096e0d6c2968345021a1f4403780fb0556316c62c8c5706ca19ac630480f901e205c6e983791b8d205e1b3836d1b91203e62d8c5906c231723e4c4690976007460e880888d311a44a9801d183911a600e800b020e11a440b84f300261f2440480fb104a44144078123022e3662234c4f30c4e11a441190ea904b12ac2538801101e107c82d4823904613cc296800b0c4e11a423584d306861074288482389f2189c1f2846a90430d2c15c445788ae37dc74f4817803a205c60e87f8902f13cc005801d0c4e254c083871e8fff14245fd47f5801600740bc817304ce099431781088fd705d40bc865105311f9e1828b6884ff08c413f46b18b721f9c35884c909aa3f2c15f85a88fcf0aec1638fcb099a16a23f1c17f19991f7e29f87270afa0ed205ac00f000a02d23ebc23320a51f3633d84eb0e2513161ec84c50889179632385e521b91b4600b80110da11ebe1a584808f4f141c357479d8a121aaa3c9c5ab12cd1e3627a91048f1313d48874785883e14623bbc7510db509ce13b82731d9509d671482751c05021604280390019181e29782af046614c429286068ee3192c41b475580c23fa2393c5a30b0e14fa392c50521311c8e27884190a2d1c7e87c84bb0f3900360068d148e2f003476346d1801a404a136c00d04d91b160068a5e8d77003455046a3801a2e7234ec00d1acd1a5e0068b5c815f0034057468b801a29ea33cc00d155919660068ad68c6b003445843eb801a0faa30bc00d2285181e0068a388bfb003451545bb801a28d22d9c00d1b1116b600690248b3300342dd458f801a3f6204dc00d0135163600690a88aff0034818453f801a14fa010c00d004115b67f3852f078d0e467f58005072115a628486490d55159606c8aca8ac70abc7fc455988b63ac22a6c5cf12b5150e01b83408a83010480e45398b062bca299c001165d14ae1c082b88343016429281a0893f06fc24f4521836600040df8b2a893f069c5af448d86ee0ae2236c033203510f621484af08c90fbe006830903b208cc6d68ac702ae3b9c5c9802116422f1a1a7c2cd057e0992199cd7302890c9600680a30f4d087e6c88c57025a31ba0f4c00d0666008404c8106827b00342af85fc8087003410f8024805f002482f401f8ea21cea006c00d00861f5a00ac2f10b921a72006c34f00861ffc02181e9005e12dc4398117003e005409184bb06be14e4295800d064a13d4894876f104a02a4433813d07de174471f85af110110ee28386aa825f151c09743ef803e11620f4c34f03d20ca625f82b8864f0c147de425d814e07ea116c42114c5010e021834e838f1e340e381bb037e069c76641c788da06a45a04043808607a4287822c82df0dac1c28ccc8087010c211816f0f99010e02181c703d105be0a9816f1f6a07a4286822d8086071e24f85f882df0b941658316808714e4299834f02de08b421e834f02de13d40218517069e05bc27a815300863ed420e81c710c5010e12e834f0a0a007c00a812303d214340b78327064a12fc25d82b907de045c71c8e4306ee04f40218e4684bb0d3c2828872838f0d3c1938015001a0c942f6842300ee10ea0b7c7ff04ba0d3c20b81c70b960034295832509e214cc29c85ab025205bc2f3910105c2063c03f85e903d20c9c00a84bf056201ec84b82b9065235cc26e809484bb1ffc246834f03d2108c287850d04ba3ed416584e185860c5a246c7ff0a7214cc24691212246))))) (q (q (q (ReplayFast.packedGroup 6 0x13d4860900302a616ec2d688af113a1a04283831b210a1e2442884508b7716ec2ccc86b097616622ddc5fd0b76380440545bb8b76045c18082e50a32444425184bb083e21643af86c70c721c343de86a90f92176442781b7107917f621185bb0cfa41543e587db0fc2105c4a984a9022e1f743f684ed08d116ee2d6889d0976446c3f245b38cfa11a22d6c4b70b59007e27483d9003e11122d6c50502e2446c3e54599a2361f52234c323063e11a22c7c61d020d14fe27a842320aa02a419589170e45034601e80d08a7b0d547f48525000a0d0a29dc343087914d625282b88a5b0d746b544c3806e016c03b44878ada001c1a1446986ba1d5c24044679bda0f6222ec3230642129c3e68757083d113643287d5134e1ff2224c31d0052182c1f580f521fa11068aa8804883f0c8c18f811709010fbe206851887d71124261844c83f307e4318423983b20af411c81fd1f6e00ec00943e583b22e6a1aec32106461c4a19ac3e519210c9e2e485f6864b077c046429785de058a005c00b10910216005808484e7002c393426d80161f7a132c00b0c0d090e00583ee843b002c19241e9801607a2006c00b001906f60058bde835f002c13641a980161aea0c6c00b0d4505e6005869c82ef002c34b40af801602ba0bac00b0cb105ce00586348243002c1f541098016185a083c00b0bf903a600585ba8137002c2d94023801616b2010c00b0b310076005858e8037002c04d4019801614fa009c0210017002c3ec81070c2621da005c109020e0b8c84085ab0252206429d85350016004c00c807500f611041164019821214ec29a852d0a7a006400e87e700350076084810702ee05cc12e8813083d0066084810705c64204011911110b600640ba8173031a03a400e812109ba03942f58841032639ca090c10705c642042f780e4803b0064084810705c64444083817302ea03a40c682e32102007410587ce803b004c00e812102ea05e426e81bd0bd231ac654820f0f2505e60ba817302ce37ba011c109090e008a074c6e3036206f46b1402380fe042200cc109020e0b8c84085ab02522064444853b0a6a05d4009817300322bd414b80e90046225200cc109020e0b8c840853b0a6a14b40ba853d02e617a419387f90032006c44c86c0803304240ba87f9020e0b8c84085e9064e17bc009801908b904260ba817302f2071c084859d1146217c233806f035e06ec641417990ee1fec12182eb0a7614b40bb81730fa609742e785d104c904260bc8175002605cc0848af5215e415443b4109843a06a40bc800b0026007433386610cd621dc1218505106a0abc23481210212127427a87d0843b06a40ba8173038e21dc2ce88a308ce08743f582bb0f1a1fd210ec2a910ad06a64378877048606a415782cf0439099621188850bf5087629a801306ba05d40b98857023637c47018e1b035a08742ce8e20835314d4009835d02ea05cc0e381a90b3a087642f834b10dd06a60ba81731cf63b040d48ef082f321dc10e8013003a090c525824302f205cc13282eb0ff5087643b817502e6087457a82730016004c03a878500f509ce005801300f612fc43b421d82ea0874335865f053a09cc42b421d82ea05cc19a8dbb1cfe3b1470f81ab035232d477a88a30cce0d7c1d5839f1e3a3c0c786821d0cc23c7a19ac1750016004c0b988a51b5236d40d5833518a922963fc8133028e31b2451c00b002601ea44cc0c50f9d22562f385f8911f13cc8a3488982ee05cc8588106910b21dc3358518910328944408ee903563422440c1c5035a329a43ec2eb0b9d21ee753815c90e7141425b88348feb1fd4121486d84621ae2404c48909c9121e159824288cf05d40b984871012119a235c6bd007e11aa434c5f90b4617ea149c29305220b62433c35f0ade164a431c0370752423a42ec525068521562cd8baa898f13b41e084c690a302241f08fa28e7f105c28c421d8e7e41fc10e484d806a423a424c15501363b9a1f9cba507e500b601681448d2f0abc34b417f86e205fa0e5c37703951c961538a1a895f12bc39246d180121b4221ec4ef08790c6615783188cf30b1c33c484582ea348a41fc3991f5d20de0008afc9067000459e469786121a5a101cc910405196615786589063265480c425180020942416c2f915d519e616a8678904f08ec3044825860e08aa3ecc2f10fb1208e0558ada903305dc0bc8681060e0b62409c2e305661fd212ec2ef04b920260ba81730fe3121c0d381bd19391f662e4908080470c140114793822a20ca219c43321791c5e2f582268c270bb4121460f8c26183c29144698a7614d4296853d09de10f4234841d0e2d098e26882628d1f141c4da44fd84621a3a270c4fd17d511a628284af0a2109d66cc8e5b048e37ea0b2c50102c9041e884810684e711a413982751c2d09ce13c82731d7d11a677e82731c510cc62ec80c51281041e1218107060a0c0c18382f5105a22dc42d884110a208c433e8c490e0a045415382e1832609ea083c4e1020d0a5e0ba8173052e2e2459781ad168d0a5e0ba81730a42127c59e410782ee05e408382e705b213443c98128820f1f6408385ab0ff217ec0058013113201ea083c7d9062e01fc17282e100160074198810702ea05cc14b86670cd22bd426e8ca3028611a2198c8090fe20cc43448818866305cc19848098016) (q (ReplayFast.packedGroup 6 0x190e264907a885f10bc329882683f307e473f8ec5035a3c6219dc643067519665e182008c6b132c2648a948677193432e833a8c6300dc859433b86761a62271c921092d02d605a84e28acf17e443485e6855b0ab42b346178402157c0fd46138332047c394460f9f7e1a4a303c38706f6333a2dfc18d0b7d17f601b83bc8b9f17e42fb85950211060e101818289b7132c26d4203867e158410145cd8852125c032906e8b7f12cc324866d0b3a12cc21485090c921ffc3ce8fb1092d16ee2ca85ed150507fe24581fe86b30d64467453785de058211fc537047e419229bc5310a6e41922d6c11f023a004a2ccc4cb21e1097e336825f0ce90956000825487a727440e583d31e7908fe11f8ad28a6b1334046452d806605921dbc42f0c110d461a883b689fb0a9c27e4523858e2e6a079c0f308ba041c112410d8022001408643e585e217241f2838c88ff178c35889b50992201c3238641085a008c5f1446997a60482216c12121b90c8e216832283ef0abc0fb433b8b9a16fc00c4045867601120e0c07d038111763418ffc803f007c307444d803e1b0a225c01f0a4511262fc85951505110e1719110888313ac30a8692883f0ed41f4c58b0ed90f766a886bf0f490e5648683951fa623421cac8d122120e5446f88f705ca444418b8903024a0c1408a8fdf11da05f41178df0872b442447b892911a20c04172911100fe448448182a311da045411881931fc209ea11cc10904710a46546807e824f191c21d40ef852203bc031812686bb061c86b846a864703fc5b8432185e2044419f8c910ac21a6218fc66f0b36209c00c431d831a19bc2cd8bb9003102c62ed86b0803f007c058835d11420e5400f832111660d74450831d10a6442443c431d89d619ec00f831d064603ec30a844b0e9a16ec18f4321803e20541d0801f06ba22840588321072b129c454432186ba107c00f88931142205419085bb1172111404d432193ce16ac6d0860b063a0c8c19087370e9a0f74225808f01ea05921aec01f072a22cc1f487e9011e19ec00f8815063a0c8c19080a9014e224c220835c87d3007c40a84fb1f8a21e218fc31f11710e5600f895310290c1e177911c81630c1c221801f07d222cc43c80b1105e19f400f831d06460c843f48fc7112611042d787150e6e0f740478fc5227613ec07a83948163007c43c867d01621fa47f680a722ae0e521f4c01f10f2264c07a867d003e1fa47e39103072b007c18e83230642228420f839486bb1c54417873707d10c1e183801f089222a44128878863f142400f831f064226d42b488430ba603141ae87430815112600f88b8888b177c2b44443803e2052220c01f09da224a20fc01f114213a444943e98b5e0f72183c307003e205445083e911723f4c43c43eb803a402a1f4c67d09f6007c08b846910f23f143f480a9112613b44a988b2860f107c22e87570e9e007c18e88151166264c07a8da10c160faa00fc44d0b5a0fa400f88af102211143d3830708fd007e22483e9088211342cc8443103a13d480190c105ca023c07a801f1136173c3f7401f863a0c8c190801e888711242208443089911fe3318f2688930fa42cc905509461114252888d0f12200a222c3e90b5a22bc3c4881088870c6c23f87a687d314b433e859920aa0fa42218803094a184a221c44d088613c486080f507d214b42cc9055063a0c8c2dd874d0a6a1112221c3e90a5a11042cc9055088611242fe8883100a129427a86168bfb0fa4220844d063a0c842dd873707ae0f642d585af011e400c3f982e31d662fda224c44d063a0c8444b881b2006023c1ec85bb0e6d110e296859920aa14d422680290c16166418e83230c0e110a1f4c52d07d2166427584e9089a0c7c19085fd100a225c065844910721d3406285d90e82102a2fec44d0b3213ac8aa881b1f8e1fb22d9c1d30de90fa62cc84eb09d2415425184a50a32222c40183e9110514b633e844d0b3216b440882e50a5a13a4275889122a622b2296c5ad089a13d486080f52006023c2208599063a0c8c19087670eca1d4439e844507b2128c39f88908883166429684eb09d21134220881b112e400c05487ec888314b42cc84e9089a110422680290c160b9c206852d09ce1464251859909d216b418e90c101ea0fac3a6874722a6107c448452d881a16b482a85b3110e14b4318888c8a5b16b482a85b3110e103428c84a3089a25e43d3852d111516ce206844d0b3216b42d990850bfa22bc207889b22aa117445e45fd881a18c42fe4617889a166418e83230c2d18c633e85190946184a30bd0c101ea1114303c5bb0e9917f622685ad081e1f944488fc7102116ce2068519094616cc27884f3081a1464251844d0bfa103c44d88970f4e14b633d86330a5917f62d6840f112116ce27a85ad0b66045c40845b38b5a16cc408447f8ba618cc23f444d889a1ff22ddc323064219f438a444d8b3216b4438905510c2129418e83230b7617f43ab874f088a13a4275844d10fd17f62d688710b32415443084a5083d16ee27a859901ea03ec517884a8b3316642dd85fd0c0e443440e4613822e11a223fc323063e0c8420289f308fd14b6191831f0a59181e40585fd8b760b942fe8607114e1e9c18387890cc60c52303c2e520aa0c7c19084bb0f121464446840d0952107c3ad86c9080e031488088468bfb) (ReplayFast.packedGroup 6 0x2db20dcc15704a903867648cb903723c8a04ec30903b2054c2634045811a079c20a80e101920114009408d83be031c1e2809d0119195e20a901084cf2bcc113425b9de232c40e68f0e82ff08cc38d800104cd043e83b8727021e05fc12d460786da3dda2e4c555154516c601a8eb68b4306a40ae45858ea20cc22a5c5290a4a195a28fc66f0ce2167426045018bee17e426ec59500410856379821482cb2a9c32484450ad2176c0b280190b3619b224dc0e72126038a23fc0e32226039a22ac5550ce50fce2ed816483ef19540fb43e58c160abc33743d58156172c81e8822874719145dc438d883602ac2e583f310450d5e01c86988677106c05480e286630bf47e743218bc617e2189c67904490bce1728fde85e306245ff82e791ea41a42f942b789420cec24d41ab8356325475c81b91ce90866126821884fb0af48684273998e04fc6e241ab835606b40e28caa83573bac0d58d0a849b09343038740849b0dd41c0838319a508fe6788e9106de337a10ccd8719dd07d6020834283e72a2485941f1800e247a0f3c07300e2004a088cd59080638ba01dc55b13d2174200ac03b022200520dac0eb2065067e1f2875916c102c62c28018802b00ec56f80150f7e00ec00a911f2206389c08585c901620c4c34e823f024a2aa4190819f180609944d289cf066227820cfc5c905e207943438d8f1b4a36746c986b70a961f143c185b10a3e16841ea8d9f1a3230540cf85ed03ea036c26e8d8c802b00ec2e4801507461a741c6810b0642275c5008a0913f2300c255832f1b9619a41558dbe833b031410c40b384621aa4822827c807700ec0da803b0b6a256a041c0c7224900ee01d893d0106440c15b803b130a045428080cb218211644be810d002e03ac0ce819301a603146aa403b80762534041803b2206042c1739101128a3a3411786b08077020c88181e722aa0b9c15b8fd30a02032c860803b1b42279c03f8fc1016603d4086860b0cce16ac151808f033a09cc85781f11cde26920f8c2db0462093437e845503e607e415c84ab1381079e04182e7056e273c4a8910113263f0401d89ab0132440c086817d045e034c0628d648233291c070409b85f618e408c83568107256c4c589d7056e07c404d85e11326254c0868fdb01ea08b423f8da10c160bcc1d0850113ce020c01d82db13ca280450b8a0913f20a9c11882f9022a19f419786f71bea079c70c42b79c4e0adc37646b198061ac2376c95b03e3262c4eb817d135e08bc15581d305b6279c6d089530b56182c50481f101f61bb210bc2ff042d1d9e3b3814b026e31f23b3ccc9026a38d23b2c70710590136214804c8eb7271c0c989f08d3f427c150403b85e6140434f803a8eab102482691328e1b1cf489945b38bb203142d946478bc6201c3238a82856f1c344ad4219856e08622e2c59b0b8a17ea3a8c6e104c11d3615f81df14cd192e32583548e8f324474785fa81fb0bac51780fd0bbf08740b141278bbe049a3a0cf4d1f0e0df4678426f9fce09bc7fa464b8eaa192a393d077021e1f8a325c58720e2089a309c2dd10d9165e25b851888d3192421d4319a2721d6a140d0010502165c18c431d8462090a185c18d097a19b20fbc2330616192c8008a99055e201c2ed85df063a13040fb43e5823218e457743579f922bba1a7c2af04662d22193c615191908fe221838d0c3a0f9456f835709a2132417885c90cfe0c9c2fd8ae7182a0d3c2be82c7001208fa058c0b106ae0e342648bd308d2187435582e18bbe0062132c94b01f625ba121c2f7048509560ef871a84870aa417041f78cea0a6c14c8595157505d60ba82d704850616328830902a60bac157826504662a9c0fb861316b2006408e8177169a0614009826703be0952361c5d30bba1aa40c68e228a47040c36185228e4715742b090de8e370c2481a46ff8e361bfa1a3c5e1068d1c7e17781d9014e185a12ec1d904b91c361798501013617842ca819b044e17e406b81628deb054c17781d9014e05d412e8617222e0572371c1030d8703fc360c0c70192004a11cc0010471148e1848227224a066400e44c79052095412e4243855e090a05dc0e301ca00c405d421585ee064c10a44979fa20b1c8848336879b0c0c32883cc867741c42478728866f0b94053825d1fca44ea189c2e7071a172456f869d0a460e3430e83370992132c5e98adf05ce0c4c60a833b0cd2077424b84c70b0e00621e6c2b107991aee17f867d1fc51ac60be8da88c53412c0ae45fd8b8a296a2cbc589157506d61738629103e2b7c0da82b3058a2d22263c337166a132c26484e30b310d1e2cb85f884e7440c2ce84210d3a08b42e08c2904da09cc2fe8346855b01ac156433b85e20cea130c67b098d0956130825485f70bec35843e595be0f92261c39309850996184826484db168c13646b182321f22351c4ef0e3d090e174824288b3254c22c45bf8ad211142ed85be8d3b10841424699806603720c7c0c5209d0406175810102b90596553862d003100ee0c7803f00760592296c0310a5908e60ec82388ca70314478434f8bf617dc2ca8bbb0ca6179a0c0c03500660d3c0c0465d8cba051234bc037068d1a0612c896b03f9160e2ed8018833f067c89885830be5197676f8ec3035a3c5a329c1dd156908e60cc823900860b6211cc23b033608e2026c6810099))) (q (q (ReplayFast.packedGroup 6 0x12ec4b482ed0cfe21a42fd80190afe16ac2e386951922049c09482b902de01f4095829d017601ec007801103c6181416c807f061d02ee003852d03e202ea095c02f0395025634385eb0bda207c27c89e70fd618941b18243082e108c4b4841d131e01e419f88cb025612dc3349005021601f404a827303da0c42095c5eb13ce1a1c1b18243082e108c4b4841d119613cc27c87eb0c4a0cfc4c7858f0bda05b409543638fd61874312858f0bd6279c27c85ed0cfe389c3f684f3082e108c4b4841d1f960cfc15e82bb0582232c0b6836302573fcc0954363896e169a0b6d105200904ae1b1816d02551dce03e87e28b4f143432d866905320a6c2bf85a70ee51fb600a85eb13ce234a3f5c5eb0fd3279c87287db802a234a2c7c6250b1d1c9629c82268d770d0c48a8340847f08fc15c46079bf20a2c031836f966e17e21b1c34902560d8c1b78f048b6f1f6c469441186be1042227ce830d123a1a19cc2df13150cde19c89ce8523195c11142438706090c19b88d305221f6a19bc92b048700544f782f9022a44244ef8231054e25d40658fd11fa627141638a2d0b6e09ec38286bb066e267a0cec19d04850e0e487801501bd0e0639289e4847f08fc1c083830c0e338202fc05f089d1f9e09a813f1b2915861a183410ac21a8a3c9c79306ee0dac71c47e58216114487b47e382162002345c6830d151f8627980148fbf061c82b803501cd070e1db823d024506ee3ef81bb1d06072475a41bb838606ec79047df9df23ce40df8e928ea70c243a9469f86121a7a2f3c3cf225a36aa29dc5a30aa2179a21ec43d0a751bde37b8946887b10f40208fa8827704ec1c381471b351f763ee87df1f1e0d847b147df86d60d947aa47dd9ee63d1c1bb8f8087e3431c28a43679e563cc41b38cc080bf017c1f88dc9026238ea1f8c36506ee0fc40988e4289fb275c50a8a0909fa27923cfc9af05fe285a357c67d0cf628b2288c505096e1442303c38106d633f21c0c23f07060e041b48ce287070e141c18606847f08fc748838706e23daa1e9c39d210d06d622d81b485270fe414984a0839730c4833816f8d5e0f4c0e5816e8ed71dac80b47939caa391c1b08e3c8e27316462e837718c11b4e4f28a17033e2822357c3d30d5e0de41b08ce28d5f334c1b68f408b2f03146b08330896b13348664293852623fa10ac21506610c1e0d4830683ff32440ff43f7933e005447043118846236204dc933013624f425d84b4813724e4188893b07ee026c49643f7822e24f41fb893f0a0e1abc319871315dd12d688d88c087ef24f482a893507ee24dc27891051276045c3c9833087ef24f482a893509d20f04207847b1276268c460409b92720c4449d893d0d1e24fc0db892f013641b44984311862224f421188c08623165c49e41fda20a0e5202fce551e6e04c46ef4043843e364440b402582aa0b0418280430d8203241fb8025062200e480b82b11689010e1608305062204a42d582d3058212d477381fd04ae010c02f81b70da512d61598fc3000a017c02a818709691b4e25a86d3000a010a369c4b517761e7c36940b785ca3e6c05b8c1c8fb70b9448288f9022a440447787d9863a1c2c36f83308fab054c0d4808b04a509ce139814b0282318a376c4eb0dd91f4e3488a008fa3155c2ae85fa8f9f26bc0c989e48f970af458547c986f223723dfcd8102ce38c23d7c00500220a5e43d82968f3b019402b83b88e8337241f8cddf06ca374a06fca1508460fc43a089fb0976037c4ae47138ebe1b8419845139ed23e4c72943f1a236285206fc513142a02a41af80df09ea0fc489a8ad50a2d0fc650a84f5015243341f84513942a13d45018a0b229228643898fa71421037e50a8009000a144c06f89fb1222087403987a5008212fc4fb40df9222144c50880050012001c50a84f5043a0fac3d28a0b0066037c05f8117210a28647d987938db61b1c2524513942a13d42828513096e28523a0d05514291c4e2748425078219f450a84230e261d5c08b84a50dde27ea288c4f30a211a0e34186850031196615488fc8caf0aec75944a5884a12943d7441589ea28ba08dc11b0dae1c0c20a4585930a18e44ce44b19d7e1d84778406180c2435222ec5c709c2190c0688ad4849b0f9c6a842198432093422e874106f23d6222ec385193511664c5817d13ad08e62f48658821f043c15c409f82a60bbc73e809f0471105644f83c5979e09ea1a8c4250b090ce60be8984849f1bec127423983b20c2422e8fbd033608e408481fc864702a420a8657078a2dcc25883390646079c1a8801c86a711641a9478585de3eda22cc01708b11e0e02b81228eb3415c84d815e85b74184833424f85b605f4155824e8ddb0b6c376421385b6084a3a8c2bd216d1c9e1558e051c2e069c6f947239be237bc0d98dfc8dfb08bc0c98e648def03ec4ab46ed8c2a16bc30746b18cf618547cc44678782119a050c41b0152028407180d30d3302a420d833b00aa039a33cc3c11445154e18489b683ef1dc40fb43d588360f52126c4a304990c9e275832681e70c240794501857e43fa262d1550e460cfa109c1d3045e084a125c2db02fa092a152c7390e9e1312125c2a50495084e11882a5042510b620d85e3100e190428043218bc60c8433885530859140e1e385028ce3178c2fb44c7861a4534323425580ba) (ReplayFast.packedGroup 6 0x2362122c127015e242c25d84d3105623220cfc7ad0e72132426983d70d260cb4305846482b313b41b589531191027e0939055024e14141ca88c9022e2424011836b09da02bc48584bb011e0f0428389130992134c41083a10772144c23d88e706fe0564232860b0c56187c72f810711b2027c092864b1c89056625d85050a0e136426b803d048a3e142b0862b0cda056433b82830a9502be21a890b024e141c4898505072a008c1b588c9033e23cc17584eb015e109433e851920aa3e6c39f840d011e24240f68466833f049c28283951216129c011836b09d602bc21280fb0d620f0439f8908815f242c057802306d502be0938505072a045c25184250a1a1bbc41084810ebe1b8419888e70a0e244c4648fb30d8e1ef43ab874f06021f3419383c1080223cc48486a9033e02bc31988fd03320c242b142618782098423c840a8163180405842c7858e2f2c32b43f389be025c7a941cb899a072a1f8c9ed133a277410989c2877f3c3c76c81a71d4107e60fc865d0a5608541deced31e0a069c74d435f86be164a1c4c35f09590d361af834c85730e2415c438b87160ae2036c06d05710df61be82b886f70dec15c43b9881e0ae21bcc37905710e8625482b886e30dc415c436d86da0ae21b4c36905710e1e1c382b8870b0e1415c4273846609ca188c31113150e0617787ae86ff07643a643778a9a243a1bac3770bcd07fe6a881fe86e70bac2d04027804e1f221b5c0df12210d9e2f086c285ff0bfc2d94361861a191a156c2dd0c1d08ae34186c480cb155c0fa405f80be11a425b8649220a0ab42cc806520aa3ab210ac3750571017e4ed805e8307047c06481990d3d0596360909080bf142402f87110485017e41289af104a017c4eb82dd0a121c442df89e51412185411882a7022a03ec37c833080bf14244128aa700be0d841578367088a26d42df81650ad208ac33584b90ba6176c15d82c70032060c4f289af1316045410a4183a1e604240c1436780be209448743658c5a11521b1d06f0852138a1b0c22b05760b142b48aa70c920d84337844507e50d862be85550b050ca625582b8855b14141f8406b85ca44041ca8271024a3f4c87e9003007201bc31c80bf022e0ca4035814b029a0ab415983611cba152c4c1866122323aba1b0c4bf097619ac33182b9021a39847f483731c9d0ab671b87bf0a9612fc25d87990cbe0ae41a282ac86530aa408b836106be12a403e8b3118de198c63b406f84e204941ca8117113e1b6c363806f0652103428c83951fa60d8425284bb124d0ca608b8fd30196033c6ad8417083a248c33c82b8854b13a4152406f872a227c36d86c70c7209c4092811700de146437784a306520ae2037c0cb083a033c15c807d00de311a1b0d05505710d5e072812686a70bbc100434b82da1ee42fc42ed82a62322052c141026e366a01fc6c1044d004601f80a506ad0026004801100f5096617682b881a7005c00880d2814b02943ca81f0843308641df82b882770ae409d8775101d07ce3f084f303e50006000825909160f7c27b4333824a2aa4710432f8aba408a194c34b09090bb61b38987197a0db479442d98d7a35fa139c2af1afd099603782b8847f0ef411f424f8fa20d1210fc9d7141e0e0450b416d877205b20f9c5b511a507b619782b8824f243c8848127121d05be3d880fb049d049e469915b0b6d042e20b8e00816f16f42ed85f680bf12dc0b2402986aa14c4297816e80471a1c093824320aa1a1c093824309e6017c0f680290cd2008c05b866722060bb4262910500fa049408541ed80be1a1c093824305da0ad209dc713027637241c28dcc82770dfc1bc8dde8217042c465835903da04ec630837b18b107b66f38c5f06fe372a0b7cfe9001e004421940b780be008c3438127048625a417683a112a602dc15a405f80460d4c02f816f0d0e049c121841d00460bb408581ed096e049403e804283db017c0b78687024e090c1768023083a1dca0b7c687024e090c31384bb09f217bc33b4043843e04dc021405f8d0e049c12181ed097612fc279805f02de145c22e833f19222cfc872416f82de049c34382430a22049401181ed097e01f425d82ed06a6042c32c821e82df1a1c093824303da12fc288802312d20bb44c7802911ea19941a9807d119605bc3bc81c083db1a1c09385190485008e34381270486108c28c8687024e090c21184f300be008c34d86650bf1008e34381270486108c02f85f90d0e049c12182bd0b2a199432f90e500461824269888e83c70aa44e4412783c617042dc80e9024e13cc0f981ed0b2a199433580230d3608ec15d82990536018c0e141ed83da049c211805f0bf107ce0f6911b024d07b61a98e271191078e4f387db00be17cc2ca859b09e643947e5861d0cca0afc00c85a90397135428a412b8556275a02fc68700be090c093ce27002a243a05dcc03129902560f9876c80bf025428c805f0bd21994872405f897e02542889005065212ec25f80bb09c2439464880950a2205bc81684bf097602ec27090e519220254176896911ea0ccc6d0810b0a22017c0938265022e04aa02fc12b088e017c33187dd0e8209940df847d1ed5049e0938dd506c23732093c36b024d04ae3c9812a82db05bc15c412b9caa38ec1b28e42824f0ddc6e340bb812a144425f861d0c4a4014334865b0b1e)) (q (ReplayFast.packedGroup 6 0x199c2cd83b7020d03de0db894c803f0a9c118817d04960654124801f01f203dc22642159e6e3cac04b8f30842308bc00641fb812e3c420f4c11512a1078e67d898d1ee903362788517096a146456a870100820dfa012c30503b20b8c7eb8b8b004a03347db81fb04a2449a0cbc08d06561a6400e4149845e05f4006404988420122099c9e5054e275a098cc6f0cd631da097c6090031021e194808681270aac0f140899a1a0dec66d408783da3342040c71703b20a4203accdb0d9a33aa033cf551ee6263467c402b811200aa029cce90d9a33da028c031006a1f2a027c04f02f60e5c7b1404f9f2e025c7ae404799d634141cb8cda80570f841e34027804e024410a8cae804f32cc1be8f00801b00340988c84801b009c73f8067008e013c00683ab07263a0473d856f04ae00ac138807500a237c4303828f1cca3a24029834d0e5e1d8c3b48389220e10d42ff86311d0d014603a8067001a0e4c73d83ab1d0215bc0238145004e39fc02881330e6236a43bf84631d0e15141af4075879201d412b8067001a0e4c73d83ab1d0215bc0278047028a181c7328053069a1cb43a584108057009c73f802b042101d601381971cfd00ae0138e7f032e015c7ed400d808e019c0138e7f0a662cb40068d1f005601c406a814f0272050c73b8df11b5203ac0f381e9010e094c7ed402b85f6019a006c04700ce00343778126801b009c73f80671cf2011c0a18da9011e038c03a8e7b076a065c03382770066011c0a283cf0056013c075800d0d82020484e8e6500a60d3439586cf012501d602380671cf205141cf83751d01013e023814500ce009c73f84710f52013c06a8d1f00ea39e40a18da9153a37c423a8e7b073e11847408e650ae204ba03ac04708e21ea403380271cfe0e4c73d84751be22a74108404f808e11c43d48055009e00dc03a404f808e052473b82791be2181c73284710f52013c1a48e7b0aee01847424349808e05140338e790692347c0278e7b073e04bc740404f8292013c73b4349808e11c46b487a884f3019c0138e7f08ea39ec1cf839321a6011c23883e88293011c23887a9028a019c0138e7f04f239ec1cf839300c23a0473c8e85029215ac0978da91a3e02146f8841f21a509e615180271cfe11d46f8806708e63a24735859d038d011e02382579cee009c0a78e7e8423050c6d4404780ce10840234197827237c2023c067073239ec027804707623a041d28e790a8e219a023c06707623a041cc8e7b0ade0e9473c80271cfe1df43bd875d203e1c741a68da9008e11ba027c0271cfe11c423a8197004e39fc2398475009e3a220cbcafb1be1019e0138e7f032e39ec0bd8369072e3a040a28e7900ce25fa0e6c50509ed065e3738197028a016c0138e7f0a4a1604740837b1cf200dc2028342832f009c73f82150a5639e43cb8e808263009c0a68e7e809f0a3c6f84027809e009c2108027009e012620e8126804f013c25f804f009239ec1ce802715ea0d5c0d285f88093012473c8145004e0d240b681310f52065c12b8d1e832f009c22f8e80826312e40274049809e009c74083a9190a01240e68e768093013c1d48c85071e39ec02480271d0215bc33184b90cd23a24743854506be1dec80f834d08fa37c48658af4809f013c0138af5004e3a040278c85228a0e9a027c0271d02013c7328863075a39e2027c40b08e2009c740857102620e6c73b86630cd212cc7448e870bfe0ecc6f8804f04f218fc3d186e9032e01f406c841b1aca150c1088e791d0a025c41f8e7a876712cc09880271d02123c73d80971cf20ecc2a1440b804e3a041e98e7b012e39e409880370aca41d46b281671be104c601381311d010e6e0138e81073604c6098814487370a8c0138e81073639e404b8e7b20e2071a1cdc39b0546009c01b8787038d101620d8076876700dc20d901a8737009c74083b31cf6025c73c8f9d07350ece09b8c311be10eb604b83a7a0e239ea098c48d09be39e485c8e7a80cf106c03e4027804e32141d980671cf619ac3328e77004601f41d381450d9a39e439090751b5204c46f843a79d1617bc03f844f01bd0e6e0a08da8804f019c73d8027028a0eb44c68e790e4204fc6d4402780ce39ec1b683a7004e39e213bc5750af63a140d28e64804f009c74185e907f63a12033c39b00ce1e846428277028a0de473c8557096e12ec4fa8287800a0d1213bcd6d1be2076c0b38d6480cf35b46f8839b0cd6197c3328e8b1cee3a2474382770bfe0a1c74285e9089e090c14e80670f010a1e2b986a10c7a1e6c3e386b484a70a1c12944018cca17221f7c19304ca31aa193c2df02fa0aac07d86150d960c9a107c3ef0802083c1058e0e880335541068d5e87df380c71282111aad0dfe25d84bf22690c960a6813918fd085e0e983310de6085a130c6dd0dbe1b8436487c104c21aa217dd055024d05ae35e90c502d61c02141cb1f1c5509167068e150d123842058c6770cea02c42fc419f9042390a0acc587214d042e25184b904ca0542057c9af1402283c08b8350813f049c04f80af0216242a04fc09f024e02bc48584bb07de008c1b5824511e62424057890b02b2049c25d83c10a0a0e54283891309aa132423d88e71192045c141819f0db21c143a18fb305f602fc47e90550f4a0dfc192830910420074202819917cd0a0e2d585af0f0a) (ReplayFast.packedGroup 6 0xcc838841b08460bbc1d7825d0dea0f147f686810bde2dfc42681e90731004601980490022036c02c808b05de42bc0ae408b884604e44ad4011884600cc09c8011213a063a008c423009200cc09c895b20e2054c05382ef1fda265c0ae80dd099613242678011160e20ec045861705260ea20c7c3bd01b904e621180d3892e03e2019c033221200cc17180d301b60b1c18b408183ba03a40d140338846256c06980db1dce0364040842300920bbc1d58fed132e00cc7be807b074a132c264805b07022ac424b818f03ee130409c418f932e13242658aa7013a1284187864d031d04e655885fd074a3b9c24c89af1af217ac2f68c290cae097c115864f20f1034e1df84970102108c4d783bf014e012420d8265084606cc06989d7085607fc0f48c9e81a70efc0538a31081a108c024841b077e04e405382650102034c21581ff03d232ba069c04908360994211840d01a604e462641b3877e029c040824101ba034e17780a703e2034c14b413994020f0406282650366083420485970e8a04e439a8fed03d20e2a1dfc42301f102061df80d901b602021dfd121077e108c599895b078b029c177825d0e3e44640ae43bf8bde17b47de822701ae195a1dec0a712b50ece177895a8763108c4ad43ad942e17644d7415b9e6a056c79743ab81b6057218cc821090a0f0418c43a989820d1408743a5874a028448743a5814242d417288d283ef0ca41d08a28814302840fb83a486c30ee4780432186c2169419043a5874a03e47e9805f014245341a8ca09141e275c4d7811709d6185464687770661028607c8fd301410c9e5048a0f13ae0c9c4c540a192b60ea402f8aa9074a02844d7835114110ea60a9805f0bca178c18689b5085a0d84403822d09920b3415f81e10c821d24260868b02c60c842cd8d5101b6043a1a8ca0f06a228021d3c0b705c30b842e743a58486008c1cfd06d14290e764bf851b0d2d01ae093878d222201ac48042538f1a01aa043c12720aa049c484809f132a242c1ce840d05d63e6c047841501ea01f44188265065207b404382a5096e1ccc1298394873b049c27a851686cf03a4150434f869e0d9a1cdc821197d0e6665e8f29228a3cb21cbccaf1962025c65b439387263bd40a68cac8727052c0a78cb4871313ec82185de83f726840be89e081c3262c4d7822f13ae116400690690eb2435c6b88fab09f6038430a8a088377116400641678bda01240b381bb071220fc0fd839300ae43b40d981a71d6907ee0fd8f2087273ba404b8eda871f3fb417786288377059c2c4884d1b1606ea0b3c83f01b201240b38965012e0e3a0b3c0d91b06059c71f438f9b0a059c72443899e0e3b540d98f60869b0d3467a437386e63c020f1c1e31ead0d9e1b38f4e869b0d347a8437589221d221b9ccb3131a3c2a1b3cf6d131a33ca1afcf090d9a3c4a1a7c34f0d9a0db466a434f9e860de4672434b877a1b341df42518696094489f853f20aa0f74011842309ea265c4c489ff140e037c0f685af09d20ee47a791330e7a1ecc4cd860b06be0bac1a7434b84a2108c82a913f0a7e0f7409289ff140e0d2c0f683b91c750d7e50380df0c2a2752128d13f0a7e41541ee911b09ea430403f91090cd604348578250869704544f140618bf201840b6425188460d2c07241f583ea0a24007c52504a2003c7f3435b98c2137c62d43579caa0de471e434d931a0de47b7434999fe0db47bc433d8556274a195c98d1c85033620c832b0152033217dc749200a3e4c7dd42f99c7a391c4c68c7885cf0b9c366836d19b90b9e67683791e91014e0298f7119ee26347a942b79f1a0de468442a7891a29e4679427984f20a9c0bd914519fd0a9e67283871ef10a46886866d0d46152c0fa428f99d629e47a342799a123e541b88f7e84ef09dc67f8cd506f6342213bc2771eb60e1c7b0427794f20df47ca425784ae339467f839719a9095e12b8f5b06e23d0a12bc37d131a3de2029c0531e8a0db466c405386f2014a129c82105710946293833d078d092e1c78f9d0d760d6a05dc7470176108c1ac409d93460272013c0271e063c541bc8cb483e719442b1409d813a3e944ad409d855e02720c7c0a70bfa08aa0adc98d1995027627f84f504963e940c7809d02b628044d7840d0992132c32a8a170ca20f042ec859702260ada0c7c15b081a13d47d284ff09f607cc2738a0103d228544c585af0caa285c0c283c12266063c4d7415b849608cc12882eb0202056c5a841018202126a128c233014e2c0c24d424b89ea049a0f4ca0903da28020f2c21d06e506564d7822f131505e641084068237005409340f992b603de884894d20da254407b894503d21f6207bd06d12a20c140bc867b01ee03e43d587b50dae1c0c0db894d04620be438c81d1023625dc15381e9078a3eca08dc0f720da25440db894d046205e407c87b50cf60be438c81d10f560c1402f807f12e60a8c08d40f782f20b7407b4179860a3f344ba40f981f2448404d40f983ca1a1c182906d12a2234c0db894d00fe44041558231057a0afc0be836112ee05e44b6899b0b5e1bb4305897101f208b4173822915061124132855101b2324a07cc23105f2174c605897301f212cc1b3866d0f7a18cc3b2417986c225dc4a882310556106c22485d30bc2302c4b980f90bf616ac010817908822ecc4b840f98cc2)))) (q (q (q (ReplayFast.packedGroup 6 0x385c0929061014e21f406e84b91dea0e4c0a18b0f01d636e2053c12701b2029c1c740d9830e06ea024c95b00920ad2056c2b505d6049c1dd80a7078a265c08080e702ba0c3c26780710fa901261758377132a049c06e822d0092174c3698a0f154e12e406c85c5132e02b474e826c81b3049c024822d0236036429d40dd9402265441881e906c10366093811b0b3a01241a38869137200642af855b15ea01c403981af01fa031c0ef80990a69035e15786450c422a9c1d1851e819f194435940cb9d7a19b2061c521093e20ca060d1651dc102e680e8025806e0092058d127177617ea024c0490509023e3668c7280f3341c3358c81026e332a037d13b222a412a036c68505aa0b5c16182af02ee05fa035c2e703c501360268923119a3f4c484404d92122334172806a804b00f4073401f9e6a052c0a0813719da37742368e50803b21a40584015802a0074008906d003e0094065865304a603144724025a0da007c05f8015004a004406288c32242440403c8500803f005420b801d00220124206804d003e235c46688c706020f0408a81690dba1b242038821096e0e5200fc04d002a105c0088049081a0b94065831705ea12dc1ca811702d201bc36e8901003e2392026c01500220124026806d019605c40678505072a0494209406d8092004400a8417009a072c1318025003a103446b88cd118e0c041e0811502d21b743648407081220842ec83951186141487a9121220206dc1ac80b905861f9468d404d87420ca41ca850521ea05c44674025802a023c8018417003a0044206804d05c6009418b88d7119a230c18183c10bb203dc463402585c6004481d8fb70bd60092026c015011e400c00e8011081a235c026806d036e026c46183c1045e0bfa036d06d002a023c80184170022231404d817d0556013400e88d70cfa012446382310426008c46188d5060a440427685af0dda0afc15688cf0b76182c25d90f50522439a026c015082e023c8018011119900fe4d582311349007600e868f007e0044487403f8d1e004406588d2803f1b2406283c102f1007600a841700220124206801d003e0c6c4bc87a72246174c319803f09de43d488783950946045c46688c3018a0c6201fc4170022012420688cd1186031446a809b119e07b427483c10b5e1d5200fc01d0022232200ec011002a033c20b8049081a13d43c48fd30946242447380c507820bf400e82eb132a20c45178163121603d404781ed09d20f641528ab70e6e1b644e58169072a045432a88fc803b00547e98011082e24241e084f5004623cc1b5867b09da4434485861501f608140fe4015824e0046211801101ba256a008c0dd01b219ec211801508360044024840d1316280427685af003a28240f491330e7a1ecc4cd84410c16275c175801f022a279411982af0b92013200fc41b0846037401f80d90022262c50085af003a282420684ed009207a4899873d0f661cdc1e0867b1336285c38a8437084e1844306873b0e6a1b5c43a8fb30186030400f85d70baa100c22582b900da113200fc41b0846037401f80d90022262c50085af003a282420684ed009207a4899873d0f6611044eb8737078219ec4e58a0f1336285c38a8439060220c4305873b0daa1edc3548633003e19bc33682a30215007e2f685ef1ec900764ca80dd0846036400880e108360374211803f142e0c044ca89d701b200444c58a010b5e21d419c867b003a035c4f281330e6e1cec11881150e061bec387827f04f6075c0ea8637003d00fe06e8423002203641d2803f132a038206ec10f0206081c07f80dd08460044884906d05e20cdc108410f820603fc06e80d90846043c08a822f042d043e17b81d305be19ec08a83310db2442435c823113c1040e07f80d90846106c20681030106108c034410382060f0408741038206043e03489be82070b7c27685af01f2032c884807f134a0a8c118817d0dda270427d91152182023c07a83db0dfe092207fc0dd0846106c008840d133226841e080ff00d225f207fc5d901ee41b44c240f7822a165a06ec42301b73f4c07b40d9884600541cf824281af13ec211801d048613b420683c122660f6c196808f2016058c37182bb057e037411485eb02cd022e83689f0810741b44d54069819603da015c5af1401007621180150092106c01f906d003a00ac00886af009b10341888a01142a07a450484ed0b5e0f041eb87370e7a272c3d98a0f0882266c32883e513ad00ae20d801d20da00442118015009210342c882650622280450a81e9141213b42d783c107ae0ca439d87350715007600e906d0761007627d801d01ae1b8c0af401d809a01241848753044608a42ee8069005610a406e80a3013216b400e858c80d313ec06d815f020601ea015c423007e142c27d815307120374161802b214a0872026c4fb02a600fc20d804908460afc16a81df03c20f1c03480db01ae028c0b083890a4606642f6804d05f6142c2288289021d01a615f8c18809b060c2d6849100d100fe26385e308460e9415f90b5007e256c27d852302c100fe2f2841b061a178c04181e1078e0afc85a82d308460e940248b7f011603644ca84fb02c2040c07f86e307120ad401f82550ece41c40268aa90221036615f90b512b5022e06c8266806732fc66280970731004609c842312b600440ec81390092) (ReplayFast.packedGroup 6 0x4941218667155244c42f482450eb60a8c4be89850b0a02cc4c04045848600642d781eb13d61bf44df402b803200ac18191110562194415e87510532047c3c5402b804200ac00c811b0a76034c093403b803230a2015d10901f2049c00885fb0b2a1a7400c807f079619ac137849d20c201bc83380990a3a0392010c1271f8e03e200cc127002200643388021005606dc00e818512b500ae0938011003219c4034801d12b61bd43ef8459028a17ec00c8127002216741dc8a01226e065c05c4021804200ec015812702ea01b411982af20da00444ad8b4305d61b445b286c1037206a407280570fad00ae093906d0256004400c838312b61bd43ef8a0f131611641938117001a13ec0cb802b1d2637fc14580a7139a1ea406a815e8077049c00c803b0bba17840c6802120da05dc0394021824e004400c8671004100ee09380110bed006600c812700220c84010c06900390066022819b024e41b418485ab0252004400c823301ae008401d85f88043166c010868a807741b4022801900da16ac094821b0e360086175895a8033049c83680190152262c022819b070616ac00889d711ea05f401d81450746008450080950bf2041c42a84bd077102562ce83b880330114093906d051a0abc14580190b3a19ac04a89d711ea262c0be90712156115c50740a9824e41b404ac6f512b500ee4c589d71412110430a816e80330abc022819b024e41b400885f910d2069401d8461012a0e8c0848019027a1f440b684590f510256093803b055e41b4039c38312b61bd4193403b808a049c00885f904360694434828b055e0a340cd906d0b5604a408d80730cda42ac2ad818d108a03cc4ad82ef067600ea039c045034a06640cd8127002219a425984b9085e453c0108c9102da41748474045824e02b405485a30bd2030c04a8183008a453c03984b3015a0abc05485e1012a049c83685e90b46030c0228183229e01cc334842f021223d40108c910706049c008865d13ae28241a584590c2a0fcc7d04073855e049c00890ab047e2ebc833803703f1011604a8127015a02a42d185e90186178415783090022046c25c830b0cda032c11d82a1023a011410c807302ca079a022c2af024e00447fb8a47174a011401290b2812b049c836914d015a02a42d185e90186178415783090b5604a4008850b018e0c2c06480190d0608ec15080d90c0619a404a83e30ed90366093823d03861e0c02e81190f3903261c181270022171419340c7824e41b405680a90b4617a406185e10612004432580c709820e8c00c87d102da40b413e869f01920e244ad40c78cda08fc2ad902d003208ec1b340c3824e0044328866301d21f442af841f03f102a60568127002202a433085f88153031c0938309044a0b340568011054202a42fc83090cce10bc06140a9824e089c0648225059a048c07880a90cce182406140c78612089415f8fbd20da046c1bb8550815b02b432785e10aa502b618480c1015a030e2cd85e9062502b618480c1015a02a2060c645181d02b6083855f038d02a609380110bf1029e64981b11ce1028e612847e811b046c4ef814907ed012609380fd12b500764f28a17003a0124507821f090628244ca895a8093049c0248a17014e007400880ad04ca312c1c1811b12b6030c35380a3018202a434c887d09fa0eb404683ea8183262c50084ed07820ee4348802b0f66030439e81e907b60414259835d0fed028e4ad81270022046c1dd8fed014613f2061c12700221eec3e087ad0dbe03847d940c18f561ecc06c870c815b049c50b80c10022174c00e80a71896046c06180bf02d21b6436f87ad0f821a9431984b90b3a17d42d580f9015a280443e832309f902b61c1801d01f2049c00884ed0d221a344c5860b015a19ca061c127018200441d685d30236089c07280e315e614e43b085250a5e17d425c83b507da0e7407c8fed0ba1030600e80a7142e0e0c093894f0f761f044ad87ad0dbe3ecc05f801101b9007609380110236029c4f2804918960e0c3578b7f12b600742ce8265018e17dc06080bf034a028c0b489d7056a1b6430980c303a241a45df83528183049c008833b0776038c0728a01131629cc29c85af07720302063c01d12b6049c00880490bd2031c1dd80e50e4a0652063c01d0b3a17a42d5826512b62dfc0938011142e029c4f2804918960e0c05f8a6f02d21b6436d87ad0e0e028c4eb82b5088220b450486a101863fb46b88cc881871c9c16d87f08147049c43e89951062040450081e901aa0ee4667401d92b6049c0088a170092312c1c185fb0bf20074292855f0ab603dc2b380a3034a031c06482210186071c15a87d505d608d40f240a381c60394051809915e601c40e381af0569007609380110bf217ec053811b003a0cc47d989af017e041c19d83bb137103de09380110a4a170c2af855d04de28040b683b915e6197200ec6df0f821b6c38386dd0de21b643d681270022029c4f285fb0bf216ac2e98b61141e0074504844113ae2a9c08389af0f9e067200ec10509660ad400e4049824e004402440e1817e03761dd833b0fa6262a06cc6d70f6e2ddc0b440a7822a2792024c0490ec22dfc4f280a7022a036470d8e1d07f60ff471281a51aad03660318df906dd029e0c88ef309620fec1fe8efb034a35ea024c95b00922dfc09389e5022a)) (q (ReplayFast.packedGroup 6 0x11c0a680f51f160de405f8f5c81eb009c026804703b6433c03885ed072241c41b18f5d1af2089c0f688ea81e7011c68280f192420c92023c02701e20e8403e80f306e2011c747808b072903ce675814706fa376c0328f4681e3009c078807d1a0903c67bd898d1eba019409f8de880eb0b24160831505d9019e033807506f20db47a340c98022032478b40e9a28a137c62e40e39f060e1467640e189ca014400dc2c300350376332859b025d036e72086cd1cb10366410895881af02cc4ac400b90ba002a069cf011e0a137c77f40c38186377a067c4df1c7903361dc8954819731d4638848d18f1032678580971e01031e7b98f8f012e3d52062cd051f2e45147bd40c39ba6025c6e440bf817e00e429e40bf9d1e0cfc2a183410a4a167c11f40b98772013205bc01512ad002e125800a8167094400540b1819a002a057c37f001502b60b5800a8153073400540a790e6002a051c7010015028635d800a813b10f40054099896a002a04ac43b0015024e8a5800a811b1dc4005408b895e002a043d0f50015020e87c800a810344a400540738f4a002a038c505001501be286800a80db12dc005406989de002a030c4170015017e28c800a80ab145c00540518a2a002a024c50f0015011627a800a807f13c4005403b8b220e5c8a28a791dfd00e67f8800a805712ec0054027a236002a010c4df228a33e200dc00b00360b2c211880c803b12fc005401b80160b2c00d891d082e108c043401b801612ec00584bf0016133c0b0810d096e3fa42678163049a0b2c0b080390022412c0868c2d062e006c00e8135106e071417c401b85960b4432f866b0536024c00d401d94a2297404b8a4c80372e8c524898d173d0066897800a802f045c1ca400d9c76390c04b8e548017049c0088021001a002c1de80e68017006400681270022006c2e78fdd003a002c00b8651004e00ec015811f01f20eec0ae8173014500ee093800d00420ef2015c27d058e0a8402880b10f95005e006812700160e34008801b0b9e174c00c8021002e1e7c1c18a17135e283c5008117018a09841984027801a00841d9401b803a002c0068019024e14c488580270056191411d83b7002217e411686670012030414e82bb023e006c163402b803a0e8c00c80210706002c1a84027803a0e8c1d2803a803b002c0068021024e004400e80a1016e171409080170c3e2ecc15e82c5059a1ab411c82b50cdd005e2e283a68017003401081270022002c00e80a1016e1714090823705c1002e00682e90032049c008823305020abc5688027007e167403880450102002c0158c290c420e8c32285f501b20a72005c0190502142c093800d05d20abc1198ad1010243cc005811b0a5e193c14e856320a2048c07882cb04d2005c31783070a0500ae00680210056049a022c127007e01c400c800d0022011201fc027001a0abc0c0823315a20ba401f4045a2161e2c29885ce807f00340108127205a01ec02c8081053a193c322802b82120ef41004027801a0abc0c0802700f6419c02c8728804f0abc2ce80ce801b008400c812700220654015800d003a0abc01f8045004e0fe402a802d00be442c02c8061097218d40244061805600fc093801100320084006801d032a01140138055055e0fe4016805f00b20274024405f84b608fc25c84df06da32da02ac0110b2a427488580e4804f0abc1198729038e07cc2ce82bb1d46100416c8f7d004d011632882af04660114394805503e62ccc15d8f3b006a419c25c836480ab1af415782330b3a3d9c01384010cbe0aec2b140458d7a0fe4022816d1f3e00148b9404583423cea01fc02b004200641c1803f1412256c1758377015d00fe0158021001a0074218895a801b00ac0108019032a049c050805f050218bc1218aa9024a2dfc70b8283007e00340228c6d14861f3c701404584ca07142ce8332807f004435e89490c4616c4235866b00c100ae0108019024e00444d7898b13ae052447a90690bf5008606d9109024e034c0938011004217e42cd822d00320624015897d134a05f40a280f91f8e0ee44df402b824e004401085f90b360624015803f045e052410b89e0807f049c00880210bf2166c0c4808d05fa08b4132802b0b22046c35789a113020b74155809b1fa20c0c4c2819304620c7438287090e161ae437586df039e08247d9402b822604548848019024e00ac1e689ab139e03e424b82f302922612015c0210056045c01f808b024e00841168265008a00ac1d080110bf20064836812521b2083c05f8fb30db61b548ac813102a2035407a913b01f1011601f8019010500fe0938021045a00ac1d080110bf200641388115024a00fc4e3863900fe19843358e5c807f049c00880210bf2006413890d9024a0454116802b07420aa40c98e050cd6382a015c127002217e42cd822d0032270c0158aa9024a43644f683ef041e064c1548eef00aa38247028e07215e43b488486670cd60da413a89dc805700644e184431f4a06244ce814913b9008609380d30ba600ac836807f05460acc01080192262049c0928aa902361abc00880450bf623d44dc8ae70e460fc419b81fb181618e44a08e29007e082c7094045a0da01fc1598021003244c401581251552090c2f490690cce09141418069008a069c6ff40698ba641b403f82b3005603e47e882f50032) (ReplayFast.packedGroup 6 0x84639403d80ca391c1c28e42804b31946f0836d1bad000e047801d00da00ac0128003007a01842a18042807b006c024806f005e0d141a0852907be2022012c02b003a0094127803d008201ca012c07f119200740158025049d023e03f84d109b2054c464801100a9022e036801d219d01c60388e3b065631d2038c07106da0de471c408981b63942043c48d0d9a391a041c06700d60d342b986a10d6a1f0c84a82a90c79016e34485490d6e18643c887c4809b033c006402198f2137c63a400980da00ac0048083011201340398087055e023c0ac907504ca008404580ba809b002483a808f02b2020c043804d0056016c14582af0cd202242458e9700021fa413281ab00421a2449280fb11f5021e0158009010601342458087007a03441a285290a4a149c244831f052a0702043c02b011e05640048083011241d4039808b207202ec01080870296370a045c099007e022c1fa408f801217c4045c02f015d022624581b50ab20bac1394087804203a41c28dd2810701b4092404d801241d4015803581ce00f412740098012020a016c04d0cb90026043902d091e013c7be804700122c3c8338035011219748b3802c81130504025828b009b01341a5848d09be3a52023c0470185021e8068083986205b203bc0cb06ae29e41c28e3a80e3023c638406586da451472a405b80ca038c02d836d1a1d01967c88f75228a33ea02dc4df01c5012e0258214804f009c1b940578022035c06c80571afa3c2c1ff835e80af069c08b8e06809f004406480d30d9a1234787404d837e0d2a01cc05b0071012e02586cd091a3cca025cf2d09be3ca201cc0111dde3aa42fc4027804e1b341bc8cb0804f32bc1b68efe800300e40008027069e012c747803f203a00f4026404b804e012c027836d06e200ac7c4404f809600040138f6d012200ac1a4404b800233940138cf306d20d2401c834f009600f4015901c8097012c01f8027009b2b5402a404b8002009c1a7803919ca33cc1b4834900563a3a01cc027000200e46728cf309be342201cc039070a0db47bf40399f1a45147b64003809201bc7ce845b07ce0f7c00180e0804f0994008800119ca009c12b827919fe00e433386611a2e344c025804d0bfe15e4239848b203a324c020854f18c610fc123861b0f1e17b484a863b1a210136025808b08e60e5201cc0270002095c13c806100ca2002013c01100023394003c06d10420e52001c04101da1dbc844400180060004196800704ee00e40378049004e2984030806d010600a2013ca7920e2009a01cc00700020a9c15b4007a19e01c40008087000e004401c8051008a00fc02681ed016d00e603690ce800f433c036805e8003000401c9071000e009e77481b11e41001e02b80070002013c00190cf0dca0014013901c80af001c0008f61014e433a003c001009e00e40019071000e3b540d88f06800f14f403880570142001c0028fe70ada149419f84530139013e60b8bcd0aae06f201cc00119aa34242ab85810072167c1a140398aae298400190cf0dca00141a2802781520f7c01c400184ca33540278cff0a5633cc53080030002012c24a80270b161d2402b8fe7000a0282013c03f07be0dd2000c04f19fe14ac67980270b22000c838807700e200044404077872a3e4c23b8c7a809f01b4027405783ea1afa027c02b006f3fa41aa8525050d002e09b814f1b3200740a58137189e053c6cc800b1b2a015c6cb8011009200dc05a85371aed00de09b814b189e002c6ca80571b2e0044151807300fe2322005c14b026e313c0a78d990546016c14f8da30016365c41f894300de367c0398da50d561a8403f895e8017053c09b8d990296313c005804f091a1e84052400b80b600dc005405789be1b34052897f1b25013e09b8d92808f011c26f848d1b8d011e6ea86cd1b9900861ad8c5c801f013c010800f018e123426f8f46801f011c0074021801e02fc007804f00ae008424588631d4a06b476e4021801e015c2458021009e137c0a28863035a3b8a02bc04f0042116c02b800f025a01dc26f90751c9d01de01b90671cad015e6ed84df1bc90086007802b00c2150a007c04f001e03140108057051e025c8a28cda8043008467583851ee5015e015805719d604fc6ed806980c23e7202bc3350096122c12691451886325c0f78057008231a4039809b00c2080c05d405780c20d02027c00f1f2e3e040278d0d131a0db47b18f8f009204d409f8e611bd606d422d804101d609343b7404f9f02011c7c786cd1ec600dc0078f971e4a013c6f5845b09163aec84781a71dd9013e027812d1cc1013e0078f97008e3e3c36690751ec5011e008807c801f128c1d08027008e003c03480771f02015c02740778946009c0bd837b1e8e015e01b807700ae12741ca406980d233ac0bd8d0c80d30dc41c38f80801f0534023806900e203d40788a6d011229ac007803f01e503d602384a3004e016c2618fff028637ac1bd8dd080d30e8425180270729003e0388047094629b40448a6b01ea01a421485cd09ca003c24340f5808e022435f814318d103ce1ef84e509260c92078c0f11f1e0e1c67c40f18a5602446864047808e03cc0784047894603cc02380f519d60da40308cf881eb128c01383a106e2051c1be83951bb63d1c045854081e7128c05fc02700f9011e02387a101e6))) (q (q (ReplayFast.packedGroup 5 0x25c6384001800e0184036801d003e433c32f8665000e000c03f802b0016009c0588125005e023405e902d04b2014c033806b0046166c1ea80df03161a241358001067a1bdc2f480430d420092013c06d00160494011800b004e018c03680ef003a000c00f90cf00ba01ac332805300fe197c003836b0d1200040e184dc804f0074001806d003e433c005865f0cca001c01580270182122401f859509ba0f0c18f4027803a000c00f805d0cbe1994003807f00560b1418480270912007c32f8007007e000c2ca84dd07860372013c82709b6172c7f98026801700cc00e807d000e000c0058007003e02c4019806d003a433c01f800300fe00c406a80ab211e01547b386430bd2015c3d4403380da007400f90cf000601c409b8258803f00740368003003e05b43bc8b32803f007c0018007007e015404c86430b96016405681c6803f007400f803100f5007e0038003001702640514007803e00cc005801d00da001c3bc801700722cca019c01d1862001a005c06d001600748678006803f022c003400b800e000c00e806d0056002c03b801100de012400d80750051002e003806d07a5001e00e804b0006001c019800b104238e2005c01d0016007c003800300660224025865f0cca01fc015804d00b61b347268e4f0046037c3448e490bd2025472586a1141a07b4502405b803a067a026c01d0006001c00f803300fa01c2025c07f00da00ec4ac4041971e42ba019c06d0066045c01dc0b3072900ce08b807f00da2562006c00d010e00ca005c01f003a000c0258007026e003400580b88067013471c400b803a01fc001801f0096001c09b800d02da002c2fc85fb10d20334011801d00da00ac04080930ba214ec7ea854b215e1f5c086400b8282002a00fc01f000e000c00e803b008200cc71680971c6500ce01d801f003a000c09a80330022007403e40418076007c008801d00063ccc7948a7900fa32fa01dc01d000e00440368395029604dc410807d18e5007e008801d004601fc0368395000e000c25186650cbe17b42f7809500fa1d9c00f815b029601e200fc821003e1a841328cea803f000450c868904ca33a2003c041002201940368395000600740038265104232fc67181c90075001e003804100ca01b40088395003a09941cd40078cbe19940208065002200740a585ef00020aac003801f19d633a42ff805a80cb004402ec01d20190106020801d00da40b2021c9d907a2284a020c003003a01b412c804101ce0394042805d028204ea020c041003a000c0b6865f00ce199402985ff04b217a405c808280830074001816d00d6199402980010d121fa403f836a8043) (ReplayFast.packedGroup 3 0x740044005807a0082001c01d00da00ac03780490036000c1e980611fd20014014815702a605543b58b8f0025000e008801d00fa002c001802b003a093403980078022005446440038022002c00b804900de000433486630cd60074036802b000e00ec29b807300320af40078003005e40240708489038601845c340078022232400086630cd600740078011001601b41588395024a000e00187e7000e04b462d4017800201b40a988c90562049480b400b8002198c335801d00da01a40078011072a005c001800b000d005e000806d00560b3c0869050801701b40088016800f391c6398a791c71000e23e82f9228a)) (q (ReplayFast.packedGroup 2 0x19ac015800a801b0074007807d000219a40098da10019004e004800f00060004335801d00da00ac0208012801b01b40048001003a003c001866b016202041e9804f001a17e42fd90c32092157c016401387a60036006812d008d003e00180010cd605b400e806d200a17e2005c32f0bf5002600180010cd6) (ReplayFast.packedGroup 1 0x6001c0228011002a027c00080508007017c000c00b001a007400180010cd601b40158009006a00dc1ca81170009002e00680030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27042 : (runProg 6 (evenMask 217) (s27042,get4 s27042 0) p27042).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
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
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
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
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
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
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h15 h16 h20 h39 h76 h79 h80 h88 h103 h120 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u16 (R u15 (R u12 Z778 12) 15) 16)
  have u8 := (R u16 (R u15 (R u12 Z782 12) 15) 16)
  have u32 := (R u16 (R u15 (R u12 Z783 12) 15) 16)
  have u48 := (R u16 (R u15 (R u12 Z784 12) 15) 16)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s27042 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4150 u14 14),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1145 u88 88),(R (R Z5720 u32 32) u48 48),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z1993 39),Z6616,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u113 Z2921 113),Z7318,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z194,(R Z4548 u32 32),Z194,Z194⟩,⟨Z1388,(R Z6056 u88 88),Z1388,Z1388⟩,⟨(R Z2211 u47 47),(R Z6778 u128 128),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7506 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z502,(R Z4840 u8 8),Z502,Z502⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6244,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u109 Z2365 109),Z6865,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3570,(R Z7644 u88 88),Z3570,Z3570⟩⟩,⟨⟨Z926,(R Z5438 u48 48),Z926,Z926⟩,⟨Z1835,(R Z6464 u88 88),Z1835,Z1835⟩,⟨(R u113 Z2604 113),Z7121,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3810,Z7785,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4316,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1194,Z5772,Z1194,Z1194⟩,⟨(R u120 Z2075 120),Z6668,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u124 Z2976 124),(R Z7337 u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z282,(R Z4655 u48 48),Z282,Z282⟩,⟨Z1412,Z6090,Z1412,Z1412⟩,⟨Z2241,Z6809,Z2241,Z2241⟩,⟨Z3216,Z7533,Z3216,Z3216⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4870 u8 8),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6278,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2496 49),Z6949,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3633,(R Z7673 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R Z985 u84 84),(R Z5502 u48 48),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1855,Z6498,Z1855,Z1855⟩,⟨(R u49 Z2682 49),Z7185,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3856⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4402 u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1307,Z5980,Z1307,Z1307⟩,⟨Z2156,Z6728,Z2156,Z2156⟩,⟨(R u124 Z3026 124),(R Z7361 u128 128),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R Z4753 u8 8) u14 14),(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨(R u93 Z1487 93),Z6140,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2290 u76 76),Z6831,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3326,(R Z7569 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R Z5105 u14 14),(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨Z1760,Z6386,Z1760,Z1760⟩,⟨Z2522,Z7003,Z2522,Z2522⟩,⟨Z3680,Z7735,Z3680,Z3680⟩⟩,⟨⟨(R u20 Z1003 20),(R Z5567 u48 48),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6540,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u120 Z2771 120),Z7241,(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4515 u32 32),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1350,Z6012,Z1350,Z1350⟩,⟨Z2180,Z6758,Z2180,Z2180⟩,⟨(R u124 Z3087 124),Z7386,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4808 u8 8) u48 48),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1527 93),Z6196,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2325 109),Z6849,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3467,Z7607,Z3467,Z3467⟩⟩,⟨⟨(R Z720 u80 80),(R Z5148 u14 14),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1819,Z6430,Z1819,Z1819⟩,⟨(R u113 Z2556 113),Z7066,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3725,Z7754,Z3725,Z3725⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5646 u48 48),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1954,Z6576,Z1954,Z1954⟩,⟨(R u120 Z2820 120),Z7268,(R u120 Z2820 120),(R u120 Z2820 120)⟩,(R Z4023 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4162 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1151,(R (R Z5733 u32 32) u48 48),Z1151,Z1151⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z6628 u128 128),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2942,Z7324,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z227 65),Z4582,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1393,Z6066,Z1393,Z1393⟩,⟨Z2219,Z6796,Z2219,Z2219⟩,⟨Z3169,(R Z7510 u88 88),Z3169,Z3169⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4850 u8 8) u32 32),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1590 93),Z6252,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2420 109),Z6869,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3577,(R Z7648 u88 88),Z3577,Z3577⟩⟩,⟨⟨(R Z931 u84 84),(R Z5458 u32 32),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1840,(R Z6472 u88 88),Z1840,Z1840⟩,⟨(R u113 Z2614 113),Z7158,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3817,Z7798,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4334,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1198 u88 88),(R Z5838 u48 48),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2110 109),Z6678,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2985 124),(R Z7341 u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z288,(R Z4675 u48 48),Z288,Z288⟩,⟨(R u20 (R u12 Z1421 12) 20),Z6118,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u12 Z2251 12),Z6814,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3237 u47 47),Z7540,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4893 u8 8),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6350,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),Z6961,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3642,Z7688,Z3642,Z3642⟩⟩,⟨⟨(R u20 Z991 20),Z5526,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1859,Z6508,Z1859,Z1859⟩,⟨Z2731,(R Z7203 u88 88),Z2731,Z2731⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4426 u32 32),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1328,Z5988,Z1328,Z1328⟩,⟨Z2160,Z6734,Z2160,Z2160⟩,⟨(R u124 Z3031 124),Z7365,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z332,(R (R (R Z4757 u8 8) u14 14) u32 32),Z332,Z332⟩,⟨(R u93 Z1491 93),Z6152,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2313 109),Z6835,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3335,(R Z7575 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u12 Z581 12),(R Z5117 u14 14),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1765,Z6406,Z1765,Z1765⟩,⟨(R u49 Z2527 49),Z7016,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3688,(R Z7740 u128 128),Z3688,Z3688⟩⟩,⟨⟨(R u20 Z1007 20),(R Z5587 u32 32),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1924,Z6548,Z1924,Z1924⟩,⟨(R u120 Z2775 120),Z7249,(R u120 Z2775 120),(R u120 Z2775 120)⟩,(R (R Z3978 u8 8) u14 14)⟩⟩,⟨⟨⟨Z139,(R Z4526 u32 32),Z139,Z139⟩,⟨Z1356,Z6020,Z1356,Z1356⟩,⟨Z2185,Z6762,Z2185,Z2185⟩,⟨(R u124 Z3094 124),Z7492,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4816 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1531 93),Z6204,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2334 45),Z6853,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3506,Z7618,Z3506,Z3506⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R Z5156 u14 14),(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨Z1823,Z6438,Z1823,Z1823⟩,⟨Z2575,Z7085,Z2575,Z2575⟩,⟨Z3737,Z7769,Z3737,Z3737⟩⟩,⟨⟨Z1107,(R Z5667 u48 48),Z1107,Z1107⟩,⟨Z1966,Z6584,Z1966,Z1966⟩,⟨(R u120 Z2867 120),Z7276,(R u120 Z2867 120),(R u120 Z2867 120)⟩,(R (R Z4031 u8 8) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4167 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1167,(R Z5741 u32 32),Z1167,Z1167⟩,⟨(R (R (R Z2056 u8 8) u48 48) u56 56),Z6636,(R (R (R Z2056 u8 8) u48 48) u56 56),(R (R (R Z2056 u8 8) u48 48) u56 56)⟩,⟨Z2963,Z7329,Z2963,Z2963⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4599,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1400,Z6074,Z1400,Z1400⟩,⟨Z2229,Z6800,Z2229,Z2229⟩,⟨Z3182,Z7516,Z3182,Z3182⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4857 u8 8) u32 32),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6260,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2482 u128 128),Z6874,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3591,(R Z7655 u88 88),Z3591,Z3591⟩⟩,⟨⟨Z936,(R Z5468 u48 48),Z936,Z936⟩,⟨Z1847,(R Z6480 u88 88),Z1847,Z1847⟩,⟨Z2628,Z7177,Z2628,Z2628⟩,⟨Z3843,(R Z7807 u128 128),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4352 u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1255 29),Z5958,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),Z6717,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2997,Z7346,Z2997,Z2997⟩⟩,⟨⟨Z293,Z4692,Z293,Z293⟩,⟨(R u124 Z1446 124),Z6126,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2270,(R Z6820 u88 88),Z2270,Z2270⟩,⟨(R Z3261 u128 128),Z7548,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u12 Z568 12),(R Z5090 u14 14),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1733,Z6358,Z1733,Z1733⟩,⟨(R u113 Z2512 113),(R Z6973 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3649,Z7697,Z3649,Z3649⟩⟩,⟨⟨(R u20 Z995 20),Z5542,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1863,Z6516,Z1863,Z1863⟩,⟨(R Z2756 u56 56),Z7212,(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4450 u48 48),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1335,Z5996,Z1335,Z1335⟩,⟨Z2166,Z6750,Z2166,Z2166⟩,⟨(R u124 Z3035 124),(R Z7369 u128 128),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z4762 u8 8) u14 14),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R u93 Z1495 93),Z6170,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2317 109),Z6841,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3375,Z7590,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z589 12),(R (R Z5133 u14 14) u48 48),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1800,Z6414,Z1800,Z1800⟩,⟨(R u49 Z2532 49),Z7029,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3710,Z7744,Z3710,Z3710⟩⟩,⟨⟨Z1042,(R Z5598 u32 32),Z1042,Z1042⟩,⟨Z1940,Z6556,Z1940,Z1940⟩,⟨Z2785,Z7255,Z2785,Z2785⟩,(R Z3998 u8 8)⟩⟩,⟨⟨⟨Z174,(R Z4531 u32 32),Z174,Z174⟩,⟨Z1360,(R Z6028 u128 128),Z1360,Z1360⟩,⟨Z2189,Z6769,Z2189,Z2189⟩,⟨(R (R u124 Z3101 124) u128 128),Z7496,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4825 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1535 93),Z6212,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2357 109),Z6857,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3540,(R Z7634 u88 88),Z3540,Z3540⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5173 u14 14) u48 48),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1827,(R Z6446 u128 128),Z1827,Z1827⟩,⟨(R u49 Z2579 49),Z7089,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3756,Z7773,Z3756,Z3756⟩⟩,⟨⟨Z1117,(R Z5701 u48 48),Z1117,Z1117⟩,⟨Z1972,Z6596,Z1972,Z1972⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z7308 u88 88),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩,(R Z4130 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4182 u14 14),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1174,(R Z5752 u32 32),Z1174,Z1174⟩,⟨Z2071,Z6658,Z2071,Z2071⟩,⟨(R Z2968 u60 60),(R Z7333 u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z275,Z4618,Z275,Z275⟩,⟨Z1408,Z6082,Z1408,Z1408⟩,⟨Z2237,(R Z6805 u128 128),Z2237,Z2237⟩,⟨(R Z3206 u128 128),Z7524,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4863 u8 8) u48 48),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z6268,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6901,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3596,(R Z7667 u88 88),Z3596,Z3596⟩⟩,⟨⟨Z979,(R Z5476 u48 48),Z979,Z979⟩,⟨Z1851,(R Z6488 u88 88),Z1851,Z1851⟩,⟨(R u124 Z2662 124),Z7181,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3852,Z7825,Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4387,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1292 93),Z5966,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2146,Z6722,Z2146,Z2146⟩,⟨Z3018,Z7353,Z3018,Z3018⟩⟩,⟨⟨Z297,(R Z4707 u48 48),Z297,Z297⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6132,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u124 Z2276 124),(R Z6826 u88 88),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3317,Z7554,Z3317,Z3317⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),(R Z5095 u14 14),(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,⟨Z1749,Z6374,Z1749,Z1749⟩,⟨(R u113 Z2516 113),Z6992,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3672,Z7718,Z3672,Z3672⟩⟩,⟨⟨(R u20 Z999 20),Z5550,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1867,Z6526,Z1867,Z1867⟩,⟨(R u120 Z2762 120),(R Z7227 u88 88),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4487,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1345,Z6004,Z1345,Z1345⟩,⟨Z2176,Z6754,Z2176,Z2176⟩,⟨(R u124 Z3080 124),(R Z7376 u128 128),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z386,(R (R Z4802 u8 8) u32 32),Z386,Z386⟩,⟨(R u93 Z1499 93),(R Z6188 u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2321 109),Z6845,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3462,Z7599,Z3462,Z3462⟩⟩,⟨⟨Z714,(R (R Z5142 u14 14) u32 32),Z714,Z714⟩,⟨(R Z1814 u103 103),Z6422,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2552 113),Z7057,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3719,Z7748,Z3719,Z3719⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5607 u32 32),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1946,(R Z6568 u128 128),Z1946,Z1946⟩,⟨(R u39 Z2807 39),Z7262,(R u39 Z2807 39),(R u39 Z2807 39)⟩,(R Z4010 u8 8)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4535 u32 32) u48 48),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1380,Z6046,Z1380,Z1380⟩,⟨Z2203,Z6773,Z2203,Z2203⟩,⟨Z3105,(R Z7502 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u12 Z473 12),(R (R Z4833 u8 8) u48 48),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6224,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 Z2361 109),Z6861,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3564,(R Z7638 u88 88),Z3564,Z3564⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5421,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1831,(R Z6456 u88 88),Z1831,Z1831⟩,⟨(R u49 Z2589 49),Z7100,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3774,Z7777,Z3774,Z3774⟩⟩,⟨⟨Z1140,(R (R Z5712 u32 32) u48 48),Z1140,Z1140⟩,⟨Z1976,Z6608,Z1976,Z1976⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z7312,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩,(R Z4138 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4151 u14 14),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1146,(R Z5723 u32 32),Z1146,Z1146⟩,⟨(R u39 Z1996 39),Z6618,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2927 113),(R Z7320 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4555,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1390,Z6058,Z1390,Z1390⟩,⟨(R Z2212 u47 47),Z6793,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7507 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z503,(R Z4843 u8 8),Z503,Z503⟩,⟨(R u93 Z1580 93),(R Z6246 u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2381,Z6866,Z2381,Z2381⟩,⟨Z3572,(R Z7645 u88 88),Z3572,Z3572⟩⟩,⟨⟨Z927,Z5444,Z927,Z927⟩,⟨Z1836,(R Z6466 u88 88),Z1836,Z1836⟩,⟨(R u113 Z2605 113),Z7132,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3811,(R Z7786 u128 128),Z3811,Z3811⟩⟩⟩,⟨⟨⟨Z35,Z4318,Z35,Z35⟩,⟨(R Z1195 u88 88),(R Z5774 u48 48),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u120 Z2076 120),(R Z6672 u128 128),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2982,(R Z7338 u88 88),Z2982,Z2982⟩⟩,⟨⟨Z284,(R Z4656 u48 48),Z284,Z284⟩,⟨Z1413,Z6106,Z1413,Z1413⟩,⟨Z2242,Z6811,Z2242,Z2242⟩,⟨Z3229,Z7535,Z3229,Z3229⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4875 u8 8),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6280,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),Z6950,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3635,(R Z7675 u88 88),Z3635,Z3635⟩⟩,⟨⟨(R Z986 u84 84),Z5511,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1856,Z6500,Z1856,Z1856⟩,⟨(R u113 Z2708 113),Z7186,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4403 u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1322,(R Z5982 u88 88),Z1322,Z1322⟩,⟨Z2157,Z6729,Z2157,Z2157⟩,⟨(R u124 Z3028 124),Z7362,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R Z4754 u8 8) u14 14),(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨(R u93 Z1488 93),Z6146,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2298 45),Z6832,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3327,(R Z7570 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),(R Z5106 u14 14),(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨Z1761,Z6394,Z1761,Z1761⟩,⟨(R u49 Z2523 49),Z7004,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3682,Z7736,Z3682,Z3682⟩⟩,⟨⟨(R u20 Z1004 20),(R Z5572 u48 48),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u109 Z1905 109),Z6542,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2772 120),Z7242,(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3887⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4516 u32 32),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1353,Z6014,Z1353,Z1353⟩,⟨Z2182,Z6759,Z2182,Z2182⟩,⟨(R u124 Z3088 124),Z7390,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4811 u8 8),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u93 Z1528 93),Z6198,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2326 109),Z6850,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3495,Z7610,Z3495,Z3495⟩⟩,⟨⟨(R Z721 u80 80),(R Z5150 u14 14),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1820,Z6432,Z1820,Z1820⟩,⟨(R u113 Z2557 113),Z7082,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3729,Z7757,Z3729,Z3729⟩⟩,⟨⟨Z1091,(R Z5657 u32 32),Z1091,Z1091⟩,⟨Z1956,Z6578,Z1956,Z1956⟩,⟨(R u120 Z2822 120),Z7269,(R u120 Z2822 120),(R u120 Z2822 120)⟩,(R Z4024 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4163 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1154,(R Z5736 u32 32),Z1154,Z1154⟩,⟨(R (R u39 Z2003 39) u47 47),Z6630,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨Z2946,Z7325,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z232 65),Z4583,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1394,Z6068,Z1394,Z1394⟩,⟨Z2220,Z6797,Z2220,Z2220⟩,⟨Z3176,(R (R Z7511 u88 88) u128 128),Z3176,Z3176⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4852 u8 8) u32 32),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1592 93),Z6254,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6871,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3578,(R Z7652 u88 88),Z3578,Z3578⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z5459 u32 32) u48 48),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1844,(R Z6474 u88 88),Z1844,Z1844⟩,⟨(R u113 Z2615 113),Z7165,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3823,Z7801,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4336,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1199 u88 88),(R Z5856 u48 48),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2115 109),Z6680,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2986 124),(R (R Z7342 u88 88) u128 128),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z289,(R Z4676 u48 48),Z289,Z289⟩,⟨(R u20 (R u12 Z1427 12) 20),Z6120,(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u12 Z2257 12),Z6815,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z3258 u128 128),Z7543,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4896 u8 8) u48 48),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6352,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),Z6962,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3644,Z7689,Z3644,Z3644⟩⟩,⟨⟨(R u20 Z992 20),(R Z5527 u48 48),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1860,Z6510,Z1860,Z1860⟩,⟨Z2734,Z7206,Z2734,Z2734⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4427 u32 32),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1329,Z5990,Z1329,Z1329⟩,⟨Z2161,Z6735,Z2161,Z2161⟩,⟨(R u124 Z3032 124),Z7366,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z4758 u8 8) u14 14),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u93 Z1492 93),Z6154,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2314 109),(R Z6838 u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3339,(R Z7576 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R Z5121 u14 14),(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u39 Z1770 39),Z6408,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2528 49),Z7022,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3691,Z7741,Z3691,Z3691⟩⟩,⟨⟨(R u20 Z1008 20),Z5588,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1930,Z6550,Z1930,Z1930⟩,⟨(R u120 Z2776 120),Z7250,(R u120 Z2776 120),(R u120 Z2776 120)⟩,(R (R Z3979 u8 8) u14 14)⟩⟩,⟨⟨⟨Z141,(R Z4527 u32 32),Z141,Z141⟩,⟨Z1357,Z6022,Z1357,Z1357⟩,⟨Z2186,Z6766,Z2186,Z2186⟩,⟨(R u124 Z3098 124),Z7493,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4819 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1532 93),Z6206,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2335 45),Z6854,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3512,Z7620,Z3512,Z3512⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5158 u14 14),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1824,Z6440,Z1824,Z1824⟩,⟨(R u49 Z2576 49),Z7086,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3738,Z7770,Z3738,Z3738⟩⟩,⟨⟨Z1108,(R Z5675 u48 48),Z1108,Z1108⟩,⟨Z1967,Z6586,Z1967,Z1967⟩,⟨(R u120 Z2869 120),Z7281,(R u120 Z2869 120),(R u120 Z2869 120)⟩,(R (R Z4032 u8 8) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4170 u14 14) u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1169,(R Z5742 u32 32),Z1169,Z1169⟩,⟨(R u120 Z2068 120),Z6644,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2964,Z7330,Z2964,Z2964⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4603 u48 48),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1403,Z6076,Z1403,Z1403⟩,⟨Z2230,Z6801,Z2230,Z2230⟩,⟨Z3183,Z7517,Z3183,Z3183⟩⟩,⟨⟨Z512,(R (R Z4858 u8 8) u32 32),Z512,Z512⟩,⟨(R (R Z1654 u88 88) u128 128),Z6262,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2483 u80 80),Z6875,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3593,(R Z7656 u88 88),Z3593,Z3593⟩⟩,⟨⟨(R u20 Z941 20),Z5472,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1848,(R Z6482 u88 88),Z1848,Z1848⟩,⟨(R (R Z2649 u56 56) u60 60),Z7178,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3847,Z7810,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4374,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1281 93),Z5960,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2133,Z6718,Z2133,Z2133⟩,⟨Z2999,Z7347,Z2999,Z2999⟩⟩,⟨⟨Z294,(R Z4703 u48 48),Z294,Z294⟩,⟨(R u124 Z1452 124),Z6128,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2271 124),(R Z6821 u88 88),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3263,Z7550,Z3263,Z3263⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z5091 u14 14) u32 32),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1734,Z6362,Z1734,Z1734⟩,⟨(R u113 Z2513 113),(R Z6975 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3653,Z7699,Z3653,Z3653⟩⟩,⟨⟨(R u20 Z996 20),Z5544,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1864,Z6518,Z1864,Z1864⟩,⟨(R Z2757 u56 56),(R Z7214 u128 128),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4451 u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1336,Z5998,Z1336,Z1336⟩,⟨Z2170,Z6751,Z2170,Z2170⟩,⟨Z3041,Z7370,Z3041,Z3041⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R (R Z4763 u8 8) u14 14) u48 48),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1496 93),Z6178,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2318 109),Z6842,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3378,Z7591,Z3378,Z3378⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5138 u14 14) u32 32),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1811,Z6416,Z1811,Z1811⟩,⟨(R u113 Z2549 113),Z7054,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3715,Z7745,Z3715,Z3715⟩⟩,⟨⟨(R u29 Z1044 29),(R Z5601 u32 32),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1941,Z6558,Z1941,Z1941⟩,⟨Z2787,Z7257,Z2787,Z2787⟩,(R (R Z4006 u8 8) u32 32)⟩⟩,⟨⟨⟨Z180,(R Z4532 u32 32),Z180,Z180⟩,⟨Z1368,Z6030,Z1368,Z1368⟩,⟨Z2197,Z6770,Z2197,Z2197⟩,⟨(R u124 Z3102 124),Z7497,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z455,(R (R Z4827 u8 8) u32 32),Z455,Z455⟩,⟨(R u93 Z1536 93),Z6214,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2358 109),Z6858,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3542,(R Z7635 u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5178 u14 14) u48 48),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1828,(R Z6450 u88 88),Z1828,Z1828⟩,⟨(R u49 Z2586 49),Z7091,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3763,Z7774,Z3763,Z3763⟩⟩,⟨⟨Z1119,(R Z5708 u32 32),Z1119,Z1119⟩,⟨Z1973,(R Z6600 u128 128),Z1973,Z1973⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z7309,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩,(R Z4131 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4183 u14 14),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1187,(R Z5756 u48 48),Z1187,Z1187⟩,⟨(R u120 Z2072 120),Z6660,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z2970 u60 60),(R Z7334 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z276,Z4619,Z276,Z276⟩,⟨Z1409,Z6084,Z1409,Z1409⟩,⟨Z2238,(R Z6806 u88 88),Z2238,Z2238⟩,⟨(R Z3207 u128 128),Z7525,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4866 u8 8),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z6270,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6910,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3613,(R Z7669 u88 88),Z3613,Z3613⟩⟩,⟨⟨Z980,Z5480,Z980,Z980⟩,⟨Z1852,(R (R Z6490 u88 88) u128 128),Z1852,Z1852⟩,⟨(R u124 (R u120 Z2665 120) 124),Z7182,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,⟨Z3853,Z7835,Z3853,Z3853⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4388,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1293 93),Z5968,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2150,Z6724,Z2150,Z2150⟩,⟨(R Z3020 u60 60),Z7354,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z298,(R Z4708 u48 48),Z298,Z298⟩,⟨(R u93 Z1484 93),Z6134,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2280 124),(R (R Z6828 u88 88) u128 128),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3318,Z7555,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z574 12),(R Z5096 u14 14),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1751,Z6378,Z1751,Z1751⟩,⟨(R u113 Z2517 113),Z6994,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3674,Z7725,Z3674,Z3674⟩⟩,⟨⟨(R u20 Z1000 20),Z5552,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1868,Z6534,Z1868,Z1868⟩,⟨(R u120 Z2763 120),(R Z7231 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4494 u48 48),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1347,Z6006,Z1347,Z1347⟩,⟨Z2177,Z6755,Z2177,Z2177⟩,⟨(R u124 Z3081 124),Z7380,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z392,(R Z4803 u8 8),Z392,Z392⟩,⟨(R u29 Z1505 29),Z6190,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),Z6846,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3463,Z7600,Z3463,Z3463⟩⟩,⟨⟨Z715,(R (R (R Z5143 u14 14) u32 32) u48 48),Z715,Z715⟩,⟨Z1815,Z6424,Z1815,Z1815⟩,⟨(R u113 Z2553 113),Z7060,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3721,Z7749,Z3721,Z3721⟩⟩,⟨⟨(R u93 Z1076 93),(R Z5612 u48 48),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1948,Z6570,Z1948,Z1948⟩,⟨(R u120 Z2815 120),Z7263,(R u120 Z2815 120),(R u120 Z2815 120)⟩,(R Z4011 u8 8)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4536 u32 32) u48 48),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1381,Z6050,Z1381,Z1381⟩,⟨Z2205,Z6774,Z2205,Z2205⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7503 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4836 u8 8),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1566 29),Z6238,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2362 109),(R Z6862 u128 128),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3566,(R Z7639 u88 88),Z3566,Z3566⟩⟩,⟨⟨Z883,Z5422,Z883,Z883⟩,⟨Z1832,(R Z6458 u88 88),Z1832,Z1832⟩,⟨(R u49 Z2591 49),(R Z7107 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3793,Z7780,Z3793,Z3793⟩⟩,⟨⟨(R Z1142 u88 88),(R Z5715 u32 32),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z1983 39),Z6610,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z7313,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩,(R (R Z4146 u14 14) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4155 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1147 u88 88),(R Z5724 u32 32),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u39 Z1998 39) u47 47),Z6620,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u113 Z2928 113),Z7321,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4556,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1391,Z6062,Z1391,Z1391⟩,⟨(R Z2214 u47 47),(R Z6794 u88 88),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7508 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z504,(R (R Z4844 u8 8) u48 48),Z504,Z504⟩,⟨(R u93 Z1581 93),(R Z6248 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),Z6867,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3574,(R Z7646 u88 88),Z3574,Z3574⟩⟩,⟨⟨Z929,(R Z5449 u48 48),Z929,Z929⟩,⟨Z1837,(R Z6468 u88 88),Z1837,Z1837⟩,⟨(R u113 Z2612 113),Z7140,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3813,Z7789,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4328 u32 32),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1196 u88 88),(R Z5782 u48 48),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2084 45),Z6674,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2983 124),(R Z7339 u88 88),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z285,Z4668,Z285,Z285⟩,⟨(R u20 Z1415 20),Z6108,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2244,Z6812,Z2244,Z2244⟩,⟨(R Z3234 u47 47),Z7537,(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4887 u8 8),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6284,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),Z6953,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3637,(R Z7676 u88 88),Z3637,Z3637⟩⟩,⟨⟨Z988,(R Z5516 u48 48),Z988,Z988⟩,⟨Z1857,Z6502,Z1857,Z1857⟩,⟨(R u113 Z2714 113),(R Z7187 u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3861⟩⟩,⟨⟨⟨Z87,(R Z4404 u48 48),Z87,Z87⟩,⟨Z1323,(R Z5984 u88 88),Z1323,Z1323⟩,⟨Z2158,(R Z6730 u128 128),Z2158,Z2158⟩,⟨(R u124 Z3029 124),Z7363,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R Z4755 u8 8) u14 14),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨(R u93 Z1489 93),Z6148,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2306 45),Z6833,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3328,(R Z7571 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z5110 u14 14) u48 48),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1762,(R Z6402 u88 88),Z1762,Z1762⟩,⟨(R u49 Z2524 49),Z7006,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3683,Z7738,Z3683,Z3683⟩⟩,⟨⟨(R u20 Z1005 20),(R Z5579 u48 48),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u109 Z1906 109),Z6544,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2773 120),Z7243,(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3888⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4519 u32 32),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1354,Z6016,Z1354,Z1354⟩,⟨Z2183,Z6760,Z2183,Z2183⟩,⟨(R u124 Z3092 124),(R Z7489 u88 88),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4814 u8 8),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1529 93),Z6200,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2328 109),Z6851,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3496,Z7612,Z3496,Z3496⟩⟩,⟨⟨Z722,(R (R Z5152 u14 14) u48 48),Z722,Z722⟩,⟨Z1821,Z6434,Z1821,Z1821⟩,⟨(R u113 Z2558 113),(R Z7083 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3733,Z7759,Z3733,Z3733⟩⟩,⟨⟨Z1095,(R (R Z5658 u32 32) u48 48),Z1095,Z1095⟩,⟨Z1962,Z6580,Z1962,Z1962⟩,⟨Z2831,Z7270,Z2831,Z2831⟩,(R Z4027 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4164 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1155,(R Z5737 u32 32),Z1155,Z1155⟩,⟨Z2030,Z6632,Z2030,Z2030⟩,⟨Z2952,Z7327,Z2952,Z2952⟩⟩,⟨⟨Z244,Z4587,Z244,Z244⟩,⟨Z1395,Z6070,Z1395,Z1395⟩,⟨Z2223,Z6798,Z2223,Z2223⟩,⟨Z3179,Z7513,Z3179,Z3179⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4853 u8 8) u32 32),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1594 93),Z6256,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2466,Z6872,Z2466,Z2466⟩,⟨Z3579,(R Z7653 u88 88),Z3579,Z3579⟩⟩,⟨⟨(R Z933 u84 84),Z5464,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1845,(R Z6476 u88 88),Z1845,Z1845⟩,⟨(R u113 Z2616 113),Z7174,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3830,Z7803,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4350 u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1200,(R Z5868 u48 48),Z1200,Z1200⟩,⟨(R u109 Z2116 109),Z6682,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2987 124),Z7343,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z290,Z4687,Z290,Z290⟩,⟨Z1440,(R Z6122 u88 88),Z1440,Z1440⟩,⟨(R (R Z2263 u48 48) u60 60),(R Z6818 u88 88),(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,⟨(R Z3259 u128 128),Z7544,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R Z5088 u14 14),(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨Z1712,(R Z6354 u88 88),Z1712,Z1712⟩,⟨(R u113 Z2510 113),Z6966,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3645,Z7691,Z3645,Z3645⟩⟩,⟨⟨(R u20 Z993 20),Z5531,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1861,Z6512,Z1861,Z1861⟩,⟨Z2742,Z7207,Z2742,Z2742⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4430,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1330,Z5992,Z1330,Z1330⟩,⟨Z2162,(R Z6736 u88 88),Z2162,Z2162⟩,⟨(R u124 Z3033 124),Z7367,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z4759 u8 8) u14 14),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u93 Z1493 93),Z6156,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),Z6839,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3372,Z7582,Z3372,Z3372⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),(R (R Z5122 u14 14) u48 48),(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,⟨Z1789,Z6410,Z1789,Z1789⟩,⟨(R u49 Z2530 49),Z7024,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3707,Z7742,Z3707,Z3707⟩⟩,⟨⟨(R u20 Z1009 20),Z5589,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1936,Z6552,Z1936,Z1936⟩,⟨Z2778,Z7251,Z2778,Z2778⟩,(R (R Z3980 u8 8) u14 14)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4528 u32 32),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1358,Z6024,Z1358,Z1358⟩,⟨Z2187,(R Z6767 u88 88),Z2187,Z2187⟩,⟨(R (R u124 Z3099 124) u128 128),Z7494,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4820 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1533 93),Z6208,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2337 45),(R Z6855 u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3530,Z7621,Z3530,Z3530⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5160 u14 14) u48 48),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1825,Z6442,Z1825,Z1825⟩,⟨(R u49 Z2577 49),Z7087,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3739,Z7771,Z3739,Z3739⟩⟩,⟨⟨Z1111,(R Z5693 u48 48),Z1111,Z1111⟩,⟨Z1969,Z6588,Z1969,Z1969⟩,⟨(R u120 Z2872 120),Z7285,(R u120 Z2872 120),(R u120 Z2872 120)⟩,(R Z4043 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4171 u14 14) u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1170,(R (R Z5745 u32 32) u48 48),Z1170,Z1170⟩,⟨Z2069,Z6654,Z2069,Z2069⟩,⟨Z2965,(R Z7331 u128 128),Z2965,Z2965⟩⟩,⟨⟨(R Z270 u8 8),(R Z4604 u48 48),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1406,Z6078,Z1406,Z1406⟩,⟨Z2232,Z6803,Z2232,Z2232⟩,⟨Z3202,Z7522,Z3202,Z3202⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z4859 u8 8),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6264,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6876,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3594,(R Z7660 u88 88),Z3594,Z3594⟩⟩,⟨⟨(R u20 Z944 20),Z5474,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨Z1849,(R Z6484 u88 88),Z1849,Z1849⟩,⟨(R u124 (R u120 Z2659 120) 124),Z7179,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,⟨Z3848,Z7818,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4382,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1286 93),Z5962,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,(R Z6719 u88 88),Z2136,Z2136⟩,⟨Z3011,Z7349,Z3011,Z3011⟩⟩,⟨⟨Z295,(R Z4704 u48 48),Z295,Z295⟩,⟨(R (R Z1460 u76 76) u84 84),Z6130,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2273,(R Z6822 u88 88),Z2273,Z2273⟩,⟨(R (R (R (R Z3289 u32 32) u48 48) u56 56) u60 60),Z7552,(R (R (R (R Z3289 u32 32) u48 48) u56 56) u60 60),(R (R (R (R Z3289 u32 32) u48 48) u56 56) u60 60)⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),(R Z5092 u14 14),(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨Z1735,Z6366,Z1735,Z1735⟩,⟨(R u113 Z2514 113),(R Z6976 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3654,(R Z7704 u128 128),Z3654,Z3654⟩⟩,⟨⟨(R u20 Z997 20),Z5545,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1865,Z6520,Z1865,Z1865⟩,⟨(R Z2758 u56 56),(R Z7215 u88 88),(R Z2758 u56 56),(R Z2758 u56 56)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4462,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1341,Z6000,Z1341,Z1341⟩,⟨Z2171,(R Z6752 u88 88),Z2171,Z2171⟩,⟨Z3044,Z7371,Z3044,Z3044⟩⟩,⟨⟨Z380,(R (R Z4766 u8 8) u14 14),Z380,Z380⟩,⟨(R u93 Z1497 93),Z6182,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2319 109),Z6843,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3434,Z7592,Z3434,Z3434⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5139 u14 14) u32 32),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1812 u103 103),Z6418,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2550 113),Z7055,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3716,Z7746,Z3716,Z3716⟩⟩,⟨⟨(R u29 Z1050 29),(R Z5602 u32 32),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1943,Z6560,Z1943,Z1943⟩,⟨(R u39 Z2801 39),Z7259,(R u39 Z2801 39),(R u39 Z2801 39)⟩,(R (R Z4007 u8 8) u32 32)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4533 u32 32) u48 48),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1369,Z6032,Z1369,Z1369⟩,⟨Z2198,Z6771,Z2198,Z2198⟩,⟨(R (R u124 Z3103 124) u128 128),Z7498,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z459,(R Z4828 u8 8),Z459,Z459⟩,⟨Z1553,Z6218,Z1553,Z1553⟩,⟨(R u109 Z2359 109),Z6859,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3543,(R Z7636 u88 88),Z3543,Z3543⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5185 u14 14) u48 48),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1829,(R Z6452 u88 88),Z1829,Z1829⟩,⟨(R u49 Z2587 49),Z7093,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3765,(R Z7775 u128 128),Z3765,Z3765⟩⟩,⟨⟨Z1127,(R Z5710 u32 32),Z1127,Z1127⟩,⟨Z1974,Z6604,Z1974,Z1974⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7310,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩,(R Z4132 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4187 u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1192,Z5760,Z1192,Z1192⟩,⟨(R u120 Z2073 120),Z6662,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u124 Z2973 124),(R Z7335 u88 88),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z277,Z4651,Z277,Z277⟩,⟨Z1410,Z6086,Z1410,Z1410⟩,⟨Z2239,Z6807,Z2239,Z2239⟩,⟨(R Z3208 u128 128),Z7531,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z554,(R Z4867 u8 8),Z554,Z554⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6272,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2490 49),Z6946,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3620,(R Z7670 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R Z983 u84 84),(R Z5494 u48 48),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1853,Z6494,Z1853,Z1853⟩,⟨(R u124 (R u120 Z2671 120) 124),Z7183,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩,⟨Z3854,Z7844,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4395,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1299 93),Z5974,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2151,Z6725,Z2151,Z2151⟩,⟨(R Z3021 u60 60),Z7356,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z299,Z4731,Z299,Z299⟩,⟨(R u93 Z1485 93),Z6136,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 Z2282 124),Z6829,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3319,Z7559,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z5097 u14 14) u48 48),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1755,Z6380,Z1755,Z1755⟩,⟨(R u113 Z2519 113),Z6995,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3675,Z7733,Z3675,Z3675⟩⟩,⟨⟨(R u20 Z1001 20),Z5553,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1869,Z6536,Z1869,Z1869⟩,⟨(R u120 Z2764 120),(R (R Z7237 u88 88) u128 128),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4496 u48 48),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1348,Z6008,Z1348,Z1348⟩,⟨Z2178,Z6756,Z2178,Z2178⟩,⟨(R u124 Z3082 124),Z7381,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4804 u8 8),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1507 29),Z6192,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2323 109),(R Z6847 u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3464,Z7603,Z3464,Z3464⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z5146 u14 14) u32 32),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1817 u103 103),Z6426,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2554 113),Z7061,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3722,Z7752,Z3722,Z3722⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5638 u48 48),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1949,Z6572,Z1949,Z1949⟩,⟨(R u120 Z2817 120),(R Z7264 u128 128),(R u120 Z2817 120),(R u120 Z2817 120)⟩,(R Z4015 u8 8)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4546 u32 32),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1382,Z6052,Z1382,Z1382⟩,⟨Z2209,Z6775,Z2209,Z2209⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7504 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z491,(R (R Z4838 u8 8) u32 32),Z491,Z491⟩,⟨(R u29 (R u15 Z1567 15) 29),Z6240,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u109 Z2363 109),Z6863,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3568,(R Z7641 u88 88),Z3568,Z3568⟩⟩,⟨⟨(R u20 Z894 20),(R Z5426 u48 48),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1833,(R Z6460 u88 88),Z1833,Z1833⟩,⟨(R u113 Z2602 113),(R Z7109 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3794,(R Z7781 u128 128),Z3794,Z3794⟩⟩,⟨⟨(R Z1143 u88 88),(R Z5716 u32 32),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 Z1984 39),Z6612,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2893,Z7314,Z2893,Z2893⟩,(R (R Z4147 u14 14) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4156 u14 14),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1148,(R Z5732 u32 32),Z1148,Z1148⟩,⟨(R (R u39 Z1999 39) u47 47),Z6624,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u113 Z2933 113),Z7323,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4567,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1392,Z6064,Z1392,Z1392⟩,⟨Z2217,Z6795,Z2217,Z2217⟩,⟨Z3158,(R Z7509 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4849 u8 8) u32 32),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1583 93),Z6250,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2411 109),(R Z6868 u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3575,(R Z7647 u88 88),Z3575,Z3575⟩⟩,⟨⟨(R Z930 u84 84),(R Z5454 u32 32),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1838,(R Z6470 u88 88),Z1838,Z1838⟩,⟨(R u113 Z2613 113),Z7154,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3816,Z7797,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4333,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1197 u88 88),Z5800,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2090 45),Z6676,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z2984 124),(R Z7340 u88 88),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z287,Z4671,Z287,Z287⟩,⟨(R u12 Z1416 12),Z6114,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u12 Z2246 12),Z6813,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3235 u47 47),Z7539,(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4888 u8 8),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6288,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),(R Z6959 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3639,(R Z7680 u88 88),Z3639,Z3639⟩⟩,⟨⟨(R u20 Z990 20),Z5522,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1858,Z6504,Z1858,Z1858⟩,⟨(R u113 Z2719 113),Z7202,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3866⟩⟩,⟨⟨⟨Z88,Z4419,Z88,Z88⟩,⟨Z1327,Z5986,Z1327,Z1327⟩,⟨Z2159,Z6732,Z2159,Z2159⟩,⟨(R u124 Z3030 124),Z7364,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z329,(R (R Z4756 u8 8) u14 14),Z329,Z329⟩,⟨(R u93 Z1490 93),Z6150,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6834,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3333,(R Z7572 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z5116 u14 14) u32 32),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1763,(R Z6404 u88 88),Z1763,Z1763⟩,⟨(R u49 Z2525 49),(R Z7008 u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3684,Z7739,Z3684,Z3684⟩⟩,⟨⟨(R u20 Z1006 20),(R Z5580 u48 48),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1920 u103 103),Z6546,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2774 120),Z7248,(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3889⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4520 u32 32),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1355,Z6018,Z1355,Z1355⟩,⟨Z2184,Z6761,Z2184,Z2184⟩,⟨(R u124 Z3093 124),Z7490,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4815 u8 8) u32 32),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u93 Z1530 93),Z6202,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2329,Z6852,Z2329,Z2329⟩,⟨Z3503,Z7614,Z3503,Z3503⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R Z5155 u14 14),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨Z1822,Z6436,Z1822,Z1822⟩,⟨Z2574,Z7084,Z2574,Z2574⟩,⟨Z3735,Z7761,Z3735,Z3735⟩⟩,⟨⟨Z1096,Z5666,Z1096,Z1096⟩,⟨Z1963,Z6582,Z1963,Z1963⟩,⟨(R Z2839 u103 103),Z7272,(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R Z4028 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4166 u14 14),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1158,(R (R Z5738 u32 32) u48 48),Z1158,Z1158⟩,⟨(R u39 Z2031 39),Z6634,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2953,Z7328,Z2953,Z2953⟩⟩,⟨⟨Z247,Z4598,Z247,Z247⟩,⟨Z1396,Z6072,Z1396,Z1396⟩,⟨Z2224,Z6799,Z2224,Z2224⟩,⟨Z3181,Z7514,Z3181,Z3181⟩⟩,⟨⟨Z510,(R (R (R Z4854 u8 8) u32 32) u48 48),Z510,Z510⟩,⟨(R Z1604 u79 79),Z6258,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2472,(R Z6873 u128 128),Z2472,Z2472⟩,⟨Z3589,(R Z7654 u88 88),Z3589,Z3589⟩⟩,⟨⟨Z934,Z5467,Z934,Z934⟩,⟨Z1846,(R Z6478 u88 88),Z1846,Z1846⟩,⟨(R u113 Z2617 113),(R Z7176 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3842,Z7806,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4351 u48 48),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1202 20),Z5954,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 Z2121 109),Z6684,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2988 124),Z7344,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z291,Z4691,Z291,Z291⟩,⟨(R u124 Z1443 124),(R Z6124 u88 88),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2269,(R Z6819 u88 88),Z2269,Z2269⟩,⟨(R Z3260 u128 128),Z7546,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u12 Z567 12),(R Z5089 u14 14),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1723,(R Z6356 u88 88),Z1723,Z1723⟩,⟨(R u113 Z2511 113),(R Z6972 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3647,(R Z7696 u128 128),Z3647,Z3647⟩⟩,⟨⟨(R u20 Z994 20),(R (R Z5537 u32 32) u48 48),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1862,Z6514,Z1862,Z1862⟩,⟨Z2754,Z7209,Z2754,Z2754⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4443,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1333,Z5994,Z1333,Z1333⟩,⟨Z2164,Z6748,Z2164,Z2164⟩,⟨(R u124 Z3034 124),Z7368,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z4761 u8 8) u14 14),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R u93 Z1494 93),Z6164,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2316 109),Z6840,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3373,Z7588,Z3373,Z3373⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),(R Z5128 u14 14),(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,⟨Z1799,Z6412,Z1799,Z1799⟩,⟨(R u49 Z2531 49),(R Z7026 u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3708,Z7743,Z3708,Z3708⟩⟩,⟨⟨(R u20 Z1014 20),(R Z5593 u48 48),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1937,Z6554,Z1937,Z1937⟩,⟨Z2780,Z7254,Z2780,Z2780⟩,(R Z3994 u8 8)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z4530 u32 32),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1359,(R Z6026 u128 128),Z1359,Z1359⟩,⟨Z2188,Z6768,Z2188,Z2188⟩,⟨(R (R u124 Z3100 124) u128 128),Z7495,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4821 u8 8) u48 48),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1534 93),Z6210,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2356 109),Z6856,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3531,Z7625,Z3531,Z3531⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5172 u14 14),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1826,Z6444,Z1826,Z1826⟩,⟨(R u49 Z2578 49),Z7088,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3741,Z7772,Z3741,Z3741⟩⟩,⟨⟨Z1114,(R Z5700 u48 48),Z1114,Z1114⟩,⟨Z1971,Z6592,Z1971,Z1971⟩,⟨(R u120 Z2878 120),Z7307,(R u120 Z2878 120),(R u120 Z2878 120)⟩,(R Z4047 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4172 u14 14) u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1172,(R (R Z5746 u32 32) u48 48),Z1172,Z1172⟩,⟨(R u120 Z2070 120),Z6656,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z2967 u60 60),(R Z7332 u88 88),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z4615,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1407,Z6080,Z1407,Z1407⟩,⟨Z2236,Z6804,Z2236,Z2236⟩,⟨(R Z3205 u128 128),Z7523,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z4862 u8 8),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z6266,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6877 u128 128),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3595,(R Z7661 u88 88),Z3595,Z3595⟩⟩,⟨⟨Z962,Z5475,Z962,Z962⟩,⟨Z1850,(R Z6486 u88 88),Z1850,Z1850⟩,⟨(R u120 Z2660 120),Z7180,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3850,Z7821,Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4386,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1287 93),Z5964,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2139,Z6721,Z2139,Z2139⟩,⟨Z3017,Z7351,Z3017,Z3017⟩⟩,⟨⟨Z296,(R Z4706 u48 48),Z296,Z296⟩,⟨(R u29 Z1477 29),Z6131,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 Z2274 124),(R Z6823 u88 88),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R (R (R Z3290 u32 32) u48 48) u56 56) u60 60),Z7553,(R (R (R (R Z3290 u32 32) u48 48) u56 56) u60 60),(R (R (R (R Z3290 u32 32) u48 48) u56 56) u60 60)⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R Z5093 u14 14),(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨Z1736,Z6368,Z1736,Z1736⟩,⟨(R u113 Z2515 113),Z6986,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3671,Z7706,Z3671,Z3671⟩⟩,⟨⟨(R u20 Z998 20),(R Z5546 u48 48),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1866,Z6524,Z1866,Z1866⟩,⟨(R Z2760 u56 56),Z7224,(R Z2760 u56 56),(R Z2760 u56 56)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4470 u32 32),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1344,Z6002,Z1344,Z1344⟩,⟨Z2175,Z6753,Z2175,Z2175⟩,⟨Z3051,Z7375,Z3051,Z3051⟩⟩,⟨⟨Z383,(R (R Z4767 u8 8) u14 14),Z383,Z383⟩,⟨(R u93 Z1498 93),(R Z6186 u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2320 109),Z6844,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3460,Z7598,Z3460,Z3460⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5141 u14 14) u32 32),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1813 u103 103),Z6420,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2551 113),(R Z7056 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3718,(R Z7747 u128 128),Z3718,Z3718⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z5603 u32 32) u48 48),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1945,Z6564,Z1945,Z1945⟩,⟨(R u39 Z2804 39),Z7261,(R u39 Z2804 39),(R u39 Z2804 39)⟩,(R (R Z4008 u8 8) u32 32)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4534 u32 32) u48 48),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1370,Z6034,Z1370,Z1370⟩,⟨Z2199,Z6772,Z2199,Z2199⟩,⟨(R (R u124 Z3104 124) u128 128),(R Z7501 u88 88),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u12 Z462 12),(R Z4832 u8 8),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1564 29),Z6220,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2360 109),Z6860,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3563,(R Z7637 u88 88),Z3563,Z3563⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5186 u14 14) u48 48),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1830,(R Z6454 u88 88),Z1830,Z1830⟩,⟨(R u49 Z2588 49),(R Z7095 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3767,Z7776,Z3767,Z3767⟩⟩,⟨⟨Z1138,(R Z5711 u32 32),Z1138,Z1138⟩,⟨Z1975,Z6606,Z1975,Z1975⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z7311,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩,(R Z4134 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4314,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1193,Z5768,Z1193,Z1193⟩,⟨Z2074,Z6664,Z2074,Z2074⟩,⟨(R u124 Z2975 124),(R Z7336 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z281,Z4652,Z281,Z281⟩,⟨Z1411,Z6088,Z1411,Z1411⟩,⟨Z2240,Z6808,Z2240,Z2240⟩,⟨Z3209,Z7532,Z3209,Z3209⟩⟩,⟨⟨Z558,(R Z4869 u8 8),Z558,Z558⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6274,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2491 49),(R Z6947 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3632,(R Z7671 u88 88),Z3632,Z3632⟩⟩,⟨⟨(R Z984 u84 84),(R Z5501 u48 48),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1854,Z6496,Z1854,Z1854⟩,⟨Z2681,Z7184,Z2681,Z2681⟩,⟨Z3855,Z7846,Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4396,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1304,Z5978,Z1304,Z1304⟩,⟨Z2152,Z6726,Z2152,Z2152⟩,⟨(R Z3023 u60 60),Z7357,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z300,Z4732,Z300,Z300⟩,⟨(R u93 Z1486 93),Z6138,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 Z2285 124),Z6830,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3320,(R Z7567 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R Z5101 u14 14),(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨Z1759,Z6382,Z1759,Z1759⟩,⟨(R u113 Z2521 113),Z7002,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3677,Z7734,Z3677,Z3677⟩⟩,⟨⟨(R u20 Z1002 20),(R Z5554 u48 48),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1870,Z6538,Z1870,Z1870⟩,⟨Z2769,Z7238,Z2769,Z2769⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4514 u32 32),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1349,Z6010,Z1349,Z1349⟩,⟨Z2179,Z6757,Z2179,Z2179⟩,⟨(R u124 Z3086 124),Z7383,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4807 u8 8),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u29 Z1509 29),Z6194,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2324 109),Z6848,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3465,Z7606,Z3465,Z3465⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z5147 u14 14) u32 32),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1818,Z6428,Z1818,Z1818⟩,⟨(R u113 Z2555 113),Z7064,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3724,(R Z7753 u128 128),Z3724,Z3724⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5645 u48 48),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1951,Z6574,Z1951,Z1951⟩,⟨(R u120 Z2818 120),Z7266,(R u120 Z2818 120),(R u120 Z2818 120)⟩,(R Z4016 u8 8)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4547 u32 32),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1383,(R Z6054 u88 88),Z1383,Z1383⟩,⟨(R Z2210 u47 47),Z6777,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7505 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z492,(R Z4839 u8 8),Z492,Z492⟩,⟨(R u29 Z1568 29),Z6242,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2364 109),Z6864,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3569,(R Z7643 u88 88),Z3569,Z3569⟩⟩,⟨⟨Z908,Z5436,Z908,Z908⟩,⟨Z1834,(R Z6462 u88 88),Z1834,Z1834⟩,⟨(R u113 Z2603 113),(R Z7111 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3799,Z7782,Z3799,Z3799⟩⟩,⟨⟨(R Z1144 u88 88),(R Z5719 u32 32),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z1987 39),Z6614,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u49 Z2895 49),Z7315,(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R (R Z4148 u14 14) u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27042 ok27042)
